module
public import BKP.TubeTransition

/-!
# 一个周期上的拼接与法向符号

沿展开参数逐个拼接局部管。在相邻两个周期的接缝上执行唯一的
转移符号，得到在整条实轴上局部光滑的法向带。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {U V : ℝ × ℝ → M}

def splice (U V : ℝ × ℝ → M) (b : ℝ) (z : ℝ × ℝ) :=
  if z.1 ≤ b then U z else V z

omit [MetricSpace M] [ChartedSpace Plane M] in
lemma splice_at {b : ℝ} (he : V =ᶠ[𝓝 (b,0)] U) :
    splice U V b =ᶠ[𝓝 (b,0)] U := by
  filter_upwards [he] with z hz
  simp [splice,hz]

def UpTo (c : Seam.Loop M) (b : ℝ) : Prop :=
  ∃ U : ℝ × ℝ → M, ∀ t ∈ Icc 0 b, GoodAt c U t

lemma UpTo.mono {b d : ℝ} (h : UpTo c b) (hd : d ≤ b) : UpTo c d := by
  obtain ⟨U,hU⟩ := h
  exact ⟨U,fun t ht => hU t ⟨ht.1,ht.2.trans hd⟩⟩

section Geometric
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

lemma UpTo.extend {b d : ℝ} (h : UpTo c b) (hb : 0 ≤ b)
    (hV : ∀ t ∈ Icc b d, GoodAt c V t) : UpTo c d := by
  rcases le_total d b with hdb | hbd
  · exact h.mono hdb
  obtain ⟨U,hU⟩ := h
  have h₀ := hU b ⟨hb,le_rfl⟩
  obtain ⟨k,hk,he⟩ := transition (hV b ⟨le_rfl,hbd⟩) h₀
  let W := V ∘ flipL k
  have he' : U =ᶠ[𝓝 (b,0)] W := he
  refine ⟨splice U W b,?_⟩
  intro t ht
  rcases lt_trichotomy t b with htb | rfl | hbt
  · apply (hU t ⟨ht.1,htb.le⟩).congr
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds htb)] with z hz
    exact ite_eq_left hz.le
  · exact h₀.congr (splice_at he'.symm)
  apply ((hV t ⟨hbt.le,ht.2⟩).flip hk).congr
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hbt)] with z hz
  exact ite_eq_right (not_le.mpr hz)

/-- 局部存在和重叠刚性允许沿实区间延拓，不假设曲面可定向。 -/
theorem up_to_one (c : Seam.Loop M) : UpTo c 1 := by
  let P := fun b d : ℝ => UpTo c b ↔ UpTo c d
  have h : ∀ b ∈ Icc (0:ℝ) 1, ∀ᶠ d in 𝓝[Icc (0:ℝ) 1] b, P b d := by
    intro b hb
    obtain ⟨V,hv,_⟩ := local_tube c b
    obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff.mp hv.near
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hr)] with d hd hm
    have hc := (convex_ball b r).ordConnected
    have hb' := Metric.mem_ball_self (x := b) hr
    exact ⟨fun h => h.extend (V := V) hb.1 (fun _ ht => hg (hc.out hb' hm ht)),
      fun h => h.extend (V := V) hd.1 (fun _ ht => hg (hc.out hm hb' ht))⟩
  have h₀ : UpTo c 0 := by
    obtain ⟨U,h,_⟩ := local_tube c 0
    exact ⟨U,by simpa using h⟩
  exact (isPreconnected_Icc.induction₂ P h
    (fun _ _ _ _ _ _ h₁ h₂ => Iff.trans h₁ h₂) (fun _ _ _ _ he => Iff.symm he)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).mp h₀

end Geometric

variable {k : ℝ}

lemma sign_abs (hk : k = 1 ∨ k = -1) : |k| = 1 := by
  rcases hk with rfl | rfl <;> norm_num

lemma sign_pow (hk : k = 1 ∨ k = -1) (n : ℤ) : k^n = 1 ∨ k^n = -1 := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← sq_abs (k^n),abs_zpow,sign_abs hk,one_zpow]

lemma sign_invol (hk : k = 1 ∨ k = -1) (r : ℝ) : k * (k * r) = r := by
  rcases hk with rfl | rfl <;> simp

lemma coe_int (n : ℤ) : ((n : ℝ) : Circle) = 0 := by
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using
    (AddCircle.coe_zsmul (1:ℝ) (n := n) (x := 1)).trans
      (by rw [AddCircle.coe_period,smul_zero])

/-- 以整个展开带为定义域，便于在接缝处使用普通的流形微分。 -/
def periodize (U : ℝ × ℝ → M) (k : ℝ) (z : ℝ × ℝ) :=
  U (Int.fract z.1,k ^ ⌊z.1⌋ * z.2)

def Twisted (U : ℝ × ℝ → M) (k : ℝ) : Prop :=
  ∀ n : ℤ, U ∘ move n (k^n) = U

omit [MetricSpace M] [ChartedSpace Plane M] in
lemma twisted (U : ℝ × ℝ → M) (hk : k = 1 ∨ k = -1) :
    Twisted (periodize U k) k := by
  have hk' : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  intro n
  funext z
  simp only [Function.comp_apply,move,periodize,Int.fract_add_intCast,
    Int.floor_add_intCast,zpow_add₀ hk',mul_assoc,sign_invol (sign_pow hk n)]

omit [MetricSpace M] [ChartedSpace Plane M] in
lemma periodize_eq (U : ℝ × ℝ → M) (k : ℝ) (z : ℝ × ℝ) (hz : z.1 ∈ Ico (0:ℝ) 1) :
    periodize U k z = U z := by
  simp [periodize,Int.fract_eq_self.mpr hz,Int.floor_eq_zero_iff.mpr hz]

omit [MetricSpace M] [ChartedSpace Plane M] in
lemma periodize_near (hk : k = 1 ∨ k = -1)
    (h : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), U (z.1+1,z.2) = U (z.1,k*z.2))
    (hs : s ∈ Ico (0:ℝ) 1) : periodize U k =ᶠ[𝓝 (s,0)] U := by
  rcases hs.1.eq_or_lt with he | he
  · subst s
    have ht : Tendsto (flipL k) (𝓝 (0,0)) (𝓝 (0,0)) := by
      simpa only [flip_apply,mul_zero] using ((flipL k).continuous.continuousAt (x := (0,0))).tendsto
    filter_upwards [ht.eventually h,
      continuousAt_fst.eventually (Ioo_mem_nhds (show -(1:ℝ) < 0 by norm_num) zero_lt_one)]
      with z hz hm
    rcases le_or_gt 0 z.1 with h₀ | h₀
    · exact periodize_eq U k z ⟨h₀,hm.2⟩
    have hf : ⌊z.1⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hm.1.le,by linarith⟩
    change U (z.1+1,k*z.2) = U (z.1,k*(k*z.2)) at hz
    have hi : k⁻¹ = k := by rcases hk with rfl | rfl <;> simp
    simpa [periodize,Int.fract,hf,sub_neg_eq_add,hi,sign_invol hk] using hz
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds he hs.2)] with z hz
  exact periodize_eq U k z ⟨hz.1.le,hz.2⟩

lemma Twisted.good (hk : k = 1 ∨ k = -1) (ht : Twisted U k)
    (h : ∀ t ∈ Ico (0:ℝ) 1, GoodAt c U t) (s : ℝ) : GoodAt c U s := by
  let n := -⌊s⌋
  have hs : s + (n:ℝ) = Int.fract s := by simp [n,Int.fract,sub_eq_add_neg]
  have hu : GoodAt c U (s + (n:ℝ)) :=
    h _ (hs.symm ▸ (show Int.fract s ∈ Ico (0:ℝ) 1 from
      ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩))
  have hg := hu.moved (coe_int n) (sign_pow hk n)
  rwa [ht n] at hg

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

theorem global_chart (c : Seam.Loop M) :
    ∃ (U : ℝ × ℝ → M) (k : ℝ), (k = 1 ∨ k = -1) ∧ Twisted U k ∧ ∀ t, GoodAt c U t := by
  obtain ⟨U,hU⟩ := up_to_one c
  have h₀ := hU 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ : GoodAt c U (0+1) := by simpa using hU 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨k,hk,he⟩ := transition h₀
    (h₁.moved (AddCircle.coe_period (1:ℝ)) (Or.inl (rfl : (1:ℝ) = 1)))
  have h : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), U (z.1+1,z.2) = U (z.1,k*z.2) := by
    simpa [move] using he
  refine ⟨periodize U k,k,hk,twisted U hk,(twisted U hk).good hk ?_⟩
  intro t ht
  exact (hU t ⟨ht.1,ht.2.le⟩).congr (periodize_near hk h ht)

end BKP.Tube
