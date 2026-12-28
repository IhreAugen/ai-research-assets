module
public import BKP.TubeLocal

/-!
# 法向坐标的转移

重叠坐标在中心附近的第一坐标由法足唯一性确定，第二坐标只剩一个
绝对值约束。沿竖直纤维使用严格 Fréchet 微分，得到符号局部恒定。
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

lemma sign_of_abs {a b L : ℝ} (h : |a| = |b|) (hL : |a - b*L| ≤ 1/2 * |b|) :
    a = (if 0 ≤ L then 1 else -1) * b := by
  by_cases hb : b = 0
  · simp [hb] at h ⊢
    exact h
  have hp := abs_pos.mpr hb
  rcases eq_or_eq_neg_of_sq_eq_sq a b (by rw [← sq_abs a,h,sq_abs]) with he | he
  · subst a
    rw [show b - b*L = b * (1 - L) by ring,abs_mul] at hL
    split
    · simp
    · rename_i hn
      have h₁ := (mul_le_mul_iff_right₀ hp).mp
        (show |b| * |1-L| ≤ |b| * (1/2) by simpa [mul_comm] using hL)
      linarith [le_abs_self (1-L)]
  subst a
  rw [show -b - b*L = b * (-1 - L) by ring,abs_mul] at hL
  split
  · rename_i hn
    have h₁ := (mul_le_mul_iff_right₀ hp).mp
      (show |b| * |-1-L| ≤ |b| * (1/2) by simpa [mul_comm] using hL)
    linarith [neg_le_abs (-1-L)]
  · simp

/-- 二选一的连续符号在穿过中心轴后也保持一致。 -/
lemma rigid_sign {f : ℝ × ℝ → ℝ} (hs : ContDiffAt ℝ ∞ f (s,0))
    (ha : ∀ᶠ z in 𝓝 (s,(0:ℝ)), |f z| = |z.2|) :
    ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ ∀ᶠ z in 𝓝 (s,(0:ℝ)), f z = k * z.2 := by
  let A := fderiv ℝ f (s,0)
  let L := A (0,1)
  let k := if 0 ≤ L then (1:ℝ) else -1
  refine ⟨k,by unfold k; split <;> simp,?_⟩
  have hd : HasStrictFDerivAt f A (s,0) :=
    hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp)
  have ht : Tendsto (fun z : ℝ × ℝ => (z.1,(0:ℝ))) (𝓝 (s,0)) (𝓝 (s,0)) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  have hp := (tendsto_id.prodMk_nhds ht).eventually
    (hd.isLittleO.def (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [ha,ht.eventually ha,hp] with z hz h₀ hr
  have he : f (z.1,0) = 0 := by simpa using h₀
  have hv : z - (z.1,(0:ℝ)) = z.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  change ‖f z - f (z.1,0) - A (z - (z.1,0))‖ ≤ 1/2 * ‖z - (z.1,0)‖ at hr
  rw [he,sub_zero,hv,map_smul,norm_smul,smul_eq_mul,Real.norm_eq_abs] at hr
  apply sign_of_abs (L := L) hz
  simpa [L,Real.norm_eq_abs,Prod.norm_def] using hr

/-- 坐标重叠刚性中的一般拓扑部分。 -/
lemma factor (hU : GoodAt c U s) (hV : GoodAt c V s) :
    ∃ H : ℝ × ℝ → ℝ × ℝ, H (s,0) = (s,0) ∧ ContDiffAt ℝ ∞ H (s,0) ∧
      ∀ᶠ z in 𝓝 (s,(0:ℝ)), Geom c U (H z) ∧ Geom c V z ∧ U (H z) = V z := by
  obtain ⟨_,e,he,heu,hei⟩ := hU.self_of_nhds.1
  let H := e.symm ∘ V
  have h0 := hV.center.trans hU.center.symm
  have h1 : V (s,0) = e (s,0) := h0.trans heu.self_of_nhds
  have he₀ : H (s,0) = (s,0) := by
    unfold H
    rw [Function.comp_apply,h1,e.left_inv he]
  have hsm := hV.self_of_nhds.1.1
  have hs : ContDiffAt ℝ ∞ H (s,0) := contMDiffAt_iff_contDiffAt.mp
    (hei.comp_of_eq hsm h0)
  have ht : Tendsto H (𝓝 (s,0)) (𝓝 (s,0)) :=
    by simpa only [he₀] using hs.continuousAt.tendsto
  refine ⟨H,he₀,hs,?_⟩
  have hm : V (s,0) ∈ e.target := by rw [h1]; exact e.map_source he
  filter_upwards [ht.eventually hU,hV,ht.eventually heu,hsm.continuousAt.eventually
    (e.open_target.mem_nhds hm)] with z hz hv hu hm'
  exact ⟨hz,hv,hu.trans (e.right_inv hm')⟩

section Geometric
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

lemma transition_jet (j : Jet x) (hx : run c.path s = x)
    (hU : GoodAt c U s) (hV : GoodAt c V s) :
    ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ ∀ᶠ z in 𝓝 (s,(0:ℝ)), V z = U (z.1,k*z.2) := by
  obtain ⟨H,he₀,hs,hg⟩ := factor hU hV
  have ht : Tendsto H (𝓝 (s,0)) (𝓝 (s,0)) :=
    by simpa only [he₀] using hs.continuousAt.tendsto
  obtain ⟨r,hr,hcrit⟩ := unique_critical j hx
  have hv : Tendsto V (𝓝 (s,0)) (𝓝 x) := by
    rw [← hV.center.trans hx]
    exact hV.self_of_nhds.1.1.continuousAt
  have hb : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), z.1 ∈ Metric.ball s r :=
    continuousAt_fst.eventually (Metric.ball_mem_nhds _ hr)
  have hf : ∀ᶠ z in 𝓝 (s,(0:ℝ)), (H z).1 = z.1 ∧ |(H z).2| = |z.2| := by
    filter_upwards [hb,ht.eventually hb,hg,hv.eventually hcrit] with z hz hu hm hc
    obtain ⟨hu',hv',he⟩ := hm
    have hl := hu'.2
    rw [he] at hl
    have he' := hc _ hu _ hz hl.2 hv'.2.2
    exact ⟨he',by rw [← hl.1,he',hv'.2.1]⟩
  obtain ⟨k,hk,hk'⟩ := rigid_sign hs.snd (hf.mono fun _ h => h.2)
  refine ⟨k,hk,?_⟩
  filter_upwards [hg,hf,hk'] with z hz hf' hk''
  rw [← hz.2.2,show H z = (z.1,k*z.2) from Prod.ext hf'.1 hk'']

variable [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

theorem transition (hU : GoodAt c U s) (hV : GoodAt c V s) :
    ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ ∀ᶠ z in 𝓝 (s,(0:ℝ)), V z = U (z.1,k*z.2) :=
  (jet (run c.path s)).elim (fun j => transition_jet j rfl hU hV)

end Geometric

variable {z : ℝ × ℝ} {a k : ℝ}

lemma DiffeoAt.congr (h : DiffeoAt U z) (he : V =ᶠ[𝓝 z] U) : DiffeoAt V z := by
  obtain ⟨hs,e,hz,he',hi⟩ := h
  exact ⟨hs.congr_of_eventuallyEq he,e,hz,he.trans he',by rw [he.self_of_nhds]; exact hi⟩

lemma Geom.congr (h : Geom c U z) (he : V =ᶠ[𝓝 z] U) : Geom c V z := by
  refine ⟨h.1.congr he,?_⟩
  rw [he.self_of_nhds]
  exact h.2

lemma GoodAt.congr (h : GoodAt c U s) (he : V =ᶠ[𝓝 (s,0)] U) : GoodAt c V s := by
  filter_upwards [h,eventually_eventually_nhds.mpr he] with z hz he'
  exact hz.congr he'

def move (a k : ℝ) (z : ℝ × ℝ) := (z.1+a,k*z.2)

@[simp] lemma move_zero (a k s : ℝ) : move a k (s,0) = (s+a,0) := by simp [move]

lemma move_smooth (a k : ℝ) : ContDiff ℝ ∞ (move a k) := by unfold move; fun_prop

lemma move_cont (a k : ℝ) : Continuous (move a k) := (move_smooth a k).continuous

lemma move_homeo (a : ℝ) (hk : k = 1 ∨ k = -1) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e : _ → _) = move a k ∧
      (e.symm : _ → _) = move (-a) k := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := move a k
      invFun := move (-a) k
      left_inv := by intro v; rcases hk with rfl | rfl <;> simp [move]
      right_inv := by intro v; rcases hk with rfl | rfl <;> simp [move]
      continuous_toFun := move_cont _ _
      continuous_invFun := move_cont _ _ }
  exact ⟨e,rfl,rfl⟩

lemma DiffeoAt.moved (h : DiffeoAt U (move a k z)) (hk : k = 1 ∨ k = -1) :
    DiffeoAt (U ∘ move a k) z := by
  obtain ⟨hs,e,hz,he,hi⟩ := h
  obtain ⟨f,hf,hf'⟩ := move_homeo a hk
  have hm : ContMDiffAt J₂ J₂ ∞ (move a k) z :=
    contMDiffAt_iff_contDiffAt.mpr (move_smooth a k).contDiffAt
  refine ⟨hs.comp _ hm,f.toOpenPartialHomeomorph.trans e,
    ⟨mem_univ _,by change f z ∈ e.source; rw [hf]; exact hz⟩,?_,?_⟩
  · change (U ∘ move a k) =ᶠ[𝓝 z] (e ∘ f)
    rw [hf]
    exact he.comp_tendsto hm.continuousAt
  · change ContMDiffAt J₀ J₂ ∞ (f.symm ∘ e.symm) (U (move a k z))
    rw [hf']
    exact (contMDiffAt_iff_contDiffAt.mpr (move_smooth (-a) k).contDiffAt).comp _ hi

lemma run_period (c : Seam.Loop M) (s : ℝ) (ha : (a:Circle) = 0) :
    run c.path (s+a) = run c.path s :=
  run_congr c.path (by rw [AddCircle.coe_add,ha,add_zero])

lemma Critical.moved {y : M} (h : Critical c (s+a) y) (ha : (a:Circle) = 0) :
    Critical c s y := by
  have hd := HasDerivAt.comp s (h := fun t : ℝ => t+a) (h₂ := fun t => dist (run c.path t) y ^ 2)
    h ((hasDerivAt_id' s).add_const a)
  simpa [Critical,Function.comp_def,run_period c _ ha] using hd

lemma Geom.moved (h : Geom c U (move a k z))
    (ha : (a:Circle) = 0) (hk : k = 1 ∨ k = -1) : Geom c (U ∘ move a k) z := by
  refine ⟨h.1.moved hk,?_,h.2.2.moved ha⟩
  have he := h.2.1
  change dist (run c.path (z.1+a)) (U (move a k z)) = |k*z.2| at he
  have hk' : |k| = 1 := by rcases hk with rfl | rfl <;> norm_num
  rw [run_period c _ ha,abs_mul,hk',one_mul] at he
  exact he

lemma GoodAt.moved (h : GoodAt c U (s+a))
    (ha : (a:Circle) = 0) (hk : k = 1 ∨ k = -1) : GoodAt c (U ∘ move a k) s := by
  have ht : Tendsto (move a k) (𝓝 (s,0)) (𝓝 (s+a,0)) := by
    simpa only [move_zero] using ((move_cont a k).continuousAt (x := (s,0))).tendsto
  exact (ht.eventually h).mono fun _ hz => hz.moved ha hk

def flipL (k : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma flip_apply (k : ℝ) (z : ℝ × ℝ) : flipL k z = (z.1,k*z.2) := rfl

lemma GoodAt.flip (h : GoodAt c U s) (hk : k = 1 ∨ k = -1) :
    GoodAt c (U ∘ flipL k) s := by
  have h' : GoodAt c U (s+0) := by simpa
  have he : move 0 k = flipL k := by ext <;> simp [move]
  rw [← he]
  exact h'.moved (by simp) hk

section Norm
variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

lemma cast_norm {x y : M} (e : x = y) (v : TangentSpace J₀ x) :
    ‖tangentSpaceCast J₀ x y v‖ = ‖v‖ := by subst y; rfl

lemma cast_inner {x y : M} (e : x = y) (v w : TangentSpace J₀ x) :
    ⟪tangentSpaceCast J₀ x y v,tangentSpaceCast J₀ x y w⟫ = ⟪v,w⟫ := by subst y; rfl

lemma NormalAt.congr (h : NormalAt U s) (he : V =ᶠ[𝓝 (s,0)] U) : NormalAt V s := by
  unfold NormalAt
  rw [he.mfderiv_eq]
  exact ⟨(cast_norm he.self_of_nhds.symm (mfderiv J₂ J₀ U (s,0) (0,1))).trans h.1,
    (cast_inner he.self_of_nhds.symm (mfderiv J₂ J₀ U (s,0) (1,0))
      (mfderiv J₂ J₀ U (s,0) (0,1))).trans h.2⟩

lemma NormalAt.flip (h : NormalAt U s) (hs : DiffeoAt U (s,0))
    (hk : k = 1 ∨ k = -1) : NormalAt (U ∘ flipL k) s := by
  have h₀ : flipL k (s,0) = (s,0) := by simp
  have hu : MDifferentiableAt J₂ J₀ U (flipL k (s,0)) := by
    rw [h₀]
    exact hs.1.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt J₂ J₂ (flipL k) (s,0) :=
    mdifferentiableAt_iff_differentiableAt.mpr (flipL k).differentiableAt
  have he := mfderiv_comp _ hu hf
  rw [mfderiv_eq_fderiv,(flipL k).fderiv] at he
  unfold NormalAt
  rw [he]
  change ‖mfderiv J₂ J₀ U (flipL k (s,0)) (flipL k (0,1))‖ = 1 ∧
    ⟪mfderiv J₂ J₀ U (flipL k (s,0)) (flipL k (1,0)),
      mfderiv J₂ J₀ U (flipL k (s,0)) (flipL k (0,1))⟫ = 0
  rw [h₀]
  rcases hk with rfl | rfl
  · simpa [NormalAt] using h
  simp only [flip_apply,neg_mul,one_mul,neg_zero]
  rw [show ((0,-1) : ℝ × ℝ) = -((0,1) : ℝ × ℝ) by simp,map_neg,norm_neg,inner_neg_right,h.2]
  simp [h.1]

variable [IsManifold J₀ ∞ M] [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

lemma GoodAt.normal (h : GoodAt c U s) : NormalAt U s := by
  obtain ⟨W,hw,hn⟩ := local_tube c s
  obtain ⟨k,hk,he⟩ := transition hw h
  exact (hn.flip hw.self_of_nhds.1 hk).congr he

end Norm

end BKP.Tube
