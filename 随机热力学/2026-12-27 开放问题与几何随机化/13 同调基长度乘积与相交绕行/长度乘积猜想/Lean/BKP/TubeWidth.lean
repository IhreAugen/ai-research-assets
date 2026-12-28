module
public import BKP.TubeGlue

/-!
# 统一管宽与嵌入的法向带

在紧基本域上分别取得光滑性和局部单射性的统一管宽。
对间距至多半周的点，中心线上若重合，由单圈性必在同一参数；
此时局部逆阻止邻近横向纤维再次相交。其余参数通过整数平移处理。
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

abbrev Strip := ℝ × ℝ

lemma DiffeoAt.locally_injective {z : Strip} (h : DiffeoAt U z) :
    ∀ᶠ p in 𝓝 (z,z), U p.1 = U p.2 → p.1 = p.2 := by
  obtain ⟨_,e,hz,he,_⟩ := h
  have hv : ∀ᶠ t in 𝓝 z, t ∈ e.source ∧ U t = e t :=
    (e.open_source.eventually_mem hz).and he
  filter_upwards [continuousAt_fst.eventually hv,continuousAt_snd.eventually hv]
    with p h₁ h₂
  exact fun h' => e.injOn h₁.1 h₂.1 (h₁.2.symm.trans (h'.trans h₂.2))

lemma pair_control (h : ∀ t, GoodAt c U t) (s t : ℝ) :
    ∀ᶠ p : Strip × Strip in 𝓝 ((s,0),(t,0)),
      |p.1.1 - p.2.1| ≤ 1/2 → U p.1 = U p.2 → p.1 = p.2 := by
  by_cases hb : |s-t| ≤ 1/2
  · by_cases he : U (s,0) = U (t,0)
    · have hi : Simple c.path := simple_iff.mpr c.simple
      have he' : (s:Circle) = t := hi
        ((h s).center.symm.trans (he.trans (h t).center))
      have heq := coe_short (show |s-t| < 1 by linarith) he'
      subst t
      exact (h s).self_of_nhds.1.locally_injective.mono (fun _ hp _ => hp)
    have hu : ContinuousAt (fun p : Strip × Strip => U p.1) ((s,0),(t,0)) :=
      (h s).self_of_nhds.1.1.continuousAt.comp (f := Prod.fst) (x := ((s,0),(t,0))) continuousAt_fst
    have hv : ContinuousAt (fun p : Strip × Strip => U p.2) ((s,0),(t,0)) :=
      (h t).self_of_nhds.1.1.continuousAt.comp (f := Prod.snd) (x := ((s,0),(t,0))) continuousAt_snd
    filter_upwards [(hu.dist hv).eventually (lt_mem_nhds (dist_pos.mpr he))] with p hp
    exact fun _ he' => False.elim (dist_pos.mp hp he')
  have hd : Continuous (fun p : Strip × Strip => |p.1.1 - p.2.1|) := by fun_prop
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (not_le.mp hb))] with p hp
  exact fun h' => False.elim (not_le.mpr hp h')

/-- 紧基本域上统一管宽。 -/
lemma compact_width {K : Set Strip} (hK : IsCompact K) (P : Strip × Strip → Prop)
    (h : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u,(0:Strip)), P p) :
    ∃ d > 0, ∀ u ∈ K, ∀ v : Strip, |v.1| < d → |v.2| < d → P (u,v) := by
  have hs : K ×ˢ {(0:Strip)} ⊆ interior {p | P p} := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hv' : v = 0 := hv
    subst v
    exact mem_interior_iff_mem_nhds.mpr (h u hu)
  obtain ⟨A,B,_,hB,hA',hB',hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hs
  obtain ⟨d,hd,hdb⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hB' (mem_singleton _)))
  refine ⟨d,hd,?_⟩
  intro u hu v h₁ h₂
  have hv : v ∈ Metric.ball (0:Strip) d := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt h₁ h₂
  exact interior_subset (hsub (show (u,v) ∈ A ×ˢ B from ⟨hA' hu,hdb hv⟩))

def bounded (c : Seam.Loop M) (U : Strip → M) (d : ℝ) :=
  ∀ z w : Strip, z.1 ∈ Icc (0:ℝ) 1 → w.1 ∈ Icc (-1:ℝ) 2 →
    |z.2| < d → |w.2| < d → Geom c U z ∧
      (|z.1 - w.1| ≤ 1/2 → U z = U w → z = w)

lemma bounded_width (h : ∀ t, GoodAt c U t) : ∃ d > 0, bounded c U d := by
  let K := (Icc (0:ℝ) 1) ×ˢ Icc (-1:ℝ) 2
  let F : Strip × Strip → Strip × Strip := fun p =>
    ((p.1.1,p.2.1),(p.1.2,p.2.2))
  let P := fun p : Strip × Strip => Geom c U (F p).1 ∧
    (|(F p).1.1 - (F p).2.1| ≤ 1/2 → U (F p).1 = U (F p).2 → (F p).1 = (F p).2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF : Continuous F := by unfold F; fun_prop
  have hp : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u,(0:Strip)), P p := by
    intro u _
    have ht : Tendsto F (𝓝 (u,(0:Strip))) (𝓝 ((u.1,0),(u.2,0))) := hF.continuousAt
    exact (ht.fst_nhds.eventually (h u.1)).and (ht.eventually (pair_control h _ _))
  obtain ⟨d,hd,hg⟩ := compact_width hK P hp
  exact ⟨d,hd,fun z w hz hw h₁ h₂ =>
    hg (z.1,w.1) ⟨hz,hw⟩ (z.2,w.2) h₁ h₂⟩

variable {k d : ℝ}

def NearControl (c : Seam.Loop M) (U : Strip → M) (d : ℝ) :=
  ∀ z w : Strip, |z.2| < d → |w.2| < d → |z.1 - w.1| ≤ 1/2 →
    Geom c U z ∧ (U z = U w → z = w)

omit [MetricSpace M] [ChartedSpace Plane M] in
lemma Twisted.eq (ht : Twisted U k) (n : ℤ) (z : Strip) :
    U (move n (k^n) z) = U z := congrFun (ht n) z

lemma move_abs (hk : k = 1 ∨ k = -1) (n : ℤ) (z : Strip) :
    |(move n (k^n) z).2| = |z.2| := by
  simp only [move,abs_mul,sign_abs (sign_pow hk n),one_mul]

lemma bounded.global (hb : bounded c U d) (hk : k = 1 ∨ k = -1) (ht : Twisted U k) :
    NearControl c U d := by
  intro z w hz hw hzw
  let n := -⌊z.1⌋
  let T := move n (k^n)
  have hz' : (T z).1 ∈ Icc (0:ℝ) 1 := by
    have he : (T z).1 = Int.fract z.1 := by simp [T,move,n,Int.fract,sub_eq_add_neg]
    rw [he]
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hd : |(T z).1 - (T w).1| ≤ 1/2 := by
    simp only [T,move,add_sub_add_right_eq_sub]
    exact hzw
  have hw' : (T w).1 ∈ Icc (-1:ℝ) 2 := by
    obtain ⟨ha,hb'⟩ := abs_le.mp hd
    exact ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
  have h₁ : |(T z).2| < d := (move_abs hk n z).trans_lt hz
  have h₂ : |(T w).2| < d := (move_abs hk n w).trans_lt hw
  obtain ⟨hg,hi⟩ := hb _ _ hz' hw' h₁ h₂
  have hf := hg.moved (coe_int n) (sign_pow hk n)
  rw [ht n] at hf
  refine ⟨hf,?_⟩
  intro he
  obtain ⟨f,he',_⟩ := move_homeo n (sign_pow hk n)
  apply f.injective
  rw [he']
  exact hi hd ((ht.eq _ _).trans (he.trans (ht.eq _ _).symm))

lemma NearControl.full (hb : NearControl c U d) (hk : k = 1 ∨ k = -1) (ht : Twisted U k)
    (z w : Strip) (hz : |z.2| < d) (hw : |w.2| < d) (hd : |z.1-w.1| < 1)
    (he : U z = U w) : z = w := by
  by_cases hn : |z.1-w.1| ≤ 1/2
  · exact (hb _ _ hz hw hn).2 he
  have hs : ∃ n : ℤ, |z.1-(w.1+n)| ≤ 1/2 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
    rcases lt_or_ge (z.1-w.1) 0 with hl | hl
    · rw [abs_of_neg hl] at hn
      exact ⟨-1,by push_cast; rw [abs_le]; constructor <;> linarith⟩
    rw [abs_of_nonneg hl] at hn
    exact ⟨1,by push_cast; rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨n,hₙ⟩ := hs
  have hv := (hb z (move n (k^n) w) hz ((move_abs hk n w).trans_lt hw) hₙ).2
    (he.trans (ht.eq n w).symm)
  have h₀ : (z.1 : Circle) = w.1 := by
    rw [show z.1 = w.1 + (n : ℝ) from congrArg Prod.fst hv,AddCircle.coe_add,coe_int,add_zero]
  exact False.elim (hn (by rw [coe_short hd h₀,sub_self,abs_zero]; norm_num))

omit [MetricSpace M] [ChartedSpace Plane M] in
lemma Twisted.period (ht : Twisted U k) (hk : k = 1 ∨ k = -1) (s r : ℝ) :
    U (s+1,r) = U (s,k*r) := by
  simpa [move,sign_invol hk] using ht.eq 1 (s,k*r)

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

/-- 任意实际光滑嵌入圈均有正管宽。符号记录法线绕圈后的单值性。
在中心横截面，横向为单位法向，并在整条管带内保证临界法足条件。 -/
theorem normal_band (c : Seam.Loop M) :
    ∃ B : Band c, Orthogonal B ∧ Twisted B.U B.sign ∧
      ∀ z : Strip, |z.2| < B.width → Geom c B.U z := by
  obtain ⟨U,k,hk,ht,hg⟩ := global_chart c
  obtain ⟨d,hd,hb⟩ := bounded_width hg
  have hc := hb.global hk ht
  have hp : ∀ z : Strip, |z.2| < d → Geom c U z :=
    fun z hz => (hc z z hz hz (by simp)).1
  let B : Band c :=
    { U := U
      sign := k
      width := d
      pos := hd
      signs := hk
      center := fun s => (hg s).center
      period := fun s r _ => ht.period hk s r
      diffeo := fun z hz => (hp z hz).1
      distance := fun s r hr => (hp (s,r) hr).2.1
      unique := hc.full hk ht }
  exact ⟨B,fun t => (hg t).normal,ht,hp⟩

theorem band_exists (c : Seam.Loop M) : ∃ B : Band c, Orthogonal B := by
  obtain ⟨B,hB,_⟩ := normal_band c
  exact ⟨B,hB⟩

end BKP.Tube
