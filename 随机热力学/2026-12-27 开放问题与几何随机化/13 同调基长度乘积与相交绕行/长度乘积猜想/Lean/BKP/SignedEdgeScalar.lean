module
public import BKP.SignedRead
public import BKP.CoareaSubmersion

/-!
# 在任意开边内点构造真正的正则横截函数

任选略早的参数 a。距离平方减掉在 s 处的常数，沿边等于显式二次多项式。
对角线附近的光滑性给出函数的局部光滑性。把右半段写成法坐标射线，
沿射线求导，排除该点为临界点的可能。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

open BKP.Segments BKP.Rounding BKP.Graph
namespace BKP.CoreIntegral.Drawing

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 95000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 只在 y 近 x 的范围使用第一变量的光滑性。 -/
theorem square_near (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 x, ContMDiffAt J L₁ ∞ (fun z : M => dist z y ^ 2) w := by
  let C := extChartAt J x
  have hc : ContinuousAt C x := continuousAt_extChartAt x
  have ht : Tendsto (fun y => (C x,C y)) (𝓝 x) (𝓝 (C x,C x)) :=
    tendsto_const_nhds.prodMk_nhds hc.tendsto
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (Diagonal.diagonal_smooth M x)),
    extChartAt_source_mem_nhds («I» := J) x] with y hy hy'
  have ht' : Tendsto (fun w => (C w,C y)) (𝓝 x) (𝓝 (C x,C y)) :=
    hc.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht'.eventually hy,
    extChartAt_source_mem_nhds («I» := J) x] with w hw hw'
  have hm : ContDiffAt ℝ ∞ (fun z : Plane =>
      Pair.squareDistance C.symm (z,C y)) (C w) :=
    hw.comp (f := fun z : Plane => (z,C y)) (C w) (contDiffAt_id.prodMk contDiffAt_const)
  have hd : ContMDiffAt J L₁ ∞
      (fun z : M => Pair.squareDistance C.symm (C z,C y)) w :=
    (contMDiffAt_iff_contDiffAt.mpr hm).comp w (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hw'))
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source («I» := J) x).mem_nhds hw'] with z hz
  rw [Pair.squareDistance]
  simp only [C.left_inv hz,C.left_inv hy']

variable {x y : M} (p : Path x y) (s : I)

omit [ChartedSpace Plane M] [IsManifold J ∞ M] [IsContMDiffRiemannianBundle J ∞ Plane
  (fun x : M => TangentSpace J x)] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] in
lemma edge_half (h : Minimizing p) (hs : s < 1) :
    Half (fun t => p.extend (s+t)) := by
  refine ⟨1-s,sub_pos.mpr hs,dist x y,?_⟩
  have ha (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1-s)) : (s:ℝ)+u ∈ Icc 0 1 :=
    ⟨add_nonneg s.property.1 hu.1,by linarith [hu.2]⟩
  intro a h₁ b h₂
  dsimp only
  rw [p.extend_apply (ha a h₁),p.extend_apply (ha b h₂),h,Subtype.dist_eq,Real.dist_eq]
  simp

theorem edge_velocity (hp : Minimizing p) (hj : Injective p) (hs : s < 1) :
    ∃ g : ℝ → M, g 0 = p s ∧ ContMDiffAt L₁ J ∞ g 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), g t = p.extend (s+t) := by
  let q := fun t : ℝ => p.extend (s+t)
  have hh : ContinuousAt q 0 := p.extend.continuous.continuousAt.comp (by fun_prop)
  have he : q 0 = p s := by simp [q]
  have hn : ∀ t : ℝ, 0 < t → t < 1 → q t ≠ p s := by
    intro t ht _ h
    have h₀ : (s:ℝ) < 1 := hs
    unfold q at h
    rcases le_total ((s:ℝ)+t) 1 with h'|h'
    · rw [p.extend_apply ⟨add_nonneg s.property.1 ht.le,h'⟩] at h
      exact (ne_of_gt (lt_add_of_pos_right (s:ℝ) ht)) (congrArg Subtype.val (hj h))
    rw [p.extend_of_one_le h'] at h
    exact hs.ne (hj (h.symm.trans p.target.symm))
  obtain ⟨C⟩ := normal_surface (Diagonal.diagonal_smooth M) (p s)
  obtain ⟨v,hv,r,hr,hr'⟩ := (edge_half p s hp hs).straight hh he hn C
  let g := fun t : ℝ => C.dec (t • v)
  refine ⟨g,?_,?_,?_⟩
  · simp [g,C.back]
  · obtain ⟨z,hz,hm,_⟩ := (Normal.ray_regular (C := C) hv).self_of_nhds
    change g 0 ∈ (extChartAt J z).source at hz
    rw [extChartAt_source] at hz
    apply (contMDiffAt_iff_of_mem_source (x := (0:ℝ)) (mem_chart_source _ _) hz).mpr
    refine ⟨?_,?_⟩
    · obtain ⟨K,U,hU,hK⟩ := C.lip
      have hc : ContinuousAt C.dec ((0:ℝ) • v) := by
        rw [zero_smul]
        exact hK.continuousOn.continuousAt hU
      exact hc.comp (f := fun t : ℝ => t • v) (by fun_prop)
    rw [extChartAt_model_space_eq_id]
    exact hm.contDiffWithinAt
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact (hr' t ⟨le_of_lt ht,le_of_lt ht'⟩).symm

theorem edge_noncritical (hp : Minimizing p) (hj : Injective p) (hs : s < 1)
    {f : M → ℝ} (hf : ContMDiffAt J L₁ ∞ f (p s)) {v : ℝ}
    (hv : HasDerivAt (f ∘ p.extend) v s) (hne : v ≠ 0) :
    mfderiv J L₁ f (p s) ≠ 0 := by
  obtain ⟨g,hg,hm,he⟩ := edge_velocity p s hp hj hs
  intro h
  have h₀ := hm.mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt J L₁ f (g 0) := by
    rw [hg]
    exact hf.mdifferentiableAt (by simp)
  have h₂ : mfderiv L₁ L₁ (f ∘ g) 0 = 0 := by
    rw [mfderiv_comp _ h₁ h₀]
    have hg' : mfderiv J L₁ f (g 0) = 0 := by rw [hg]; exact h
    rw [hg']
    rfl
  have h₃ : HasDerivAt (f ∘ g) 0 0 := by
    have hc := ((h₁.comp 0 h₀).differentiableAt).hasDerivAt
    have hder : deriv (f ∘ g) 0 = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      rw [mfderiv_eq_fderiv] at h₂
      exact DFunLike.congr_fun h₂ 1
    rwa [hder] at hc
  have hd : HasDerivAt ((f ∘ p.extend) ∘ (fun t : ℝ => (s:ℝ)+t)) v 0 := by
    have hv' : HasDerivAt (f ∘ p.extend) v ((s:ℝ)+0) := by rwa [add_zero]
    simpa only [mul_one] using hv'.comp 0 ((hasDerivAt_id' 0).const_add (s:ℝ))
  have hw : HasDerivWithinAt (f ∘ g) v (Ioi 0) 0 := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [he] with t ht
      exact congrArg f ht
    simp [hg]
  exact hne ((hw.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (h₃.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)))

/-- 沿边的角参数给出严格正导数，并在两侧取严格异号。 -/
theorem edge_scalar (hp : Minimizing p) (hj : Injective p) (hs : s ∈ Ioo (0:I) 1) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ᶠ y in 𝓝 (p s), ContMDiffAt J L₁ ∞ f y) ∧ f (p s) = 0 ∧
      mfderiv J L₁ f (p s) ≠ 0 ∧ (∃ v > 0, HasDerivAt (f ∘ p.extend) v s) ∧
      ∀ᶠ t in 𝓝 s, (t < s → f (p t) < 0) ∧ (s < t → 0 < f (p t)) := by
  have h₀ : 0 < (s:ℝ) := hs.1
  have h₁ : (s:ℝ) < 1 := hs.2
  have he : x ≠ y := fun h => zero_ne_one (hj (p.source.trans (h.trans p.target.symm)))
  have hh : Tendsto p.extend (𝓝[<] (s:ℝ)) (𝓝 (p s)) := by
    simpa using (p.extend.continuous.continuousWithinAt (x := (s:ℝ))
      (s := Iio (s:ℝ))).tendsto
  have ha : ∀ᶠ t : ℝ in 𝓝[<] (s:ℝ), 0 < t ∧ t < (s:ℝ) :=
    ((eventually_gt_nhds h₀).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨a,⟨ha₀,ha₁⟩,ha'⟩ := (ha.and (hh.eventually (square_near (p s)))).exists
  let u : I := ⟨a,ha₀.le,(ha₁.trans h₁).le⟩
  rw [p.extend_apply u.property] at ha'
  let f := fun x : M => dist x (p u) ^ 2 - dist (p s) (p u) ^ 2
  let k := dist x y ^ 2
  have hk : 0 < k := pow_pos (dist_pos.mpr he) _
  have hform (t : I) : f (p t) = k * ((t:ℝ)-a)^2 - dist (p s) (p u)^2 := by
    dsimp only [f,k]
    rw [hp,Subtype.dist_eq,Real.dist_eq,mul_pow,sq_abs]
  have hm : ∀ᶠ y in 𝓝 (p s), ContMDiffAt J L₁ ∞ f y :=
    ha'.mono (fun _ h => h.sub contMDiffAt_const)
  have hv : 0 < k * (2 * ((s:ℝ)-a)) := by have := sub_pos.mpr ha₁; positivity
  have hd : HasDerivAt (f ∘ p.extend) (k * (2 * ((s:ℝ)-a))) s := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ =>
      k * (t-a)^2 - dist (p s) (p u)^2)
    · simpa using (((((hasDerivAt_id' (s:ℝ)).sub_const a).fun_pow 2).const_mul k).sub_const
        (dist (p s) (p u)^2))
    filter_upwards [Ioo_mem_nhds h₀ h₁] with t ht
    rw [Function.comp_apply,p.extend_apply (Ioo_subset_Icc_self ht)]
    exact hform _
  refine ⟨f,by unfold f; fun_prop,hm,sub_self _,
    edge_noncritical p s hp hj hs.2 hm.self_of_nhds hd hv.ne',⟨_,hv,hd⟩,?_⟩
  have hzero : k * ((s:ℝ)-a)^2 - dist (p s) (p u)^2 = 0 :=
    (hform s).symm.trans (sub_self _)
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (eventually_gt_nhds ha₁)] with t ht
  rw [hform]
  constructor
  · intro h
    have hd : (t:ℝ) < s := h
    have hb := pow_lt_pow_left₀ (sub_lt_sub_right hd a) (sub_nonneg.mpr ht.le)
      (by decide : 2 ≠ 0)
    linarith only [hzero,mul_lt_mul_of_pos_left hb hk]
  intro h
  have hd : (s:ℝ) < t := h
  have hb := pow_lt_pow_left₀ (sub_lt_sub_right hd a) (sub_nonneg.mpr ha₁.le)
    (by decide : 2 ≠ 0)
  linarith only [hzero,mul_lt_mul_of_pos_left hb hk]

variable {V E : Type*} (D : Drawing M V E)

theorem edge_function (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (e : E) (s : I) (hs : s ∈ Ioo (0:I) 1) :
    ∃ f : M → ℝ, ContMDiffAt J L₁ ∞ f (D.path e s) ∧ f (D.path e s) = 0 ∧
      mfderiv J L₁ f (D.path e s) ≠ 0 ∧
      ∀ᶠ t in 𝓝 s, (t < s → f (D.path e t) < 0) ∧ (s < t → 0 < f (D.path e t)) := by
  obtain ⟨f,_,h₁,h₂,h₃,_,h₄⟩ := edge_scalar (D.path e) s (hd e) (hr.inj e) hs
  exact ⟨f,h₁.self_of_nhds,h₂,h₃,h₄⟩

omit [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] in
/-- 正则性在光滑函数的定义域内是开条件。 -/
theorem scalar_open {f : M → ℝ} {a : M} (hs : ∀ᶠ y in 𝓝 a, ContMDiffAt J L₁ ∞ f y)
    (hn : mfderiv J L₁ f a ≠ 0) : ∀ᶠ y in 𝓝 a, mfderiv J L₁ f y ≠ 0 := by
  obtain ⟨C,ha⟩ := Coarea.Patch.exists_at a
  have hv : Coarea.slope f a ≠ 0 := by
    let _ := normedAddCommGroupTangentSpaceVectorSpace (f a)
    let _ := normedSpaceTangentSpaceVectorSpace (f a)
    unfold Coarea.slope
    exact fun h => hn (ContinuousLinearMap.opNorm_zero_iff _ |>.mp h)
  obtain ⟨hd,he⟩ := C.local_nonzero ha (hs.self_of_nhds.of_le (by simp)) hv
  have hg := (hd.continuousAt_fderiv one_ne_zero).eventually_ne he
  filter_upwards [C.e.open_target.mem_nhds ha,hs,(C.e.continuousAt_symm ha).eventually hg]
    with y hy hs' hn'
  intro h
  apply hn'
  have hm : MDifferentiableAt J L₁ f (C.e (C.e.symm y)) := by
    rw [C.e.right_inv hy]
    exact hs'.mdifferentiableAt (by simp)
  have h' := mfderiv_comp (C.e.symm y) hm (C.diff (C.e.map_target hy))
  have hy' : mfderiv J L₁ f (C.e (C.e.symm y)) = 0 := by rw [C.e.right_inv hy]; exact h
  rw [hy', ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at h'
  apply ContinuousLinearMap.ext
  intro v
  have hv' := DFunLike.congr_fun h' ((NormedSpace.fromTangentSpace (C.e.symm y)).symm v)
  change _ = (0 : TangentSpace L₁ (f (C.e (C.e.symm y)))) at hv'
  have e := congrArg (NormedSpace.fromTangentSpace _) hv'
  simp at e
  exact e

theorem edge_regular (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (e : E) (s : I) (hs : s ∈ Ioo (0:I) 1) :
    ∃ f : M → ℝ, (∀ᶠ y in 𝓝 (D.path e s), ContMDiffAt J L₁ ∞ f y ∧ mfderiv J L₁ f y ≠ 0) ∧
      f (D.path e s) = 0 ∧
      ∀ᶠ t in 𝓝 s, (t < s → f (D.path e t) < 0) ∧ (s < t → 0 < f (D.path e t)) := by
  obtain ⟨f,_,h₁,h₂,h₃,_,h₄⟩ := edge_scalar (D.path e) s (hd e) (hr.inj e) hs
  exact ⟨f,h₁.and (scalar_open h₁ h₃),h₂,h₄⟩

end BKP.CoreIntegral.Drawing
