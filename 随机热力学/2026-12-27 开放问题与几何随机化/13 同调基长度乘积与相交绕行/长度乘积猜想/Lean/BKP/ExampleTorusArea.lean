module
public import BKP.ExampleTorusRank

/-! # 平坦方环面的黎曼面积

平移商图中的两个坐标向量正交归一。以半开单位方形作为基本域，
局部面积等于平面测度，由可测分割合并为全局面积恰等于一。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle BKP.Coarea
open scoped Bundle ContDiff Topology ENNReal RealInnerProductSpace Classical

namespace BKP.ExampleTorus

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000

/-- 由局部平移直接计算平面商映射的微分。 -/
theorem quotient_mdiff (v : Plane) : MDifferentiableAt J J quotient v := by
  rw [mdifferentiableAt_iff_target]
  refine ⟨quotient_local.continuous.continuousAt, ?_⟩
  rw [mdifferentiableAt_iff_differentiableAt]
  change DifferentiableAt ℝ (chart (quotient v) ∘ quotient) v
  exact (differentiableAt_id.add_const _).congr_of_eventuallyEq (translation _ _ (chart_source _))

theorem quotient_deriv (v w : Plane) : mfderiv J J quotient v w = w := by
  rw [mfderiv,ite_eq_left (quotient_mdiff v)]
  change fderivWithin ℝ (chart (quotient v) ∘ quotient) (range (id : Plane → Plane)) v w = w
  rw [range_id,fderivWithin_univ,(translation _ _ (chart_source _)).fderiv_eq]
  exact congrArg (fun f : Plane →L[ℝ] Plane ↦ f w)
    (((hasFDerivAt_id (𝕜 := ℝ) v).add_const (chart (quotient v) (quotient v) - v)).fderiv)

def parameter (p : Point) := quotient (Tube.coordinates.symm p)

theorem parameter_continuous : Continuous parameter :=
  quotient_local.continuous.comp Tube.coordinates.symm.continuous

def patch (x : T) : Patch T where
  e := Tube.planar.trans (chart x).symm
  forward := by
    have h : ContMDiffOn J J ∞ (chart x).symm (chart x).target :=
      contMDiffOn_chart_symm (I := J) (x := x)
    apply ContMDiffOn.of_le _ (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by simp)
    apply h.comp Tube.planar_diff.contMDiffOn
    intro _ hp
    exact hp.2
  backward := by
    have h : ContMDiffOn J J ∞ (chart x) (chart x).source :=
      contMDiffOn_chart (I := J) (x := x)
    apply ContMDiffOn.of_le _ (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by simp)
    apply Tube.planar_diff_inv.comp_contMDiffOn
    apply h.mono
    intro _ hp
    exact hp.1

theorem patch_map (x : T) : ⇑(patch x).e = parameter := by
  change (chart x).symm ∘ Tube.planar = _
  rw [chart_inverse]
  rfl

theorem patch_field (x : T) (p u : Point) :
    (patch x).field u p = Tube.coordinates.symm u := by
  change (show Plane from mfderiv P J (patch x).e p u) = _
  rw [patch_map]
  change (show Plane from mfderiv P J (quotient ∘ Tube.planar) p u) = _
  rw [mfderiv_comp p (quotient_mdiff _) (Tube.planar_diff.mdifferentiable (by simp) p)]
  change (show Plane from mfderiv J J quotient _ (mfderiv P J Tube.planar p u)) = _
  rw [quotient_deriv]
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun f : Point →L[ℝ] Plane ↦ f u) (Tube.coordinates.symm.toContinuousLinearMap.fderiv)

theorem patch_coeff (x : T) {p : Point} (hp : p ∈ (patch x).e.source) (v w : Point) :
    (patch x).coeff v w p = w.1 * v.1 + w.2 * v.2 := by
  rw [Patch.coeff_source _ hp]
  change dot ((patch x).field v p) ((patch x).field w p) = _
  rw [patch_field,patch_field]
  change ⟪Tube.coordinates.symm v,Tube.coordinates.symm w⟫ = _
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  rfl

theorem patch_det (x : T) {p : Point} (hp : p ∈ (patch x).e.source) :
    ((patch x).form p).det = 1 := by
  simp [Patch.form,Form.det,patch_coeff x hp]

/-- 两个坐标各取半开区间，边界上的点与内部一样各有唯一表示。 -/
def square : Set Point := Ico 0 (0+1 : ℝ) ×ˢ Ico 0 (0+1 : ℝ)

theorem square_injective : InjOn parameter square := by
  rintro p hp q hq h
  simp only [parameter,quotient,Tube.coordinates.apply_symm_apply] at h
  change (wrap p.1,wrap p.2) = (wrap q.1,wrap q.2) at h
  exact Prod.ext
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico hp.1 hq.1).mp (congrArg Prod.fst h))
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico hp.2 hq.2).mp (congrArg Prod.snd h))

theorem square_full : parameter '' square = univ := by
  apply eq_univ_of_forall
  rintro ⟨x,y⟩
  let c := AddCircle.equivIco (1 : ℝ) 0
  refine ⟨((c x).val,(c y).val), ⟨(c x).property,(c y).property⟩, ?_⟩
  simp only [parameter,quotient,Tube.coordinates.apply_symm_apply]
  exact congrArg₂ Prod.mk (AddCircle.coe_equivIco (a := 0) (y := x))
    (AddCircle.coe_equivIco (a := 0) (y := y))

theorem square_area : plane square = 1 := by
  rw [plane,square,Measure.prod_prod,Real.volume_Ico]
  norm_num

local instance measurable : MeasurableSpace T := borel T
local instance borel_torus : BorelSpace T := ⟨rfl⟩

theorem patch_area (x : T) {s : Set Point} (hm : MeasurableSet s) (hs : s ⊆ (patch x).e.source) :
    μHE[2] (parameter '' s) = plane s := by
  rw [← patch_map x, (patch x).area_of_chart hm hs]
  calc
    _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂plane := by
      apply setLIntegral_congr_fun hm
      intro p hp
      simp [patch_det x (hs hp)]
    _ = _ := by simp

/-- 将任意一点的邻域平移至固定图所选的那一份提升上。 -/
theorem local_area (p : Point) :
    ∃ W : Set Point, IsOpen W ∧ p ∈ W ∧
      ∀ s : Set Point, MeasurableSet s → s ⊆ W → μHE[2] (parameter '' s) = plane s := by
  let x := parameter p
  let δ := Tube.coordinates (chart x x) - p
  let W := (fun z ↦ z + δ) ⁻¹' (patch x).e.source
  have hδ : ∀ z, parameter (z + δ) = parameter z := by
    intro z
    have hx : quotient (chart x x) = x := chart_quotient x (chart_source x)
    simp only [parameter,δ,map_add,map_sub,Tube.coordinates.symm_apply_apply,
      quotient_add,quotient_sub,hx]
    change quotient (Tube.coordinates.symm z) + (x - x) = _
    rw [sub_self,add_zero]
  refine ⟨W, (patch x).e.open_source.preimage (continuous_id.add continuous_const), ?_, ?_⟩
  · change p + (Tube.coordinates (chart x x) - p) ∈ (patch x).e.source
    rw [add_comm, sub_add_cancel]
    refine ⟨Set.mem_univ _,?_⟩
    change Tube.coordinates.symm (Tube.coordinates (chart x x)) ∈ (chart x).target
    rw [Tube.coordinates.symm_apply_apply]
    exact (chart x).map_source (chart_source x)
  intro s hm hs
  let t := (fun z ↦ z + -δ) ⁻¹' s
  have ht : MeasurableSet t := hm.preimage (measurable_id.add measurable_const)
  have hu : t ⊆ (patch x).e.source := by
    intro z hz
    have h := hs hz
    change z + -δ + δ ∈ (patch x).e.source at h
    simpa only [neg_add_cancel_right] using h
  have hi : parameter '' s = parameter '' t := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z + δ, by simpa [t] using hz,hδ z⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z + -δ,hz,by simpa using (hδ (z + -δ)).symm⟩
  rw [hi,patch_area x ht hu]
  exact measure_preimage_add_right (volume : Measure Point) (-δ) s

theorem area_one : surfaceArea T = 1 := by
  have hs : MeasurableSet square := measurableSet_Ico.prod measurableSet_Ico
  have h := compare_on_cover (μ := plane) (τ := (μHE[2] : Measure T))
    (b := 1) square_injective
    (fun _ hu hm ↦ hm.image_of_measurable_injOn parameter_continuous.measurable
      (square_injective.mono hu))
    (by
      intro p _
      obtain ⟨W,hW,hp,he⟩ := local_area p
      exact ⟨W,hW,hp,fun s hm hu ↦ by simp [he s hm hu]⟩)
    hs Subset.rfl
  rw [square_area,square_full,one_mul,one_mul] at h
  rw [← total_area T,le_antisymm h.1 h.2, ENNReal.toReal_one]

end BKP.ExampleTorus
