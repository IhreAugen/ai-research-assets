module

public import BKP.CoareaSubmersion
public import BKP.CoareaSurface

/-!
# 微分的范数与全局共面积

对 C¹ 函数，反函数定理提供全部正则坐标。微分范数的可测性
由这些图上的连续表达式和补集上的零值得到。本模块先假定临界值
组成零测集，然后推出任意 Borel 子集和可测权上的共面积公式。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal Classical
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  {f : M → ℝ}

namespace Patch

variable (C : Patch M)

omit [IsManifold J ∞ M] in
theorem regular_image (ha : C.Adapted f) : C.e.target ⊆ regular (slope f) := by
  rw [Set.subset_def]
  intro x hx
  have hp := C.e.map_target hx
  have h : 0 < slope f (C.e (C.e.symm x)) :=
    Form.grad_pos (C.positive hp) (C.gradient ha hp)
  rw [C.e.right_inv hx] at h
  exact h.ne'

omit [IsManifold J ∞ M] in
theorem slope_eq (ha : C.Adapted f) {x : M} (hx : x ∈ C.e.target) :
    slope f x = Real.sqrt ((C.form (C.e.symm x)).zz / (C.form (C.e.symm x)).det) := by
  have hp := C.e.map_target hx
  have hd := Form.det_pos (C.positive hp)
  have hg : (C.form (C.e.symm x)).grad (slope f (C.e (C.e.symm x))) :=
    C.gradient ha hp
  rw [C.e.right_inv hx] at hg
  rw [← (eq_div_iff hd.ne').mpr (Form.norm_det hg), Real.sqrt_sq hg.1]

variable [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]

theorem slope_cont (ha : C.Adapted f) {x : M} (hx : x ∈ C.e.target) :
    ContinuousAt (slope f) x := by
  have hp := C.e.map_target hx
  have h := C.pullback.regular
  have hs := h.opened.mem_nhds (show C.e.symm x ∈ C.tensor.V from hp)
  have hq := (h.zz.continuousAt hs).div (h.det.continuousAt hs)
    (Form.det_pos (C.positive hp)).ne'
  apply (hq.sqrt.comp (C.e.symm.continuousAt hx)).congr
  filter_upwards [C.e.open_target.mem_nhds hx] with y hy
  exact (C.slope_eq ha hy).symm

end Patch

theorem open_regular (hf : ContMDiff J L₁ 1 f) : IsOpen (regular (slope f)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨C,hc,ha⟩ := regular_patch (hf x) hx
  exact mem_of_superset (C.e.open_target.mem_nhds hc) (C.regular_image ha)

variable [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]

theorem measurable_slope (hf : ContMDiff J L₁ 1 f) : Measurable (slope f) := by
  have h₁ : ContinuousOn (slope f) (regular (slope f)) := by
    intro x hx
    obtain ⟨C,hc,ha⟩ := regular_patch (hf x) hx
    exact (C.slope_cont ha hc).continuousWithinAt
  have h₂ : ContinuousOn (slope f) (regular (slope f))ᶜ := by
    apply (continuousOn_const (c := (0 : ℝ))).congr
    exact fun _ hx ↦ not_not.mp hx
  simpa using h₁.measurable_piecewise h₂ (open_regular hf).measurableSet

variable [IsRiemannianManifold J M] [SecondCountableTopology M]

/-- 由正则点的微分非零得到坐标图，从而推出无权、带权两种公式。
唯一关于临界点的额外输入是其函数值集合零测。 -/
theorem Atlas.of_C1_sard (hf : ContMDiff J L₁ 1 f)
    (hs : volume (f '' {x | slope f x = 0}) = 0) :
    Atlas μHE[2] μH[1] f (slope f) := by
  apply Atlas.of_coordinates hf.continuous.measurable (measurable_slope hf) hs
  intro x hx
  obtain ⟨C,hc,ha⟩ := regular_patch (hf x) hx
  exact ⟨C.e.target, C.e.open_target, hc, ⟨C.toCoordinates ha⟩⟩

/-- 可测子集不必正则，也无需在一维测度意义下有限。 -/
theorem weighted_C1_sard (hf : ContMDiff J L₁ 1 f)
    (hs : volume (f '' {x | slope f x = 0}) = 0)
    {w : M → ℝ} (hw : Measurable w) (h₀ : ∀ᵐ x ∂μHE[2], 0 ≤ w x)
    (hi : Integrable (fun x ↦ w x * slope f x) μHE[2]) {E : Set M} (hE : MeasurableSet E) :
    let ν := (μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))
    (∀ᵐ a : ℝ, ν {x | f x = a ∧ x ∈ E} < ⊤) ∧
    Integrable (fun a : ℝ ↦ ν.real {x | f x = a ∧ x ∈ E}) volume ∧
    (∫ a : ℝ, ν.real {x | f x = a ∧ x ∈ E}) =
      ∫ x, E.indicator (fun z ↦ w z * slope f z) x ∂μHE[2] :=
  (Atlas.of_C1_sard hf hs).weighted hw h₀ hi hE

end BKP.Coarea
