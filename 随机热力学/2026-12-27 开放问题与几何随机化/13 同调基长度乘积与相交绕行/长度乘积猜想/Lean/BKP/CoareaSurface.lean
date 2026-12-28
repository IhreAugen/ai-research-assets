module

public import BKP.CoareaNormalization
public import BKP.CoareaCoordinates
public import BKP.CoareaUses
public import BKP.AreaPositive

/-!
# 原稿所用曲面面积与共面积测度的一致性

二维的欧氏归一化恰是目标定理中的面积。对紧黎曼曲面，
无须额外输入面积有限性，也不要求一维 Hausdorff 测度在曲面上 σ 有限。
-/

@[expose] public noncomputable section

open Set MeasureTheory Bundle Manifold
open scoped Bundle ContDiff ENNReal NNReal

namespace BKP.Coarea

variable {X : Type*} [MetricSpace X] [m : MeasurableSpace X] [hX : BorelSpace X]

/-- 统一不同文件中由 Borel 结构给出的同一个面积。 -/
theorem total_area (X : Type*) [MetricSpace X] [m : MeasurableSpace X] [hX : BorelSpace X] :
    (μHE[2] (univ : Set X)).toReal = surfaceArea X := by
  rw [area_toReal]
  have hm : m = borel X := hX.measurable_eq
  subst m
  rfl

theorem area_measure : (μHE[2] : Measure X) = ENNReal.ofReal (Real.pi/4) • μH[2] := by
  ext s _
  exact area_eq_pi_div_four s

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem finite_surface : IsFiniteMeasure (μHE[2] : Measure M) := by
  constructor
  rw [area_eq_pi_div_four]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top finite_area

/-- 在紧曲面上把层集弧长限于任意 Borel 子集，梯度上界是常数 K。 -/
theorem surface_levels {f g : M → ℝ} {K : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hs : volume (f '' {x | g x = 0}) = 0)
    (hc : ∀ x ∈ regular g, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (Coordinates f g U))
    (hb : ∀ᵐ x ∂μHE[2], g x ≤ K) {E : Set M} (hE : MeasurableSet E) :
    (∀ᵐ a : ℝ, μH[1] {x | f x = a ∧ x ∈ E} < ⊤) ∧
    Integrable (fun a : ℝ ↦ (μH[1] : Measure M).real {x | f x = a ∧ x ∈ E}) volume ∧
    (∫ a : ℝ, (μH[1] : Measure M).real {x | f x = a ∧ x ∈ E}) =
      ∫ x, E.indicator g x ∂μHE[2] := by
  let _ := finite_surface (M := M)
  exact (Atlas.of_coordinates hf hg hs hc).unweighted hb hE

end BKP.Coarea
