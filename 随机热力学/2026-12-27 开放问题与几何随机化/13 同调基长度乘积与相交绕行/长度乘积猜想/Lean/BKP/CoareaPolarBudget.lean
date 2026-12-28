module

public import BKP.CoareaPolarAreaTotal
public import BKP.CoareaPolarLabels
public import BKP.Constants

/-!
# 全局封帽面积和树的权预算

实际周长平方求和时，双侧缝有两个周长等于原缝长度的帽，
单侧缝只有一个周长为两倍缝长的帽。分组次序和同调计算相同。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}

namespace Labelling

variable {k l : ℕ} (L : Labelling S k l)

theorem plus_circ (i : Fin k) : S.circ (L.plus i).val.1 = (L.alpha i).2.length.toReal := by
  change (L.dbl i).val.path.length.toReal * S.turns (L.dbl i) = _
  rw [S.turns_one _ (L.two i),mul_one]
  rfl

theorem minus_circ (i : Fin k) : S.circ (L.minus i).val.1 = (L.alpha i).2.length.toReal :=
  L.plus_circ i

theorem single_circ (i : Fin l) :
    S.circ (L.single i).val.1 = (L.zeta i).2.length.toReal * 2 := by
  change (L.sgl i).val.path.length.toReal * S.turns (L.sgl i) = _
  rw [S.turns_two _ (L.one i)]
  rfl

theorem circ_sum : S.circSum =
    2 * (∑ i, (L.alpha i).2.length.toReal ^ 2) +
      4 * (∑ i, (L.zeta i).2.length.toReal ^ 2) := by
  rw [circSum,← Equiv.sum_comp L.sides,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i, S.circ (L.plus i).val.1 ^ 2) +
    ((∑ i, S.circ (L.minus i).val.1 ^ 2) + ∑ i, S.circ (L.single i).val.1 ^ 2) = _
  simp only [L.plus_circ, L.minus_circ, L.single_circ,mul_pow,← Finset.sum_mul]
  ring

include L in
theorem circ_le (ha : Seam.Admissible A) :
    S.circSum ≤ 2 * (k:ℝ) + 4 * (l:ℝ) := by
  have hv (i : ↥A) : i.val.path.length.toReal ^ 2 ≤ 1 := by
    have ht := (ENNReal.toReal_mono ENNReal.one_ne_top (ha.short _ i.property).le).trans_eq
      ENNReal.toReal_one
    exact pow_le_one₀ ENNReal.toReal_nonneg ht
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv (L.dbl i))
  have ho := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv (L.sgl i))
  rw [L.circ_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by simpa [alpha] using he) (by norm_num)
  exact mul_le_mul_of_nonneg_left (by simpa [zeta] using ho) (by norm_num)

end Labelling

variable
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]
  [Nonempty M] [CompactSpace M]

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)

theorem area_budget (ha : Seam.Admissible A) :
    letI := G.metric h
    surfaceArea S.Capped ≤ 21/20 * (surfaceArea M +
      (2 * ((evens A).card : ℝ) + 4 * (odds A).card) / (2 * π)) := by
  let _ := G.metric h
  let _ := borel S.Capped
  let _ : BorelSpace S.Capped := ⟨rfl⟩
  apply (G.capped_area h).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (S.labelling.circ_le ha) (by positivity))) (by norm_num)

theorem area_core {b : ℕ} (hb : surfaceArea M = b) (ha : Seam.Admissible A)
    (hr : 2 * (evens A).card + (odds A).card ≤ b) :
    letI := G.metric h
    32 * surfaceArea S.Capped ≤ 40 * (b:ℝ) + 17 * (odds A).card := by
  have ht := G.area_budget h ha
  rw [hb] at ht
  exact BKP.cap_area (by positivity) (by positivity) (by exact_mod_cast hr) ht

variable [MeasurableSpace S.Capped] [BorelSpace S.Capped]

theorem weight_budget (ha : Seam.Admissible A) :
    letI := G.metric h
    (∫ y, S.poleWeight y ∂areaMeasure S.Capped) ≤ 21/20 * (surfaceArea M +
      (2 * ((evens A).card : ℝ) + 4 * (odds A).card) / 4) := by
  apply (G.weighted_total h).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (S.labelling.circ_le ha) (by norm_num))) (by norm_num)

theorem weight_tree {b : ℕ} (hb : surfaceArea M = b) (ha : Seam.Admissible A)
    (hr : 2 * (evens A).card + (odds A).card ≤ b) :
    letI := G.metric h
    (∫ y, S.poleWeight y ∂areaMeasure S.Capped) ≤ 21/10 * (b:ℝ) := by
  have ht := G.weight_budget h ha
  rw [hb] at ht
  exact BKP.cap_weight (by positivity) (by exact_mod_cast hr) ht

end Comparison
end BKP.Tube.System
