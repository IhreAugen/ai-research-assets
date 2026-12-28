module

public import BKP.CoareaPolarAreaBase
public import BKP.CoareaSurface

/-!
# 由逐图估计得到完整封帽面的普通和加权总面积

以开底面和所有闭帽覆盖曲面，按实际的赤道周长平方求和。
额外给出极点权的可积性，避免从形式上的实积分值反推有效的树预算。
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
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

variable [CompactSpace M] [Nonempty M] [MeasurableSpace S.Capped] [BorelSpace S.Capped]

def circSum (S : System A) := ∑ a : S.Side, S.circ a.val.1 ^ 2

omit [BorelSpace S.Capped] in
theorem mass_bound (τ : Measure S.Capped) {d : ℝ} (hd : 0 < d)
    (hb : τ S.fromSurface.target ≤ ENNReal.ofReal (21/20 * surfaceArea M))
    (ha : ∀ a : S.Side, τ (S.attach a '' Disc) ≤
      ENNReal.ofReal (21/20 * (S.circ a.val.1 ^ 2 / d))) :
    τ univ ≤ ENNReal.ofReal (21/20 * (surfaceArea M + S.circSum / d)) := by
  let V := fun a : S.Side ↦ S.attach a '' Disc
  have hs : univ ⊆ S.fromSurface.target ∪ ⋃ a, V a := by
    intro y _
    cases y with
    | base x =>
      left
      rw [S.from_surface_target]
      exact mem_range_self _
    | disk a p =>
      exact Or.inr (mem_iUnion.mpr ⟨a,p.val,p.property,S.attach_disk a p.val p.property⟩)
  have hp := surfaceArea_pos (M := M)
  apply (measure_mono hs).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add hb ((measure_iUnion_fintype_le τ V).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun a _ ↦ ha a)))).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), ← Finset.mul_sum,
    ← Finset.sum_div, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  exact le_rfl

omit [CompactSpace M] [Nonempty M] in
theorem poleWeight_nonneg (S : System A) (x : S.Capped) : 0 ≤ S.poleWeight x := by
  by_cases hx : x ∈ S.poles
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    rw [S.poleWeight_pole]
  exact zero_le_one.trans (S.poleWeight_ge_one hx)

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)

theorem open_total :
    letI := G.metric h
    μHE[2] S.fromSurface.target ≤ ENNReal.ofReal (21/20 * surfaceArea M) := by
  let _ := G.metric h
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := finite_surface (M := M)
  rw [← total_area M, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21/20),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact G.body_total h

theorem capped_area :
    letI := G.metric h
    surfaceArea S.Capped ≤ 21/20 * (surfaceArea M + S.circSum / (2 * π)) := by
  let _ := G.metric h
  have hb := mass_bound (μHE[2] : Measure S.Capped) (by positivity : 0 < 2 * π)
    (G.open_total h) (G.cap_area h)
  have hp := surfaceArea_pos (M := M)
  rw [← total_area S.Capped]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by unfold circSum; positivity))

theorem mass :
    letI := G.metric h
    (∫⁻ y, ENNReal.ofReal (S.poleWeight y) ∂areaMeasure S.Capped) ≤
      ENNReal.ofReal (21/20 * (surfaceArea M + S.circSum / 4)) := by
  let _ := G.metric h
  let w := fun y ↦ ENNReal.ofReal (S.poleWeight y)
  let τ := (μHE[2] : Measure S.Capped).withDensity w
  have he : τ univ = ∫⁻ y, w y ∂areaMeasure S.Capped := by
    unfold τ areaMeasure
    rw [area_measure,withDensity_apply w MeasurableSet.univ,setLIntegral_univ]
  rw [← he]
  apply mass_bound τ (by norm_num : (0:ℝ) < 4)
  · apply le_trans _ (G.open_total h)
    unfold τ
    rw [withDensity_apply w S.fromSurface.open_target.measurableSet]
    have hw : EqOn w (fun _ ↦ 1) S.fromSurface.target := by
      rw [S.from_surface_target]
      rintro _ ⟨x,rfl⟩
      exact ENNReal.ofReal_one
    rw [setLIntegral_congr_fun S.fromSurface.open_target.measurableSet hw,setLIntegral_const,one_mul]
  intro a
  have hc : IsCompact Disc := Polar.compact_disk 1
  have hm := hc.image_of_continuousOn ((S.attach_cont a).mono (fun _ hp ↦ S.patch_mem a hp))
  unfold τ
  rw [withDensity_apply w hm.measurableSet]
  exact G.weighted_cap_area h a

theorem integrable :
    letI := G.metric h
    Integrable S.poleWeight (areaMeasure S.Capped) := by
  let _ := G.metric h
  refine ⟨S.poleWeight_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall S.poleWeight_nonneg)]
  exact (G.mass h).trans_lt ENNReal.ofReal_lt_top

theorem weighted_total :
    letI := G.metric h
    (∫ y, S.poleWeight y ∂areaMeasure S.Capped) ≤ 21/20 * (surfaceArea M + S.circSum / 4) := by
  let _ := G.metric h
  have hp := surfaceArea_pos (M := M)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall S.poleWeight_nonneg)
    (G.integrable h).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (G.mass h)).trans_eq
    (ENNReal.toReal_ofReal (by unfold circSum; positivity))

end Comparison
end BKP.Tube.System
