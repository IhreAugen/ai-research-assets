module
public import BKP.IntegralScale
public import BKP.IntersectionSmoothContours

/-!
# 可定向闭曲面上的整数短基及完整定理

引理 20 所需的单交对偶由实际光滑零圆给出。定理 1 的两个系数版本
由此都不再需要额外的图、割、局部势或正则性假设。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Singular BKP.Intersection BKP.CoreIntegral BKP.Segments BKP.Graph
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000

open BKP.EdgeDual

theorem EdgeDual.components (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] :
    Components M :=
  fun _ _ h _ hx => Intersection.Potential.Signed.smooth_loop_at h hx

theorem normalized_integer (M : Type*) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] (hb : 0 < modTwoRank M)
    (ha : surfaceArea M = (modTwoRank M : ℝ)) (ho : SurfaceOrientable M) :
    HasShortBasis ℤ M (modTwoRank M) (64 * L (modTwoRank M)) := by
  obtain ⟨A,hA⟩ := Seam.surface_largest (M := M)
  obtain ⟨S,hS⟩ := Tube.system_exists hA.1
  let h := S.capped_path hA.1.complement
  let G := S.metricData hS
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  exact G.integral_given_components h (SignedVolume.choose ho) hS hA hb ha (components S.Capped)

/-- 定理 1 的整数部分，常数和模二部分相同。 -/
theorem surface_integer : IntegralSurfaceClaim := restore_integral normalized_integer

/-- 定理 1。对可定向曲面，同一族满足长度界的闭测地线同时代表两种系数的基。 -/
theorem surface_full : FullSurfaceClaim :=
  full_iff_two_claims.mpr ⟨surface_mod_two,surface_integer⟩

end BKP
