module
public import BKP.EdgeLift
public import BKP.CoareaPolarCombined
public import BKP.SurfacePair

/-!
# 从光滑零圆回到面积任意的原曲面

取光滑封帽上的整数厚核，沿同一个开集提升，再接到层状选择和带符号的穿缝预算。
归一化只改变度量，不改变定向。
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
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : Tube.System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]

theorem Tube.System.Comparison.integral_given_components
    (G : S.Comparison) (h : PathConnectedSpace S.Capped) (V : SignedVolume M)
    (hs : S.Framed) (ha : Seam.MaxSystem A)
    (hb : 0 < modTwoRank M) (harea : surfaceArea M = (modTwoRank M : ℝ))
    (hc : letI := G.metric h
          Components S.Capped) :
    HasShortBasis ℤ M (modTwoRank M) (64 * L (modTwoRank M)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  obtain ⟨C,hC⟩ := on_caps G h hs V ha hb hc
  exact G.normalized_given_lift h V hs ha hb harea C hC

theorem restore_integral (hn : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace Plane X] [IsManifold J ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X => TangentSpace J x)]
    [IsRiemannianManifold J X],
    0 < modTwoRank X → surfaceArea X = (modTwoRank X : ℝ) → SurfaceOrientable X →
      HasShortBasis ℤ X (modTwoRank X) (64 * L (modTwoRank X))) : IntegralSurfaceClaim := by
  intro X _ _ _ _ _ _ _ _ hb ho
  have ha : 0 < surfaceArea X := surfaceArea_pos
  apply (MetricScale.short_basis_iff (X := X) (normalization_pos ha hb) ℤ hb _).mp
  exact hn (Normalized X ha hb) hb (normalized_area ha hb) ho

end BKP
