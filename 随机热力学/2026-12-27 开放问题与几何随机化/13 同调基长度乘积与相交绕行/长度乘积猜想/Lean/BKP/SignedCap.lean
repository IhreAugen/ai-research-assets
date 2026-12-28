module
public import BKP.SignedNatural
public import BKP.TubeOrientation
public import BKP.TubeCaps

/-!
# 封帽后公共开集上的有向交形式相同

体积形式来自 TubeOrientation 的显式拼接。这里将坐标雅可比的一致性
转成对任意整数同调类的双线性恒等式。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
open BKP.Intersection
namespace BKP.Tube.System.Comparison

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
  [CompactSpace M] [Nonempty M]

variable {A : Finset (Seam.Loop M)} {S : Tube.System A}
  (G : S.Comparison) (h : PathConnectedSpace S.Capped) (V : SignedVolume M)

/-- 选用原面体积形式来规定帽面的方向。 -/
def signedVolume :
    letI := G.metric h
    SignedVolume S.Capped := by
  let _ := G.metric h
  exact ⟨S.cappedVol V.vol,S.cappedVol_ne V.ne V.cont,S.cappedVol_continuous V.ne V.cont⟩

/-- 原面去缝后嵌入帽面，开集上的体积形式严格相同。 -/
def signedChart :
    letI := G.metric h
    SignedChart V (G.signedVolume h V) (Seam.space A) S.put := by
  let _ := G.metric h
  refine ⟨S.fromSurface,?_,?_,S.surface_smooth,S.surface_smooth_symm,?_⟩
  · rw [S.from_surface_source]
  · exact fun x => S.from_surface_apply x
  intro x hx v
  rw [S.from_surface_source] at hx
  exact S.cappedVol_surface V.vol hx v

/-- 任意整同调类，包括同一类的两种自交表示，均可在两侧计算。 -/
theorem signed_common (x y : H1 ℤ ↥(Seam.space A)) :
    letI := G.bundle
    letI := G.smooth
    letI := G.metric h
    letI := G.metric_is h
    letI := h
    V.form (induced ℤ (Seam.into (Seam.space A)) x) (induced ℤ (Seam.into (Seam.space A)) y) =
    (G.signedVolume h V).form (induced ℤ S.put x) (induced ℤ S.put y) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  exact (G.signedChart h V).form_open (Seam.space_open A) x y

end BKP.Tube.System.Comparison
