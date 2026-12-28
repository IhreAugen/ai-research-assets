module

public import BKP.CoareaPolarEmpty

/-!
# 无双侧缝的实际封帽面

给定原文的共同内点比较与提升性质时，双侧缝数为零的分支只需
厚核和单侧缝。该分支既不要求正数个树终端也不要求配对数据。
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

open BKP.Singular BKP.Intersection

variable [CompactSpace M] [Nonempty M]

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)

theorem no_pairs (hA : Seam.MaxSystem A) (hb : 0 < modTwoRank M)
    (ha : surfaceArea M = modTwoRank M) (hk : (evens A).card = 0) :
    letI := G.metric h
    ∀ {D : Seam.Form S.Capped}, Seam.Common A S.put (surfaceForm M) D →
      Seam.Lifts S.put F₂ → HasShortBasis F₂ M (modTwoRank M) (64 * BKP.L (modTwoRank M)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ : Nonempty S.Capped := h.nonempty
  intro D H hl
  have t := hA.1.tested
  have he := H.rank (hl.onto riemannian_intrinsic) hA.1 t
  obtain ⟨C⟩ := H.lifted hA t hl hb
  have hf := C.facts H t
  have hr : 2 * (evens A).card + (odds A).card ≤ modTwoRank M := by
    change modTwoRank S.Capped + (odds A).card + 2 * (evens A).card = modTwoRank M at he
    omega
  apply hf.no_pairs hk riemannian_intrinsic (local_null_length F₂)
    hb he rfl ha (G.area_core h ha hA.1 hr)
  · exact fun i ↦ C.rect i
  · exact C.budget
  · exact (hA.1.sub (Finset.filter_subset _ A)).length

end Comparison
end BKP.Tube.System
