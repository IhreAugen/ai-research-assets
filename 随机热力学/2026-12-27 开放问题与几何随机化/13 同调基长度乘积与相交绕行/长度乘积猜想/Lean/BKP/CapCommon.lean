module

public import BKP.ActualSeam
public import BKP.IntersectionHomeomorph

/-!
# 在共同开集上计算交数

只要在补集上的映射是开嵌入，交数相容就由曲面自身推出。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Function unitInterval Singular Module Manifold Bundle Tree.Paired Intersection
open scoped Topology ContDiff Bundle Classical ENNReal
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {A : Finset (Loop M)}

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [Nonempty M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

variable {Y : Type*} [MetricSpace Y] [ChartedSpace Plane Y] [CompactSpace Y]
  [Nonempty Y] [IsManifold J ∞ Y]
  [RiemannianBundle (fun x : Y => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : Y => TangentSpace J x)]
  [IsRiemannianManifold J Y]

theorem common_of_open (j : C(↥(space A),Y)) (hj : Topology.IsOpenEmbedding j) :
    Common A j (surfaceForm M) (surfaceForm Y) :=
  ⟨surfaceForm_nondegenerate,surfaceForm_open (space_open A) j hj,avoids_surface A⟩

end BKP.Seam
