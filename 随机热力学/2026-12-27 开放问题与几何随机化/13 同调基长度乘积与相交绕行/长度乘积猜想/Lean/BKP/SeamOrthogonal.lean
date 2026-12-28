module

public import BKP.SeamConnected
public import BKP.CappedCore

/-!
# 缝的正交补就是开补集的同调像

只在原曲面上使用交数的非退化性与「不相交则配对为零」。
从这些事实得出切开后的连通性，此处不涉及封帽面或其同调。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Function unitInterval Singular Intersection Module Rounding Manifold Bundle
open scoped Topology ContDiff Bundle Classical
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Loop M)} {B : Form M}

def Avoids (A : Finset (Loop M)) (B : Form M) :=
  ∀ c ∈ A, ∀ u, B (cls c) (induced F₂ (into (space A)) u) = 0

theorem Avoids.le (h : Avoids A B) : interiorImage A ≤ B.orthogonal (span A) := by
  rintro _ ⟨w,rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  have hh : span A ≤ LinearMap.ker (B.flip (induced F₂ (into (space A)) w)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    exact LinearMap.mem_ker.mpr (h c hc w)
  exact fun _ hy => LinearMap.mem_ker.mp (hh hy)

theorem Admissible.dim (h : Admissible A) : finrank F₂ (span A) = A.card := by
  have hi : LinearIndependent F₂ (fun c : ↥A => cls c.val) := h.independent
  unfold span
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card hi).trans (Fintype.card_coe A)

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem Admissible.orthogonal [Nonempty M] (h : Admissible A)
    (hn : B.Nondegenerate) (ha : Avoids A B) :
    interiorImage A = B.orthogonal (span A) := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  refine Submodule.eq_of_le_of_finrank_le ha.le ?_
  rw [LinearMap.BilinForm.finrank_orthogonal hn,h.dim]
  exact Nat.sub_le_iff_le_add.mpr h.codim

theorem Admissible.full [Nonempty M] (h : Admissible A)
    (hn : B.Nondegenerate) (ha : Avoids A B) :
    finrank F₂ (interiorImage A) + A.card = modTwoRank M := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  rw [h.orthogonal hn ha,LinearMap.BilinForm.finrank_orthogonal hn,h.dim]
  exact Nat.sub_add_cancel h.bound

theorem Admissible.connected [ConnectedSpace M] (h : Admissible A)
    (hn : B.Nondegenerate) (ha : Avoids A B) : IsPathConnected (space A) := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  have hc : IsClosed (removed A) := isOpen_compl_iff.mp (space_open A)
  let D := fun i : ↥A => carrier i.val
  have hd (i : ↥A) : IsConnected (D i) := isConnected_range i.val.path.continuous
  have hu : removed A = ⋃ i, D i := by simp [removed,D,iUnion_subtype]
  apply Germ.connected_of_full hc (h.flat_union.sides hc) D hd hu
  rw [Fintype.card_coe]
  exact h.full hn ha

end BKP.Seam
