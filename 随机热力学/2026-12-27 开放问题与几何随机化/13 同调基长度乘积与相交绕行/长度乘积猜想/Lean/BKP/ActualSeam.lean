module

public import BKP.SeamBlocks
public import BKP.IntersectionSeam
public import BKP.TubeSides

/-!
# 真实曲面上的切开定理

取任意允许的短缝组，在原曲面上使用光滑闭路的模二交数。
证明开补集道路连通，识别其同调像，用管带的返回符号数出边界分支。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Function unitInterval Singular Module Manifold Bundle Tree.Paired Intersection
open scoped Topology ContDiff Bundle Classical ENNReal
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {A : Finset (Loop M)}

theorem parity_away {c : Loop M} {ι : Type*} (S : Sides (carrier c) ι)
    {U : Set M} (hu : U ⊆ (carrier c)ᶜ) (z : H1 F₂ ↥U) :
    S.parity (induced F₂ (into U) z) = 0 := by
  change S.potential.onChains (pushChains F₂ (into U) z.val) = 0
  obtain ⟨e,he⟩ := (boundaries F₂ ↥U).mkQ_surjective z.val
  rw [← he,push_mk]
  change Finsupp.linearCombination F₂ S.potential.integral (pushEdges F₂ (into U) e) = 0
  clear he
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single p a =>
    have h := S.integral_off ((into U).comp p) (fun t => hu (p t).property)
    simp [pushEdges,h]

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [Nonempty M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

omit [CompactSpace M] [Nonempty M] in
def markers (c : Loop M) : Sides (carrier c) (Option ↥(carrier c)) :=
  (flat c).sides (isCompact_range c.path.continuous).isClosed

theorem avoids_surface (A : Finset (Loop M)) : Avoids A (surfaceForm M) := by
  intro c hc u
  rw [surfaceForm_seam c (markers c)]
  exact parity_away (U := space A) (markers c) (fun _ hx hy => hx (mem_iUnion₂.mpr ⟨c,hc,hy⟩)) u

theorem Admissible.tested (h : Admissible A) : Tested A (surfaceForm M) := by
  refine ⟨surfaceForm_nondegenerate,⟨surfaceForm_symmetric⟩,?_⟩
  intro c hc d hd he
  rw [surfaceForm_seam c (markers c)]
  apply (markers c).disjoint_zero d.path
  intro t ht
  exact disjoint_left.mp (h.apart hc hd he) ht (mem_range_self t)

theorem self_intersection (c : Loop M) (B : Tube.Band c) :
    surfaceForm M (cls c) (cls c) = if B.sign = 1 then 0 else 1 := by
  rw [surfaceForm_seam c (markers c)]
  exact B.parity _

theorem Admissible.orthogonal_surface (h : Admissible A) :
    interiorImage A = (surfaceForm M).orthogonal (span A) :=
  h.orthogonal h.tested.nd (avoids_surface A)

theorem Admissible.codim_exact (h : Admissible A) :
    finrank F₂ (interiorImage A) + A.card = modTwoRank M :=
  h.full h.tested.nd (avoids_surface A)

omit [Nonempty M] in
theorem Admissible.complement [ConnectedSpace M] (h : Admissible A) :
    IsPathConnected (space A) :=
  h.connected h.tested.nd (avoids_surface A)

variable (S : Tube.System A)

theorem even_iff (i : ↥A) :
    i.val ∈ even A (surfaceForm M) ↔ (S.band i).sign = 1 := by
  simp [even,i.property,self_intersection i.val (S.band i)]

theorem odd_iff (i : ↥A) :
    i.val ∈ odd A (surfaceForm M) ↔ (S.band i).sign = -1 := by
  rw [odd,Finset.mem_filter,self_intersection i.val (S.band i)]
  rcases (S.band i).signs with h|h <;> simp [i.property,h] <;> norm_num

theorem oriented_count (A : Finset (Loop M)) (ho : SurfaceOrientable M) :
    odd A (surfaceForm M) = ∅ := by
  ext c
  simp [odd,surfaceForm_alternating ho]

end BKP.Seam
