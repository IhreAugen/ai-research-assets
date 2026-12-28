module
public import BKP.TubeCaps
public import BKP.CapSelect

/-!
# 闭路提升定理在实际封帽面上的实现
-/

@[expose] public noncomputable section
open BKP.Singular Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Intersection
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]

namespace Comparison
variable {k l : ℕ} (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  (hs : S.Framed) (L : Labelling S k l)
  {T : letI := G.metric h
       Terminals S.Capped (2*k)}
  (ht : letI := G.metric h
       T.p = S.pole ∘ L.code)

theorem inset_eventually (R : Type) [CommRing R] {r : ℝ} (hr : 1 < r) :
    letI := G.metric h
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ hu : u ∈ Ioo 0 (S.width/2),
      (G.caps h hs L ht).Inset R S.put (S.inward hu) r := by
  let _ := G.metric h
  filter_upwards [S.inward_bound hr] with u hu
  obtain ⟨h₁,h₂⟩ := hu
  refine ⟨h₁,S.inward_same R h₁,?_⟩
  intro a b q
  exact h₂ q

theorem caps_pushes (R : Type) [CommRing R] :
    letI := G.metric h
    (G.caps h hs L ht).Pushes R S.put := by
  intro r hr
  obtain ⟨_,hu,hi⟩ := (G.inset_eventually h hs L ht R hr).exists
  exact ⟨S.inward hu,hi⟩

include hs in
theorem lift_all (R : Type) [CommRing R] :
    letI := G.metric h
    Seam.Lifts S.put R := by
  let _ := G.metric h
  obtain ⟨T₀,h₀⟩ := G.caps_terminals h S.labelling
  intro x p
  exact (G.caps_rims h hs S.labelling h₀).lifts R (G.caps_approximates h hs S.labelling h₀ R)
    (G.caps_pushes h hs S.labelling h₀ R) p

include G h hs in
theorem reduced_rank (ha : Seam.Admissible A) :
    letI := G.metric h
    modTwoRank S.Capped + (odds A).card + 2 * (evens A).card = modTwoRank M := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  exact (G.common h).rank (Seam.Lifts.onto (j := S.put) (G.lift_all h hs F₂) riemannian_intrinsic) ha ha.tested

include hs in
theorem lifted_basis (ha : Seam.MaxSystem A) (hb : 0 < modTwoRank M) :
    letI := G.metric h
    Nonempty (Seam.Lifted A S.put F₂ (modTwoRank S.Capped) (Seam.total M S.Capped)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  exact (G.common h).lifted ha ha.1.tested (G.lift_all h hs F₂) hb

end Comparison
end BKP.Tube.System
