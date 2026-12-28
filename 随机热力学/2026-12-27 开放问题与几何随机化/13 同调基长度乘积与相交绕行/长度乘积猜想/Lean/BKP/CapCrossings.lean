module
public import BKP.CapApplied
public import BKP.IntersectionCrossingRead
public import BKP.CapSelect

/-!
# 同一次推移给出的窄横弧与所有弦的交数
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

theorem physical_links {δ : ℝ} (hd : 0 < δ) :
    letI := G.metric h
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ hu : u ∈ Ioo 0 (S.width/2),
      (G.caps h hs L ht).Links (S.inward hu) δ := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  obtain ⟨r,hr,ha⟩ := (G.caps_rims h hs L ht).connections F₂
    (G.caps_approximates h hs L ht F₂) riemannian_intrinsic hd S.put
  filter_upwards [G.inset_eventually h hs L ht F₂ hr] with u hu
  obtain ⟨hu,hf⟩ := hu
  exact ⟨hu,ha _ hf⟩

def toll (L : Labelling S k l) (i : Fin k) : ℝ := (L.alpha i).2.length.toReal

include hs ht in
theorem crossing_data {R : Type} [CommRing R]
    (w : H1 R M →ₗ[R] (Fin k → R)) (sgn : Fin k → R)
    (hzero : ∀ x : M, ∀ q : Path x x, range q ⊆ Seam.space A → w (loopClass R q) = 0)
    (hone : ∀ {u : ℝ} (hu : u ∈ Ioo 0 S.width) (i : Fin k),
      ∀ r : Path (S.rim (L.minus i) (0,u)) (S.rim (L.plus i) (0,u)),
      range r ⊆ Seam.space A → ∀ j,
       w (loopClass R ((S.normalArc (L.dbl i) (L.two i) hu).trans r)) j =
         if i = j then sgn j else 0) :
    letI := G.metric h
    Reads T firstSide secondSide (toll L) w sgn := by
  let _ := G.metric h
  intro δ hd
  obtain ⟨u,⟨hu,links⟩,hu',hcross⟩ :=
    ((G.physical_links h hs L ht hd).and (S.normalArc_small hd)).exists
  let seg := fun i => (S.normalArc (L.dbl i) (L.two i) hu').cast
    (G.caps_inward_first h hs L ht hu i) (G.caps_inward_second h hs L ht hu i)
  let D := links.corridors hd (G.caps_circ_first h hs L ht) (G.caps_circ_second h hs L ht)
    seg (fun i => hcross (L.dbl i) (L.two i))
  refine ⟨D,hzero,?_⟩
  intro i j
  let r := Classical.choose (D.connector (secondSide i) (firstSide i))
  have hr : range r ⊆ Seam.space A :=
    (Classical.choose_spec (D.connector (secondSide i) (firstSide i))).1
  let q := r.cast (G.caps_inward_second h hs L ht hu i).symm
    (G.caps_inward_first h hs L ht hu i).symm
  exact hone hu' i q hr j

include hs ht in
theorem reads_modTwo :
    letI := G.metric h
    Reads T firstSide secondSide (toll L)
      (readSeams (surfaceForm M) (cls ∘ L.alpha)) (fun _ => 1) := by
  let _ := G.metric h
  apply G.crossing_data h hs L ht
  · intro x q hq
    exact funext fun i => safe_read q hq (L.dbl i)
  intro u hu i q hq j
  have he := S.normalArc_read (L.dbl i) (L.two i) hu q hq (L.dbl j)
  simp only [L.dbl_inj.eq_iff] at he
  exact he

end Comparison
end BKP.Tube.System
