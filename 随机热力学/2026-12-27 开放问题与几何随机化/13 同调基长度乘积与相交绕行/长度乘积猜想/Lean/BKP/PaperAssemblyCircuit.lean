module

public import BKP.SignedCorridor

/-!
# 文稿第 5 节引理 18，任意单圈的实现

这里先指定一个有方向的图圈和任意正容差。圈不必出自消元证书。
在可定向情形，同一条实现路径同时给出整数读数和所有边的模二配对。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle BKP.Singular BKP.Graph
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Intersection
open scoped ENNReal Topology ContDiff Bundle Classical

namespace BKP.Tree.Paired

variable {X M : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace M]
  {m k : ℕ} {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin m} {l : Fin k → ℝ}
  {x : Vec (Edge Z.a T.J k)} {ε : ℝ}

theorem Reads.circuit {R : Type} [CommRing R] {fct : H1 R M →ₗ[R] (Fin k → R)}
    {sgn : Fin k → R} (h : Reads T p n l fct sgn)
    (hx : Circuit (graph Z.a T.J p n).space x) (he : 0 < ε) :
    ∃ q : RingLoop M, q.2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z l) x + ε) ∧
      ∀ j, fct (loopClass R q.2) j = coefficient R x j * sgn j := by
  let δ := ε / (2 * (k:ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : 2 * (k:ℝ) * δ ≤ ε := by
    have he' : (2 * (k:ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨A,hzero,hone⟩ := h δ hd
  obtain ⟨Q⟩ := realize_circuit Z A x hx
  exact ⟨⟨Q.start,Q.path⟩,Q.length.trans (ENNReal.ofReal_le_ofReal (add_le_add_right hδ _)),
    Q.read R fct sgn (vanishing A.safe R fct hzero) hone⟩

namespace Boundary
variable {Y : Type*} [TopologicalSpace Y]
  {r : ℕ} {α : Fin k → RingLoop M} {ζ : Fin r → RingLoop M}
  {D : PoleImages α ζ} {w : Fin r → X} {proj : C(Y, M)} (A : Projected Z p n D w proj)

theorem Projected.circuit_values (fct : H1 F₂ M →ₗ[F₂] H1 F₂ M →ₗ[F₂] F₂)
    (hx : Circuit (graph Z.a T.J p n).space x) (q : RingLoop M)
    (h : ∀ j, fct (cls q) (cls (α j)) = coefficient F₂ x j)
    (e : Edge Z.a T.J k) : fct (cls q) (A.whole e) = if x e = 0 then 0 else 1 := by
  rw [A.eq_row,map_sum,← edge_incidence hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_eq_mul,mul_comm,h]

theorem Projected.circuit_modTwo (fct : H1 F₂ M →ₗ[F₂] H1 F₂ M →ₗ[F₂] F₂)
    (h : Reads T p n l (readSeams fct (cls ∘ α)) (fun _ ↦ 1))
    (hx : Circuit (graph Z.a T.J p n).space x) (he : 0 < ε) :
    ∃ q : RingLoop M, q.2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z l) x + ε) ∧
      ∀ e, fct (cls q) (A.whole e) = if x e = 0 then 0 else 1 := by
  obtain ⟨q,hl,hr⟩ := h.circuit hx he
  exact ⟨q,hl,A.circuit_values fct hx q (fun j ↦ (hr j).trans (mul_one _))⟩

end Boundary
end BKP.Tree.Paired

namespace BKP.Tube.System.Comparison

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]
  [MeasurableSpace S.Capped] [BorelSpace S.Capped]
  {k l : ℕ} (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  (hs : S.Framed) (L : Labelling S k l)
  {T : letI := G.metric h
       Terminals S.Capped (2*k)}
  (ht : letI := G.metric h
       T.p = S.pole ∘ L.code)

include hs ht in
theorem paper_circuit {ε : ℝ} (he : 0 < ε) :
    letI := G.metric h
    ∀ {Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles}
      (D : Projected Z firstSide secondSide L.rimImages L.singlePole (.id M))
      (x : Vec (Edge Z.a T.J k)),
      Circuit (graph Z.a T.J firstSide secondSide).space x →
      ∃ q : RingLoop M, q.2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z (toll L)) x + ε) ∧
        ∀ e, surfaceForm M (cls q) (D.whole e) = if x e = 0 then 0 else 1 := by
  let _ := G.metric h
  intro Z D x hx
  exact D.circuit_modTwo _ (G.reads_modTwo h hs L ht) hx he

include hs ht in
theorem paper_signed_circuit (V : SignedVolume M) {ε : ℝ} (he : 0 < ε) :
    letI := G.metric h
    ∀ {Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles}
      (D : Projected Z firstSide secondSide L.rimImages L.singlePole (.id M))
      (x : Vec (Edge Z.a T.J k)),
      Circuit (graph Z.a T.J firstSide secondSide).space x →
      ∃ q : RingLoop M, q.2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z (toll L)) x + ε) ∧
        (∀ j, V.form (loopClass ℤ q.2) (L.alphaZ j) = coefficient ℤ x j * L.direction V j) ∧
        ∀ e, surfaceForm M (cls q) (D.whole e) = if x e = 0 then 0 else 1 := by
  let _ := G.metric h
  intro Z D x hx
  obtain ⟨q,hl,hr⟩ := (G.reads_integer h hs L ht V).circuit hx he
  refine ⟨q,hl,hr,D.circuit_values _ hx q ?_⟩
  intro j
  have hread : V.form (loopClass ℤ q.2) (loopClass ℤ (L.alpha j).2) =
      coefficient ℤ x j * L.direction V j := hr j
  change surfaceForm M (loopClass F₂ q.2) (loopClass F₂ (L.alpha j).2) = _
  rw [← fromInt_loop F₂,← fromInt_loop F₂,← V.form_reduce,hread,Int.cast_mul]
  have hsg : (L.direction V j : F₂) = 1 := by
    rcases L.direction_unit V j with h|h <;> simp [h,CharTwo.neg_eq]
  rw [hsg,mul_one]
  simp [coefficient,Int.cast_ite]

end BKP.Tube.System.Comparison
