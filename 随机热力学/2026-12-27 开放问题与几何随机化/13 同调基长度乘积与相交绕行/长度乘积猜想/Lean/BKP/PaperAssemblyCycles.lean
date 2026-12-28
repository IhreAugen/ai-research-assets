module

public import BKP.PaperAssemblyCircuit
public import BKP.PaperAssemblyBlocks

/-!
# 非定向的图圈、任意方向和正长度选项

从连通二正则子图开始，给定其中一条边所要求的方向。
这把无方向的图圈量词接到实际穿越定理。另核对每个标记清单的正长度项。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle BKP.Singular BKP.Graph
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Intersection
open scoped ENNReal Topology ContDiff Bundle Classical

namespace BKP.Graph.Multi

variable {U E : Type*} [DecidableEq U] [DecidableEq E] [Fintype U] [Fintype E]
  {G : Multi U E} {s : Finset E} {x : Vec E}

omit [Fintype U] in
theorem circuit_of_simple (hx : x ∈ G.space) (hs : G.SimpleCycle (edges x))
    (hsg : Signed x) : Circuit G.space x := by
  refine ⟨hx,?_,hsg,?_⟩
  · obtain ⟨e,he⟩ := hs.1
    exact fun h ↦ mem_edges.mp he (congrFun h e)
  intro y hy he
  by_contra h
  exact he.2 (G.simple_support hs hy he.1 (edges_nonempty h)).symm.subset

/-- 可在指定边上取正向或反向，得到整个单圈的单位环流。 -/
theorem orient_simple (hs : G.SimpleCycle s) {e : E} (he : e ∈ s)
    {a : ℚ} (ha : a = 1 ∨ a = -1) :
    ∃ x : Vec E, Circuit G.space x ∧ edges x = s ∧ x e = a := by
  have hn := G.rank_bound s (G.vertices s) ⟨_, G.src_mem he⟩
    (fun _ h ↦ ⟨G.src_mem h,G.dst_mem h⟩)
  have hc := G.handshaking s
  rw [Finset.sum_congr rfl hs.2.2,Finset.sum_const,smul_eq_mul] at hc
  have ht : G.onEdges s ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hn
    omega
  obtain ⟨u,hu,hne⟩ := (Submodule.ne_bot_iff _).mp ht
  have heq := G.simple_support hs hu.1 (kept_edges.mp hu.2) (edges_nonempty hne)
  obtain ⟨v,hv,h₁,hsub⟩ := G.refineFlow u e hu.1 (mem_edges.mp (heq.symm ▸ he))
  have hvs := G.simple_support hs hv.mem (hsub.trans_eq heq) (edges_nonempty hv.ne)
  rcases ha with rfl|rfl
  · exact ⟨v,hv,hvs,h₁⟩
  have hv' : edges (-v) = s := by
    rw [← hvs]
    ext j
    simp [mem_edges]
  refine ⟨-v,circuit_of_simple (G.space.neg_mem hv.mem) (hv'.symm ▸ hs) ?_,hv',by simp [h₁]⟩
  intro j
  rcases hv.signs j with hh|hh|hh <;> simp [hh]

end BKP.Graph.Multi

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
theorem paper_simple {ε : ℝ} (he : 0 < ε) :
    letI := G.metric h
    ∀ {Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles}
      (D : Projected Z firstSide secondSide L.rimImages L.singlePole (.id M))
      (s : Finset (Edge Z.a T.J k)),
      (graph Z.a T.J firstSide secondSide).SimpleCycle s →
      ∃ q : RingLoop M, q.2.length ≤ ENNReal.ofReal ((∑ e ∈ s, edgeLen Z (toll L) e) + ε) ∧
        ∀ e, surfaceForm M (cls q) (D.whole e) = if e ∈ s then 1 else 0 := by
  let _ := G.metric h
  intro Z D s hx
  obtain ⟨e,hmem⟩ := hx.1
  obtain ⟨x,hc,hx,_⟩ := Multi.orient_simple hx hmem (a := 1) (Or.inl rfl)
  obtain ⟨q,hlen,hread⟩ := G.paper_circuit h hs L ht he D x hc
  rw [← hx]
  exact ⟨q,hlen,fun i ↦ by by_cases h : x i = 0 <;> simp [hread,mem_edges,h]⟩

end BKP.Tube.System.Comparison

namespace BKP.Tree.Paired.Boundary

variable {k l q b : ℕ} {S : Type*} [MetricSpace S]

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {T : Terminals X (2 * k)} {ν : Measure X} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {projectionMap : C(Y, S)}
  {L : Fin k → ℝ} {form : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}
  (A : Projected Z p n D w projectionMap) (P : Output Z p n L)
  (Γ : Fin k → RingLoop S)
  (hinc : ∀ i e, form (cls (Γ i)) (A.whole e) = if P.cycle i e = 0 then 0 else 1)

include hinc in
theorem Projected.positive_component {r : ℝ} (hr : 0 < r)
    (hshort : Geodesic.ShortTrivial 𝔽 S r) (i : Fin k) :
    ∃ j : Fin (A.number (P.mark i)), cls (A.component (P.mark i) j) ≠ 0 ∧
      0 < (A.component (P.mark i) j).2.length := by
  have hn : A.whole (P.mark i) ≠ 0 := by
    intro h
    have he := hinc i (P.mark i)
    rw [h,map_zero,P.diag,ite_eq_right one_ne_zero] at he
    exact zero_ne_one he
  obtain ⟨j,hj⟩ : ∃ j, cls (A.component (P.mark i) j) ≠ 0 := by
    by_contra! h
    exact hn ((A.sum_components _).symm.trans (Finset.sum_eq_zero (fun j _ ↦ h j)))
  exact ⟨j,hj,(ENNReal.ofReal_pos.mpr hr).trans_le (hshort.lower hj)⟩

end BKP.Tree.Paired.Boundary
