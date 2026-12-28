module

public import BKP.PaperAssemblyCandidates

/-!
# 从极点附近选择共同基点和不层状的例子

同一个小邻域内的点对全部源圈给出相同的内侧，故基点可以避开全部极点。
对六点反例，不能同时实现的结论适用于任意连通、局部连通空间上的相应闭连通集。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory BKP.Lattice BKP.Tree BKP.Tree.Paired
open scoped Classical Topology

namespace BKP.Coarea.Motion.Geometry

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] {ν : Measure X} {F : Finset X} {W : ℝ}
  {T : Terminals X m} {Z : Construction T ν W F} (G : Geometry Z)

theorem regular_basepoint {o : X} (ho : o ∈ F) :
    ∃ y ∉ F, (∀ i, y ∉ G.traceOf i) ∧ G.inside y = G.inside o := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  let U := {y | ∀ i : G.CircleIndex, y ∈ connectedComponentIn (G.traceOf i)ᶜ o}
  have hu : U ∈ 𝓝 o := by
    apply eventually_all.mpr
    intro i
    exact connectedComponentIn_mem_nhds ((G.traceOf_closed i).isOpen_compl.mem_nhds
      (fun hi ↦ G.avoids i.1 i.2 hi ho))
  have hi : U.Infinite := by
    let e := chartAt Plane o
    have hev : e '' U ∈ 𝓝 (e o) := e.image_mem_nhds (mem_chart_source Plane o) hu
    exact fun hf ↦ infinite_of_mem_nhds _ hev (hf.image e)
  obtain ⟨y,hy,hf⟩ : ∃ y ∈ U, y ∉ F := by
    by_contra! hn
    exact hi (F.finite_toSet.subset hn)
  refine ⟨y,hf,fun i ↦ connectedComponentIn_subset _ _ (hy i),?_⟩
  funext i
  unfold inside Nest.inside
  rw [connectedComponentIn_eq (hy i)]

end BKP.Coarea.Motion.Geometry

namespace BKP.Coarea.Nest

/-- 六点的三行不能同时由互不相交的闭连通围线读出。 -/
theorem crossing_disjoint_impossible {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X]
    (K : Fin 3 → Set X) (hc : ∀ i, IsClosed (K i)) (hK : ∀ i, IsConnected (K i))
    {o : X} (ho : ∀ i, o ∉ K i) (p : Fin 3 × Bool → X)
    (he : ∀ i, p ⁻¹' inside (K i) o = crossingSets i) :
    ¬ Pairwise fun i j ↦ Disjoint (K i) (K j) := by
  intro hd
  have h := laminar K hc hK hd ho
  apply not_laminar_crossingSets
  intro i j x
  rw [← he i,← he j]
  intro hi hj
  exact (h i j (p x) hi hj).imp (preimage_mono) (preimage_mono)

end BKP.Coarea.Nest
