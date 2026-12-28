module

public import BKP.CoareaBoundaryTree

/-!
# 互不相交的源圈产生层状集

固定一个不在任何源圈上的点。对每个源圈收集补集内所有不含该点的分量。
圆周无需光滑，分离性在此步骤也非必需。如果某个补集连通，相应的集合就是空集。
层状性是在封帽面上证明的，不要求投影以后的闭路仍不相交。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory BKP.Lattice BKP.Tree BKP.Tree.Paired
open scoped Classical Topology

namespace BKP.Coarea.Nest

variable {X ι : Type*} [TopologicalSpace X] {C D : Set X} {o x : X}

/-- 以 o 为外侧基点，闭集 C 所围的开域。 -/
def inside (C : Set X) (o : X) : Set X := Cᶜ \ connectedComponentIn Cᶜ o

theorem component_subset (h : IsPreconnected D) (hd : Disjoint C D)
    (hx : x ∈ D) (hy : x ∈ connectedComponentIn Cᶜ o) : D ⊆ connectedComponentIn Cᶜ o := by
  rw [connectedComponentIn_eq hy]
  exact h.subset_connectedComponentIn hx (fun _ hy hc ↦ disjoint_left.mp hd hc hy)

theorem component_disjoint (hx : x ∈ inside C o) :
    Disjoint (connectedComponentIn Cᶜ o) (connectedComponentIn Cᶜ x) := by
  apply disjoint_left.mpr
  intro y hy hy'
  apply hx.2
  rw [connectedComponentIn_eq hy,← connectedComponentIn_eq hy']
  exact mem_connectedComponentIn hx.1

variable [LocallyConnectedSpace X]

theorem inside_open (hc : IsClosed C) (o : X) : IsOpen (inside C o) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  apply mem_of_superset (connectedComponentIn_mem_nhds (hc.isOpen_compl.mem_nhds hx.1))
  exact fun _ hy ↦ ⟨connectedComponentIn_subset _ _ hy, fun hz ↦
    disjoint_left.mp (component_disjoint hx) hz hy⟩

theorem component_closure (hc : IsClosed C) (x : X) :
    closure (connectedComponentIn Cᶜ x) ⊆ connectedComponentIn Cᶜ x ∪ C := by
  intro y hy
  by_cases he : y ∈ C
  · exact Or.inr he
  by_cases hz : y ∈ connectedComponentIn Cᶜ x
  · exact Or.inl hz
  obtain ⟨z,⟨_,hn⟩,hm⟩ := mem_closure_iff.mp hy _ (inside_open hc x) ⟨he,hz⟩
  exact (hn hm).elim

variable [PreconnectedSpace X]

/-- 每个补集分量的闭包接触被删掉的非空闭集。 -/
theorem touches (hc : IsClosed C) (hne : C.Nonempty) (hx : x ∉ C) :
    (closure (connectedComponentIn Cᶜ x) ∩ C).Nonempty := by
  by_contra h
  have hh : IsClosed (connectedComponentIn Cᶜ x) :=
    isClosed_of_closure_subset fun y hy ↦
      (component_closure hc x hy).elim id (fun hs ↦ (h ⟨y,hy,hs⟩).elim)
  have hw : IsClopen (connectedComponentIn Cᶜ x) := ⟨hh,hc.isOpen_compl.connectedComponentIn⟩
  obtain ⟨y,hy⟩ := hne
  have hU := hw.eq_univ ⟨x,mem_connectedComponentIn hx⟩
  exact connectedComponentIn_subset Cᶜ x (show y ∈ _ by rw [hU]; trivial) hy

theorem adjoining (hc : IsClosed C) (hC : IsConnected C) (hx : x ∉ C) :
    IsPreconnected (connectedComponentIn Cᶜ x ∪ C) := by
  have h := IsPreconnected.union' (touches hc hC.nonempty hx)
    isPreconnected_connectedComponentIn.closure hC.isPreconnected
  have he : closure (connectedComponentIn Cᶜ x) ∪ C = connectedComponentIn Cᶜ x ∪ C :=
    Subset.antisymm (union_subset (component_closure hc x) subset_union_right)
      (union_subset_union_left _ subset_closure)
  rwa [he] at h


/-- 若 D 与基点所在的 C 的外侧不交，则 D 所围区域包含在 C 所围区域内。 -/
theorem nest (hc : IsClosed C) (hC : IsConnected C) (ho : o ∉ C)
    (hd : Disjoint C D) (he : Disjoint (connectedComponentIn Cᶜ o) D) :
    inside D o ⊆ inside C o := by
  have h : connectedComponentIn Cᶜ o ∪ C ⊆ connectedComponentIn Dᶜ o :=
    (adjoining hc hC ho).subset_connectedComponentIn (Or.inl (mem_connectedComponentIn ho))
      (fun _ hy ↦ hy.elim (fun hz ↦ disjoint_left.mp he hz) (fun hz ↦ disjoint_left.mp hd hz))
  exact fun _ hx ↦ ⟨fun hy ↦ hx.2 (h (Or.inr hy)),fun hy ↦ hx.2 (h (Or.inl hy))⟩

/-- 若两个闭集都位于对方的外侧，则它们所围区域不相交。 -/
theorem apart (hc : IsClosed C) (hC : IsConnected C) (hd : Disjoint C D)
    (h₁ : C ⊆ connectedComponentIn Dᶜ o) (h₂ : D ⊆ connectedComponentIn Cᶜ o) :
    Disjoint (inside C o) (inside D o) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y,hy'⟩ := hC.nonempty
  have he : Disjoint (connectedComponentIn Cᶜ x ∪ C) D := by
    apply disjoint_left.mpr
    intro z hz hd'
    exact hz.elim (fun h ↦ disjoint_left.mp (component_disjoint hx) (h₂ hd') h)
      (fun h ↦ disjoint_left.mp hd h hd')
  exact hy.2 (component_subset (adjoining hc hC hx.1) he.symm (Or.inr hy') (h₁ hy')
    (Or.inl (mem_connectedComponentIn hx.1)))

theorem laminar (K : ι → Set X) (hc : ∀ i, IsClosed (K i)) (hK : ∀ i, IsConnected (K i))
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (ho : ∀ i, o ∉ K i) :
    Laminar (fun i ↦ inside (K i) o) := by
  intro i j x hx hy
  by_cases h : i = j
  · subst j
    exact Or.inl Subset.rfl
  by_cases he : Disjoint (connectedComponentIn (K i)ᶜ o) (K j)
  · exact Or.inr (nest (hc i) (hK i) (ho i) (hd h) he)
  by_cases he' : Disjoint (connectedComponentIn (K j)ᶜ o) (K i)
  · exact Or.inl (nest (hc j) (hK j) (ho j) (hd (Ne.symm h)) he')
  obtain ⟨y,hy₁,hy₂⟩ := not_disjoint_iff.mp he
  obtain ⟨z,hz₁,hz₂⟩ := not_disjoint_iff.mp he'
  exact (disjoint_left.mp (apart (hc i) (hK i) (hd h)
    (component_subset (hK i).isPreconnected (hd (Ne.symm h)) hz₂ hz₁)
    (component_subset (hK j).isPreconnected (hd h) hy₂ hy₁)) hx hy).elim

end BKP.Coarea.Nest


namespace BKP.Coarea.Motion.Geometry

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] {ν : Measure X} {F : Finset X} {W : ℝ}
  {T : Terminals X m} {Z : Construction T ν W F} (G : Geometry Z)

/-- 各树边的实际源圈，索引包含树边和分量号。 -/
abbrev CircleIndex := (e : Branch Z.a T.J) × Fin (G.circles e).count

def source (i : G.CircleIndex) : RingLoop X := (G.circles i.1).loop i.2

def traceOf (i : G.CircleIndex) : Set X := range (G.source i).2

def inside (o : X) (i : G.CircleIndex) : Set X := Nest.inside (G.traceOf i) o

theorem traceOf_closed (i : G.CircleIndex) : IsClosed (G.traceOf i) :=
  (isCompact_range (G.source i).2.continuous).isClosed

theorem traceOf_connected (i : G.CircleIndex) : IsConnected (G.traceOf i) :=
  isConnected_range (G.source i).2.continuous

variable [PreconnectedSpace X]

/-- 可取任意极点当基点。后面的层状行只读取它在各个开域中是否出现。 -/
theorem inside_laminar {o : X} (ho : o ∈ F) : Laminar (G.inside o) := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  exact Nest.laminar G.traceOf G.traceOf_closed G.traceOf_connected G.separate
    (fun i hx ↦ G.avoids i.1 i.2 hx ho)

theorem inside_singletons {ι : Type*} {o : X} (ho : o ∈ F) (D : ι → Set X)
    (hd : ∀ i, (∃ j, D i = G.inside o j) ∨ ∃ y, D i = {y}) : Laminar D :=
  laminar_with_singletons (G.inside_laminar ho) D hd

end BKP.Coarea.Motion.Geometry
