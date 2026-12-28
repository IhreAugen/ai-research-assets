module

public import BKP.CoareaBoundaryZero

/-!
# 从内部去掉一个闭邻域

若 V 的补集完全落在 U 内，则 U ∩ V 的边界恰为两个原边界的不交并。
把两份实际闭路族按和类型合并。即使目标上的投影有重合，
仍可按分量将模二同调类相加。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Singular
open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Contour

variable {M S : Type*} [MetricSpace M] [TopologicalSpace S]
  {ρ : M → S} {K L N U V : Set M}

namespace Family

/-- 指标在求和前不按投影去重。 -/
def combine (A : Family K) (B : Family L) (he : N = K ∪ L) (hd : Disjoint K L) :
    Family N where
  Idx := A.Idx ⊕ B.Idx
  enum := inferInstance
  p := Sum.elim A.p B.p
  simple := by
    rintro (i|i)
    · exact A.simple i
    · exact B.simple i
  separate := by
    rintro (i|i) (j|j) h
    · exact A.separate (show i ≠ j from fun e ↦ h (congrArg Sum.inl e))
    · exact hd.mono (A.subset i) (B.subset j)
    · exact hd.symm.mono (B.subset i) (A.subset j)
    · exact B.separate (show i ≠ j from fun e ↦ h (congrArg Sum.inr e))
  cover := by
    ext x
    rw [he,mem_union,mem_iUnion]
    constructor
    · rintro (h|h)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, range (A.p i).2 by rwa [← A.cover])
        exact ⟨Sum.inl i,hi⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, range (B.p i).2 by rwa [← B.cover])
        exact ⟨Sum.inr i,hi⟩
    · rintro ⟨i|i,hi⟩
      · exact Or.inl (A.subset i hi)
      · exact Or.inr (B.subset i hi)

theorem combine_total (A : Family K) (B : Family L) (he : N = K ∪ L) (hd : Disjoint K L)
    (ha : ContinuousOn ρ K) (hb : ContinuousOn ρ L) (hc : ContinuousOn ρ N) :
    (A.combine B he hd).total hc = A.total ha + B.total hb := by
  change ∑ i : A.Idx ⊕ B.Idx, cls ((A.combine B he hd).mapped hc i) = _
  rw [Fintype.sum_sum_type]
  rfl

end Family

section OpenRegion

/-- 若 V 的补集在 U 内，边界没有公共点，边界取并时也无遗漏。 -/
theorem inside_boundary (ho : IsOpen U) (hv : IsOpen V) (hs : Vᶜ ⊆ U) :
    frontier (U ∩ V) = frontier U ∪ frontier V ∧ Disjoint (frontier U) (frontier V) := by
  have hl : frontier U ⊆ V := by
    rw [ho.frontier_eq]
    exact fun _ h ↦ by_contra fun hn ↦ h.2 (hs hn)
  have hr : frontier V ⊆ U := by
    rw [hv.frontier_eq]
    exact fun _ h ↦ hs h.2
  refine ⟨Set.Subset.antisymm ?_ ?_,?_⟩
  · intro x hx
    exact (frontier_inter_subset U V hx).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  · rintro x (h|h)
    · exact (frontier_agree hv (hl h)).mp h
    rw [inter_comm]
    exact (frontier_agree ho (hr h)).mp h
  · exact disjoint_left.mpr fun _ hx hy ↦ hx.2 (by rw [ho.interior_eq]; exact hr hy)

end OpenRegion

section TameRegion

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X] {A B : Set X}

theorem Tame.remove (H : Tame A) (G : Tame B) (hs : Bᶜ ⊆ A) : Tame (A ∩ B) := by
  have hd := (inside_boundary H.opened G.opened hs).2
  exact H.inter G (Set.finite_empty.subset (fun _ h ↦ (disjoint_left.mp hd h.1 h.2).elim))
    (fun _ h ↦ (disjoint_left.mp hd h.1 h.2).elim)

end TameRegion

end BKP.Coarea.Contour
