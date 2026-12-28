module

public import BKP.CoareaBoundaryCommon

/-!
# 闭路族及相对一链

每一族只在源空间中要求简单且两两不交。在目标上忘掉一个区域内的
所有弧，便能直接逐条比较其余的相对一链。若忘掉的区域中全部闭路
零调，已有的相对链核定理再把等式送回绝对同调。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Singular BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Topology Classical

namespace BKP.Coarea.Contour

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  {K L E D : Set M} {ρ : M → S}

/-- 允许空族。指标可以是有限和型，故可同时装入外圈和各个孔圈。 -/
structure Family (K : Set M) where
  Idx : Type
  enum : Fintype Idx
  p : Idx → RingLoop M
  simple : ∀ i, InjOn (p i).2 (Iio 1)
  separate : Pairwise fun i j ↦ Disjoint (range (p i).2) (range (p j).2)
  cover : K = ⋃ i, range (p i).2

attribute [instance] Family.enum

namespace Family

variable (A : Family K)

theorem subset (i : A.Idx) : range (A.p i).2 ⊆ K := by
  conv_rhs => rw [A.cover]
  exact subset_iUnion (fun j ↦ range (A.p j).2) i

def mapped (h : ContinuousOn ρ K) (i : A.Idx) : RingLoop S :=
  let b := A.p i
  ⟨ρ b.1,⟨⟨ρ ∘ b.2,h.comp_continuous b.2.continuous
    (fun s ↦ A.subset i (mem_range_self s))⟩,congrArg ρ b.2.source,congrArg ρ b.2.target⟩⟩

def total (h : ContinuousOn ρ K) : H1 𝔽 S := ∑ i, cls (A.mapped h i)

def pins : Set M := range (fun i ↦ (A.p i).2 0) ∪ range (fun i ↦ (A.p i).2 half)

theorem pins_finite : A.pins.Finite := (finite_range _).union (finite_range _)

abbrev Split (A : Family K) (D : Set M) := ∀ i, Schedule (A.p i) D

theorem split_exists (hf : D.Finite) (hs : A.pins ⊆ D) : Nonempty (A.Split D) :=
  ⟨fun i ↦ Classical.choice (schedule_exists (A.simple i) hf
    (hs (Or.inl (mem_range_self i))) (hs (Or.inr (mem_range_self i))))⟩

variable {A}

namespace Split

variable (P : A.Split D)

abbrev Index {A : Family K} (P : A.Split D) := (i : A.Idx) × Fin (P i).n

def arc (i : Index P) : C(I,M) := (P i.1).arc i.2

theorem clean (i : Index P) : Clean D (arc P i) := (P i.1).clean _

theorem subset (i : Index P) : range (arc P i) ⊆ K :=
  ((P i.1).arc_subset i.2).trans (A.subset i.1)


theorem cover {x : M} (hx : x ∈ K) : ∃ i : Index P, x ∈ range (arc P i) := by
  have h : x ∈ ⋃ i, range (A.p i).2 := by rwa [← A.cover]
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  obtain ⟨k,hk⟩ := (P j).cover x hj
  exact ⟨⟨j,k⟩,hk⟩

theorem unique {x : M} (hx : x ∉ D) {i j : Index P}
    (hi : x ∈ range (arc P i)) (hj : x ∈ range (arc P j)) : i = j := by
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  have h : a = b := by
    by_contra h
    exact disjoint_left.mp (A.separate h) ((P a).arc_subset i hi) ((P b).arc_subset j hj)
  subst b
  exact congrArg (Sigma.mk a) ((P a).preimage_unique x hx i j hi hj)

variable (h : ContinuousOn ρ K)

def mapped (i : Index P) : C(I,S) := interval (A.mapped h i.1) (P i.1).t i.2

theorem pointwise (i : Index P) (s : I) : mapped P h i s = ρ (arc P i s) := rfl

def value (V : Set S) (i : Index P) : Relative 𝔽 V := (away 𝔽 V).mkQ (edge 𝔽 (mapped P h i))

theorem total (V : Set S) : ∑ i : Index P, value P h V i = forgetAway 𝔽 V (A.total h) := by
  rw [Family.total,map_sum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro i _
  change ∑ j : Fin (P i).n, (away 𝔽 V).mkQ
      (edge 𝔽 (interval (A.mapped h i) (P i).t j)) =
    (away 𝔽 V).mkQ (edge 𝔽 (A.mapped h i).2.toContinuousMap)
  rw [← map_sum, full_loop _ _ _ (P i).start (P i).stop]

end Split

end Family

end BKP.Coarea.Contour
