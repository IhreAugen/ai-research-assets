module

public import BKP.CoareaMotion

/-!
# 有限个严格不等式的共同边界

在每一个扰动量上，按固定次序把边界点分配给第一个达到等号的约束。
即使扰动后的若干水平集重合，也没有重复计长。
初始时不同约束只需有可数个公共等号点，且各约束局部可取两侧的值。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace BKP.Coarea.Motion

/-- 每条约束的取值函数、移动阈值、保留方向。 -/
structure Walls (ι M : Type*) where
  f : ι → M → ℝ
  a : ι → ℝ → ℝ
  upper : ι → Prop

variable {ι M : Type*} [TopologicalSpace M]

/-- 在任意小邻域中，函数值能沿两个方向改变。 -/
def TwoSided (f : M → ℝ) (x : M) : Prop :=
  ∀ V : Set M, IsOpen V → x ∈ V →
    (∃ y ∈ V, f y < f x) ∧ (∃ y ∈ V, f x < f y)

namespace Walls

variable (W : Walls ι M) {i k : ι} {δ : ℝ} {x : M}

def gap (i : ι) (δ : ℝ) (x : M) : ℝ :=
  if W.upper i then W.a i δ - W.f i x else W.f i x - W.a i δ

def cell (δ : ℝ) : Set M := {x | ∀ i, 0 < W.gap i δ x}

def other (i : ι) (δ : ℝ) : Set M := {x | ∀ k, k ≠ i → 0 < W.gap k δ x}

omit [TopologicalSpace M] in
theorem gap_zero : W.gap i δ x = 0 ↔ W.f i x = W.a i δ := by
  unfold gap
  split
  · rw [sub_eq_zero,eq_comm]
  · rw [sub_eq_zero]

theorem gap_cont (hf : ∀ i, Continuous (W.f i)) (i : ι) (δ : ℝ) :
    Continuous (W.gap i δ) := by
  unfold gap
  by_cases h : W.upper i
  · simp only [ite_eq_left h]
    exact (continuous_const (y := W.a i δ)).sub (hf i)
  · simp only [ite_eq_right h]
    exact (hf i).sub (continuous_const (y := W.a i δ))

theorem gap_pair (hf : ∀ i, Continuous (W.f i)) (ha : ∀ i, Continuous (W.a i))
    (i : ι) : Continuous (fun p : ℝ × M ↦ W.gap i p.1 p.2) := by
  by_cases h : W.upper i
  · simp only [gap,ite_eq_left h]
    exact ((ha i).comp continuous_fst).sub ((hf i).comp continuous_snd)
  · simp only [gap,ite_eq_right h]
    exact ((hf i).comp continuous_snd).sub ((ha i).comp continuous_fst)

variable [Fintype ι]

def rank (i : ι) := Fintype.equivFin ι i

/-- 次序只用于消除重复计数，并非选中心的随机排列。 -/
def piece (i : ι) (δ : ℝ) : Set M :=
  frontier (W.cell δ) ∩ (level (W.f i) (W.a i δ) ∩
    {x | ∀ k, rank k < rank i → W.gap k δ x ≠ 0})

theorem cell_open (hf : ∀ i, Continuous (W.f i)) (δ : ℝ) : IsOpen (W.cell δ) := by
  simp only [cell, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (W.gap_cont hf i δ)

theorem other_open (hf : ∀ i, Continuous (W.f i)) (i : ι) (δ : ℝ) :
    IsOpen (W.other i δ) := by
  simp only [other, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt continuous_const (W.gap_cont hf k δ)

omit [Fintype ι] in
theorem nonneg (hf : ∀ i, Continuous (W.f i)) (hx : x ∈ frontier (W.cell δ)) (k : ι) :
    0 ≤ W.gap k δ x := by
  exact closure_minimal (t := {y | 0 ≤ W.gap k δ y}) (fun _ h ↦ (h k).le)
    (isClosed_le continuous_const (W.gap_cont hf k δ)) hx.1

theorem piece_meas [MeasurableSpace M] [BorelSpace M]
    (hf : ∀ i, Continuous (W.f i)) (i : ι) (δ : ℝ) : MeasurableSet (W.piece i δ) := by
  apply isClosed_frontier.measurableSet.inter
  apply (measurable_level (hf i).measurable _).inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    (isClosed_eq (W.gap_cont hf k δ) continuous_const).isOpen_compl.measurableSet

theorem pieces_disjoint (δ : ℝ) : Pairwise (fun i k ↦ Disjoint (W.piece i δ) (W.piece k δ)) := by
  intro i k hne
  apply Set.disjoint_left.mpr
  intro x hi hk
  have h : rank i ≠ rank k := fun he ↦ hne ((Fintype.equivFin ι).injective he)
  rcases lt_or_gt_of_ne h with h|h
  · exact hk.2.2 i h (W.gap_zero.mpr hi.2.1)
  · exact hi.2.2 k h (W.gap_zero.mpr hk.2.1)

theorem pieces_cover (hf : ∀ i, Continuous (W.f i)) (δ : ℝ) :
    ⋃ i, W.piece i δ = frontier (W.cell δ) := by
  apply Set.Subset.antisymm
  · exact iUnion_subset fun _ ↦ inter_subset_left
  intro x hx
  have hn : ¬ ∀ i, 0 < W.gap i δ x := by
    intro h
    exact hx.2 (by rw [(W.cell_open hf δ).interior_eq]; exact h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  let S := Finset.univ.filter (fun i ↦ W.gap i δ x = 0)
  have hs : S.Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm (not_lt.mp hi) (W.nonneg hf hx i)⟩⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S rank hs
  refine mem_iUnion.mpr ⟨k,hx,W.gap_zero.mp (Finset.mem_filter.mp hk).2,?_⟩
  intro l hl he
  exact not_le.mpr hl (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

/-- 其他约束全严格时，局部双侧性保证这点确实属于公共开集的边界。 -/
theorem on_boundary (hf : ∀ i, Continuous (W.f i)) (h : W.f i x = W.a i δ)
    (hside : TwoSided (W.f i) x) (ho : x ∈ W.other i δ) :
    x ∈ W.piece i δ := by
  have hn : x ∉ W.cell δ := fun he ↦ (he i).ne' (W.gap_zero.mpr h)
  have hc : x ∈ closure (W.cell δ) := by
    rw [mem_closure_iff]
    intro V hv hx
    obtain ⟨⟨u,hu,hu'⟩,⟨v,hv',hv''⟩⟩ := hside (V ∩ W.other i δ)
      (hv.inter (W.other_open hf i δ)) ⟨hx,ho⟩
    by_cases hb : W.upper i
    · refine ⟨u,hu.1,?_⟩
      intro k
      by_cases hk : k = i
      · subst k
        simpa [gap,hb,← h] using sub_pos.mpr hu'
      exact hu.2 k hk
    · refine ⟨v,hv'.1,?_⟩
      intro k
      by_cases hk : k = i
      · subst k
        simpa [gap,hb,← h] using sub_pos.mpr hv''
      exact hv'.2 k hk
  refine ⟨⟨hc,fun h' ↦ hn (interior_subset h')⟩,h,?_⟩
  intro k hk
  exact (ho k (fun he ↦ (ne_of_lt hk) (congrArg rank he))).ne'

theorem mass [MeasurableSpace M] [BorelSpace M] (hf : ∀ i, Continuous (W.f i))
    (ν : Measure M) (δ : ℝ) :
    ν (frontier (W.cell δ)) = ∑ i, ν (W.piece i δ) := by
  rw [← W.pieces_cover hf δ, measure_iUnion (W.pieces_disjoint δ)
    (fun i ↦ W.piece_meas hf i δ), tsum_fintype]

end Walls

end BKP.Coarea.Motion
