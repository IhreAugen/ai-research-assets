module

public import BKP.CoareaBoundaryJoin

/-!
# 有限极点及它们的局部边界类

投影只在极点之外连续。对每个极点任选一个单独围住它的参考开域。
域只须有有限个非光滑边界点。待考察的域和参考域的交集中可以取
一个公共小孔，孔外的两份边界和只差该孔的边界类。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Singular
open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Contour

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M S ι : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MetricSpace S] [ChartedSpace Plane S] {ρ : M → S} {U V : Set M} {p : ι → M}

/-- 每个给定极点属于 U 的内点或闭包的外点。s 正是内点的指标。 -/
structure Encloses (p : ι → M) (U : Set M) (s : Finset ι) : Prop where
  hit : ∀ i ∈ s, p i ∈ U
  only : ∀ i, p i ∈ closure U → i ∈ s

variable {s : Finset ι}

omit [ChartedSpace Plane M] in
theorem Encloses.away (h : Encloses p U s) (ho : IsOpen U) :
    frontier U ⊆ (range p)ᶜ := by
  rw [ho.frontier_eq]
  rintro _ hx ⟨i,rfl⟩
  exact hx.2 (h.hit i (h.only _ hx.1))

/-- 单独包含第 i 个极点的一份几何数据。既不要求与待考察域嵌套，
也不要求不同极点的参考开域两两不交。 -/
structure Reference (p : ι → M) (i : ι) where
  U : Set M
  tame : Tame U
  contains : Encloses p U {i}
  family : Family (frontier U)

def Reference.value {i : ι} (R : Reference p i) (h : ContinuousOn ρ (range p)ᶜ) :
    H1 𝔽 S := R.family.total (h.mono (R.contains.away R.tame.opened))

variable [IsManifold J ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

/-- 给定任意开邻域 O，删去一个包含 x 的闭小块，其补集 V 仍有正则边界。 -/
theorem small_hole {x : M} {O : Set M} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set M, Tame V ∧ x ∉ closure V ∧ Vᶜ ⊆ O := by
  have hs : ({x} : Set M) ⊆ interior O := by rwa [ho.interior_eq,singleton_subset_iff]
  obtain ⟨f,hf,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) isClosed_singleton hs
  have hU : Tame (univ : Set M) := by
    refine ⟨isOpen_univ,?_,?_⟩ <;> simp
  obtain ⟨t,ht,hV,_⟩ := hU.cut f.contMDiff zero_lt_one
  rw [univ_inter] at hV
  refine ⟨{y | f y < t},hV,?_,?_⟩
  · have hsub : closure {y | f y < t} ⊆ {y | f y ≤ t} :=
      closure_minimal (fun y h ↦ (show f y < t from h).le)
        (isClosed_le f.contMDiff.continuous continuous_const)
    intro h
    have hi : f x = 1 := hf.self_of_nhdsSet x (mem_singleton _)
    exact ht.2.not_ge (hi.ge.trans (hsub h))
  · intro y hy
    by_contra hn
    exact hy ((hz y hn).trans_lt ht.1)


/-- 每个内点极点贡献一次局部边界类。对同一组奇点可以任意更换参考域。 -/
theorem total_poles (R : ∀ i, Reference p i) (h : ContinuousOn ρ (range p)ᶜ)
    (H : Tame U) (A : Family (frontier U)) (hs : Encloses p U s) :
    A.total (h.mono (hs.away H.opened)) = ∑ i ∈ s, (R i).value h := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have he : closure U ⊆ (range p)ᶜ := by
      rintro _ hx ⟨i,rfl⟩
      exact Finset.notMem_empty i (hs.only i hx)
    rw [Finset.sum_empty]
    exact total_zero H A (h.mono he)
  | @insert i s hi ih =>
    let D := R i
    have hx := hs.hit i (Finset.mem_insert_self i s)
    have hx' := D.contains.hit i (Finset.mem_singleton_self i)
    obtain ⟨V,G,hout,hsub⟩ := small_hole (H.opened.inter D.tame.opened) ⟨hx,hx'⟩
    have hu : Vᶜ ⊆ U := hsub.trans inter_subset_left
    have hd : Vᶜ ⊆ D.U := hsub.trans inter_subset_right
    have hrest : ∀ j, j ≠ i → p j ∈ V := by
      intro j hj
      by_contra he
      exact hj (Finset.mem_singleton.mp (D.contains.only j (subset_closure (hd he))))
    have hs' : Encloses p (U ∩ V) s := by
      constructor
      · intro j hj
        exact ⟨hs.hit j (Finset.mem_insert_of_mem hj),hrest j (fun he ↦ hi (he ▸ hj))⟩
      · intro j hj
        rcases Finset.mem_insert.mp (hs.only j (closure_mono inter_subset_left hj)) with he|he
        · subst j
          exact (hout (closure_mono inter_subset_right hj)).elim
        exact he
    have hzero : closure (D.U ∩ V) ⊆ (range p)ᶜ := by
      rintro _ hj ⟨j,rfl⟩
      have he := Finset.mem_singleton.mp (D.contains.only j (closure_mono inter_subset_left hj))
      subst j
      exact hout (closure_mono inter_subset_right hj)
    have haway : frontier V ⊆ (range p)ᶜ := by
      rintro _ hj ⟨j,rfl⟩
      by_cases he : j = i
      · subst j
        exact hout hj.1
      exact hj.2 (by rw [G.opened.interior_eq]; exact hrest j he)
    obtain ⟨B⟩ := G.family
    obtain ⟨eu,du⟩ := inside_boundary H.opened G.opened hu
    obtain ⟨ed,dd⟩ := inside_boundary D.tame.opened G.opened hd
    have h₁ := ih (H.remove G hu) (A.combine B eu du) hs'
    have h₂ := total_zero (D.tame.remove G hd) (D.family.combine B ed dd) (h.mono hzero)
    rw [Family.combine_total _ _ _ _ (h.mono (hs.away H.opened)) (h.mono haway)] at h₁
    rw [Family.combine_total _ _ _ _ (h.mono (D.contains.away D.tame.opened))
      (h.mono haway)] at h₂
    have hb : (R i).value h = B.total (h.mono haway) :=
      (eq_neg_of_add_eq_zero_left h₂).trans (neg_self _)
    rw [Finset.sum_insert hi,hb,← h₁,add_left_comm,twice_zero,add_zero]



/-- 参考域本身由光滑分离函数的正则水平给出。 -/
theorem reference_exists [Finite ι] (hp : Injective p) (i : ι) :
    Nonempty (Reference p i) := by
  let K := p '' ({i} : Set ι)ᶜ
  have hK : IsClosed K := ((Set.toFinite _).image p).isClosed
  have hd : Disjoint {p i} K := by
    apply disjoint_left.mpr
    rintro _ hx ⟨j,hj,he⟩
    exact hj (hp (he.trans hx))
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_of_isClosed J
    (n := ⊤) isClosed_singleton hK hd
  have hU : Tame (univ : Set M) := by
    refine ⟨isOpen_univ,?_,?_⟩ <;> simp
  obtain ⟨t,ht,hV,_⟩ := hU.cut f.contMDiff zero_lt_one
  rw [univ_inter] at hV
  obtain ⟨B⟩ := hV.family
  refine ⟨⟨_,hV,⟨?_,?_⟩,B⟩⟩
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact (show f (p i) = 0 from h₀ (mem_singleton _)).trans_lt ht.1
  · intro j hj
    by_contra hne
    have h : f (p j) = 1 := h₁ (show p j ∈ K from
      ⟨j,fun he ↦ hne (Finset.mem_singleton.mpr he),rfl⟩)
    have hsub : closure {y | f y < t} ⊆ {y | f y ≤ t} :=
      closure_minimal (fun y h ↦ (show f y < t from h).le)
        (isClosed_le f.contMDiff.continuous continuous_const)
    exact ht.2.not_ge (h.ge.trans (hsub hj))

/-- 在给定连续投影下定义每个极点固有的局部同调类。 -/
def localClass [Finite ι] (hp : Injective p) (h : ContinuousOn ρ (range p)ᶜ) (i : ι) :
    H1 𝔽 S := (Classical.choice (reference_exists hp i)).value h

theorem total_local [Finite ι] (hp : Injective p) (h : ContinuousOn ρ (range p)ᶜ)
    (H : Tame U) (A : Family (frontier U)) (hs : Encloses p U s) :
    A.total (h.mono (hs.away H.opened)) = ∑ i ∈ s, localClass hp h i :=
  total_poles (fun i ↦ Classical.choice (reference_exists hp i)) h H A hs

/-- 包围同一极点的任一参考域，边界分量总类相等。 -/
theorem Reference.invariant [Finite ι] (hp : Injective p) (h : ContinuousOn ρ (range p)ᶜ)
    {i : ι} (R : Reference p i) : R.value h = localClass hp h i := by
  unfold value
  rw [total_local hp h R.tame R.family R.contains,Finset.sum_singleton]

end BKP.Coarea.Contour
