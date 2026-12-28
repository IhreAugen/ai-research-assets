module
public import BKP.Net
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Connected.Clopen

@[expose] public noncomputable section
namespace BKP
open Classical
open scoped Bundle ContDiff ENNReal Topology
open Set unitInterval MeasureTheory Bundle Manifold Singular Filter

/-!
# 引理 5 的网点选取、面积计数和满射

这里仅在基曲线的并集 K 上要求半径 1/8 球的面积至少为 1/32。
有限测度 μ 表示封帽曲面的面积测度。小球下界是此文件的输入。
-/

open Metric

variable {X : Type*} [MetricSpace X]

def NetSeparated (s : Finset X) : Prop :=
  (s : Set X).Pairwise (fun x y => (1 : ℝ)/4 ≤ dist x y)

section Area
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {K : Set X}

theorem packing_bound
    (hball : ∀ x ∈ K, 1/32 ≤ μ.real (ball x (1/8))) (s : Finset X)
    (hc : (s : Set X) ⊆ K) (hsep : NetSeparated s) :
    (s.card : ℝ) ≤ 32 * μ.real univ := by
  have hd : (s : Set X).PairwiseDisjoint (fun x => ball x (1/8)) := by
    intro x hx y hy hne
    exact ball_disjoint_ball (le_trans (by norm_num) (hsep hx hy hne))
  have h : (s.card : ℝ) * (1/32) ≤ μ.real univ := by
    calc
      _ = ∑ _x ∈ s, (1 : ℝ)/32 := by simp
      _ ≤ ∑ x ∈ s, μ.real (ball x (1/8)) :=
        Finset.sum_le_sum fun x hx => hball x (hc hx)
      _ = μ.real (⋃ x ∈ s, ball x (1/8)) :=
        (measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)).symm
      _ ≤ _ := measureReal_mono (subset_univ _)
  linarith

theorem maximal_packing (hball : ∀ x ∈ K, 1/32 ≤ μ.real (ball x (1/8))) :
    ∃ s : Finset X, (s : Set X) ⊆ K ∧ NetSeparated s ∧ (s.card : ℝ) ≤ 32 * μ.real univ ∧
    ∀ x ∈ K, ∃ z ∈ s, dist x z < 1/4 := by
  let P := fun n : ℕ => ∃ s : Finset X, (s : Set X) ⊆ K ∧ NetSeparated s ∧ s.card = n
  let N := ⌊32 * μ.real univ⌋₊
  have hp : P 0 := ⟨∅, by simp, by simp [NetSeparated], rfl⟩
  obtain ⟨s, hc, hsep, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) hp
  refine ⟨s, hc, hsep, packing_bound μ hball s hc hsep, ?_⟩
  intro x hx
  by_contra! hn
  have hnx : x ∉ s := by
    intro h
    have hh := hn x h
    rw [dist_self] at hh
    norm_num at hh
  have hnew : NetSeparated (insert x s) := by
    rw [NetSeparated, Finset.coe_insert]
    apply Set.Pairwise.insert hsep
    exact fun y hy _ => ⟨hn y hy, by rw [dist_comm]; exact hn y hy⟩
  have hsub : (↑(insert x s) : Set X) ⊆ K := by
    rw [Finset.coe_insert]
    exact insert_subset hx hc
  have hle : (insert x s).card ≤ N :=
    Nat.le_floor (packing_bound μ hball _ hsub hnew)
  have hlt : Nat.findGreatest P N < (insert x s).card := by
    rw [Finset.card_insert_of_notMem hnx, hcard]
    exact Nat.lt_succ_self _
  exact Nat.findGreatest_is_greatest hlt hle ⟨insert x s, hsub, hnew, rfl⟩

end Area

/-- 达到最大值的覆盖半径仍严格小于 1/4，故可将连接弧统一取短于 r。 -/
theorem connectors (hi : Intrinsic X) {K : Set X} (hK : IsCompact K) (hK' : K.Nonempty)
    (s : Finset X) (hc : ∀ x ∈ K, ∃ z ∈ s, dist x z < 1/4) :
    ∃ (a : X → ↥s) (c : ∀ x : X, Path x (a x).val) (r : ℝ), 0 < r ∧ r < 1/4 ∧
      ∀ x ∈ K, (c x).length < ENNReal.ofReal r := by
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hK' (continuous_infDist_pt (s : Set X)).continuousOn
  obtain ⟨z, hz, hd⟩ := hc x hx
  have hs : (s : Set X).Nonempty := ⟨z, hz⟩
  obtain ⟨r, hrr, hr⟩ := exists_between ((infDist_le_dist_of_mem (s := (s : Set X)) hz).trans_lt hd)
  have rp : 0 < r := infDist_nonneg.trans_lt hrr
  have hmin : ∀ y : X, ∃ v : ↥s, infDist y (s : Set X) = dist y v.val := by
    intro y
    obtain ⟨v, hv, he⟩ := s.finite_toSet.isCompact.exists_infDist_eq_dist hs y
    exact ⟨⟨v, hv⟩, he⟩
  choose a ha using hmin
  have hs' : ∀ y : X, ∃ p : Path y (a y).val, y ∈ K → p.length < ENNReal.ofReal r := by
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨p, hp⟩ := hi.path_lt (x := y) (y := (a y).val)
        (show dist y (a y).val < r by rw [← ha]; exact (hm hy).trans_lt hrr)
      exact ⟨p, fun _ => hp⟩
    · obtain ⟨p, _⟩ := hi y (a y).val ⊤ (edist_lt_top _ _)
      exact ⟨p, fun h => (hy h).elim⟩
  choose c hsc using hs'
  exact ⟨a, c, r, rp, hr, hsc⟩

/-- 对一组真实的闭路同调基，构造同一个有限网格。所有闭路的同调类都落在模
二维边界的图边张成空间中。因此该空间包含整个一维同调。 -/
theorem packing_onto [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hi : Intrinsic X) (hs : UnitSystole X)
    {q : ℕ} (hq : 0 < q) (base : Fin q → X) (p : ∀ i, Path (base i) (base i))
    (hp : ∀ i, (p i).length ≠ ⊤)
    (B : Module.Basis (Fin q) F₂ (H1 F₂ X)) (hB : ∀ i, B i = loopClass F₂ (p i))
    (hball : ∀ i, ∀ t : I, 1/32 ≤ μ.real (ball (p i t) (1/8))) :
    ∃ s : Finset X, NetSeparated s ∧ (s.card : ℝ) ≤ 32 * μ.real univ ∧
      cyclesMod F₂ X ≤ netSpan hi (fun v : ↥s => v.val) := by
  let K : Set X := ⋃ i, range (p i)
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_range (p i).continuous
  have hmem (i : Fin q) (t : I) : p i t ∈ K := mem_iUnion.mpr ⟨i, t, rfl⟩
  have hne : K.Nonempty := ⟨_, hmem ⟨0, hq⟩ 0⟩
  have hball' : ∀ x ∈ K, 1/32 ≤ μ.real (ball x (1/8)) := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
    exact hball i t
  obtain ⟨s, _, hsep, hbound, hc⟩ := maximal_packing μ hball'
  obtain ⟨a, c, r, hr, hr', hca⟩ := connectors hi hK hne s hc
  refine ⟨s, hsep, hbound, ?_⟩
  have hg : Submodule.map (cyclesMod F₂ X).subtype (Submodule.span F₂ (range B)) ≤
      netSpan hi (fun v : ↥s => v.val) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hB i]
    exact loop_in_netSpan hi hs (z := fun v : ↥s => v.val) (a := a) c hr hr'
      (hp i) (fun t => hca _ (hmem i t))
  rwa [B.span_eq, Submodule.map_subtype_top] at hg

end BKP
