module

public import BKP.CoareaPolarCut

/-!
# 有向区域在整数系数下的边界关系

连续投影只在闭包上定义。把每个点附近的像限制在零调邻域，
随后用有限个光滑截断函数逐步切去这些点。每一步均使用有向弧比较，
最终得到投影的有向边界总类为零。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Singular
open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Oriented.Good

open BKP.Coarea.Contour BKP.Tube.Volume
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M S : Type*} [MetricSpace M] [ChartedSpace Plane M] [TopologicalSpace S]
  {vol : TopForm M} {ρ : M → S} {K U : Set M}

/-- 所有落在 V 内的闭路都在目标上零调。 -/
def NullOn (V : Set S) : Prop := ∀ y : S, ∀ p : Path y y, range p ⊆ V → loopClass ℤ p = 0

/-- 支撑条件只需在原区域闭包 K 的范围内检查。 -/
structure Cutoff (ρ : M → S) (K : Set M) where
  f : M → ℝ
  smooth : ContMDiff J L₁ ∞ f
  V : Set S
  null : NullOn V
  localizes : ∀ x ∈ K, 0 < f x → ρ x ∈ V

def Cutoff.center (C : Cutoff ρ K) : Set M := {x | C.f x = 1}

variable [IsManifold J ∞ M] [CompactSpace M]

theorem cutoff_at (h : ContinuousOn ρ K) {x : M} (hx : x ∈ K)
    {V : Set S} (hv : V ∈ 𝓝 (ρ x)) (hn : NullOn V) :
    ∃ C : Cutoff ρ K, C.center ∈ 𝓝 x := by
  have hm := (h x hx).preimage_mem_nhdsWithin hv
  obtain ⟨A,ho,ha,hs⟩ := mem_nhdsWithin.mp hm
  have hi : ({x} : Set M) ⊆ interior A := by
    rw [ho.interior_eq]
    exact singleton_subset_iff.mpr ha
  obtain ⟨f,hf,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) isClosed_singleton hi
  refine ⟨⟨f,f.contMDiff,V,hn,?_⟩,?_⟩
  · intro y hy hy'
    exact hs ⟨by_contra (fun h' ↦ hy'.ne' (hz y h')),hy⟩
  · rw [nhdsSet_singleton] at hf
    exact hf

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [SecondCountableTopology M]

/-- 一步切除的支撑控制没有使用投影在 K 外的任何性质。 -/
theorem cut_total (hv : Orientation vol) (H : Good vol U) (A : Family (frontier U)) (h : ContinuousOn ρ K)
    (hs : closure U ⊆ K) (C : Cutoff ρ K) :
    ∃ (W : Set M) (G : Good vol W) (hw : closure W ⊆ closure U)
      (B : Family (frontier W)), Disjoint (closure W) C.center ∧
      H.total A (h.mono (frontier_subset_closure.trans hs)) =
        G.total B (h.mono (frontier_subset_closure.trans (hw.trans hs))) := by
  obtain ⟨t,ht,htame,hfin⟩ := H.cut hv C.smooth zero_lt_one
  let E := {y | C.f y < t}
  have ho : IsOpen E := isOpen_lt C.smooth.continuous continuous_const
  have hw : closure (U ∩ E) ⊆ closure U := closure_mono inter_subset_left
  obtain ⟨B⟩ := htame.family
  refine ⟨U ∩ E,htame,hw,B,?_,?_⟩
  · have hh : closure (U ∩ E) ⊆ {y | C.f y ≤ t} :=
      closure_minimal (fun y h' ↦ (show C.f y < t from h'.2).le)
        (isClosed_le C.smooth.continuous continuous_const)
    exact disjoint_left.mpr fun y hy hy' ↦
      ht.2.not_ge (show 1 ≤ t by rw [← (show C.f y = 1 from hy')]; exact hh hy)
  · refine H.compare_total htame A B _ _ ho ?_ hfin ?_ ?_ C.null
    · intro x hx
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (and_iff_left hy).symm
    · rintro y ⟨hy,he⟩
      exact C.localizes y (hs hy.1) (ht.1.trans_le (not_lt.mp he))
    · rintro y ⟨hy,he⟩
      exact C.localizes y (hs (hw hy.1)) (ht.1.trans_le (not_lt.mp he))


theorem finite_zero (hv : Orientation vol) {ι : Type*} (h : ContinuousOn ρ K) (C : ι → Cutoff ρ K) (s : Finset ι)
    (H : Good vol U) (hs : closure U ⊆ K)
    (hc : closure U ⊆ ⋃ i ∈ s, (C i).center) (A : Family (frontier U)) :
    H.total A (h.mono (frontier_subset_closure.trans hs)) = 0 := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,
      iUnion_empty] at hc
    apply Finset.sum_eq_zero
    intro i _
    exact (hc ((A.subset i (mem_range_self 0)).1)).elim
  | @insert a s _ ih =>
    obtain ⟨W,G,hw,B,hd,he⟩ := cut_total hv H A h hs (C a)
    rw [he]
    apply ih G (hw.trans hs) _ B
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hc (hw hx))
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (disjoint_left.mp hd hx hm).elim
    exact mem_iUnion₂.mpr ⟨i,hi,hm⟩

/-- 适用于任意局部零调的目标，并且允许投影只在闭包上连续。 -/
theorem total_zero_local (hv : Orientation vol) (H : Good vol U) (A : Family (frontier U)) (h : ContinuousOn ρ (closure U))
    (hn : ∀ y : S, ∃ V ∈ 𝓝 y, NullOn V) : H.total A (h.mono frontier_subset_closure) = 0 := by
  have hc (x : closure U) : ∃ C : Cutoff ρ (closure U), C.center ∈ 𝓝 x.val := by
    obtain ⟨V,hv,hv'⟩ := hn (ρ x.val)
    exact cutoff_at h x.property hv hv'
  choose C hm using hc
  let O (x : closure U) := interior (C x).center
  have hc' : closure U ⊆ ⋃ x, O x := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hm ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := isClosed_closure.isCompact.elim_finite_subcover O (fun _ ↦ isOpen_interior) hc'
  apply finite_zero hv h C s H (Subset.refl _) _ A
  exact hs.trans (iUnion₂_mono (fun _ _ ↦ interior_subset))

variable {Y : Type*} [MetricSpace Y] [ChartedSpace Plane Y] {r : M → Y}

omit [IsManifold J ∞ M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [SecondCountableTopology M] in
theorem null_chart (y : Y) : ∃ V ∈ 𝓝 y, NullOn V := by
  let e := chartAt Plane y
  have hy := mem_chart_source Plane y
  obtain ⟨a,ha,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hy)
  let V := e.source ∩ e ⁻¹' Metric.ball (e y) a
  have ho : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  exact ⟨V,ho.mem_nhds ⟨hy,Metric.mem_ball_self ha⟩,
    fun _ p hp ↦ vanish_in_chart ℤ e (convex_ball _ _) hs p (fun s ↦ hp (mem_range_self s))⟩

/-- 只对整个边界取和。每个单独的边界圆可以代表非零同调类。 -/
theorem total_zero (hv : Orientation vol) (H : Good vol U) (A : Family (frontier U)) (h : ContinuousOn r (closure U)) :
    H.total A (h.mono frontier_subset_closure) = 0 :=
  total_zero_local hv H A h null_chart

end BKP.Coarea.Oriented.Good
