module

public import BKP.CoareaBoundaryCross

/-!
# 有限例外点的曲面开域

只要求每处有半平面拓扑图，在有限个例外点外有光滑的单侧图。
因此原树上的象限角点以及切除中保留下来的角点都可使用同一定理。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Contour

variable {M : Type*} [MetricSpace M] {U V : Set M} {x : M} {f : M → ℝ}

theorem Family.of_charts (K : Set M) (hc : IsCompact K) (h : Line.Charts K) :
    Nonempty (Family K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨n,x,p,hi,hd,he⟩ := h.circles
  let q (i : Fin n) := (p i).map continuous_subtypeVal
  refine ⟨⟨Fin n,inferInstance,fun i ↦ ⟨(x i).val,q i⟩,?_,?_,?_⟩⟩
  · exact fun i _ ha _ hb h' ↦ hi i ha hb (Subtype.ext h')
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨u,hu⟩
    exact disjoint_left.mp (hd hij) (mem_range_self s) ⟨u,Subtype.ext hu⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,s,hs⟩ := he ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨i,s,congrArg Subtype.val hs⟩
  · intro hy
    obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hy
    exact (p i s).property

theorem frontier_agree (ho : IsOpen V) (hx : x ∈ V) :
    x ∈ frontier U ↔ x ∈ frontier (U ∩ V) := by
  have h := Set.ext_iff.mp (frontier_inter_open_inter (s := U) ho) x
  simpa only [mem_inter_iff,hx,and_true] using h.symm

theorem half_inter (hu : Nonempty (HalfChart U x)) (hv : V ∈ 𝓝 x) :
    Nonempty (HalfChart (U ∩ V) x) := by
  obtain ⟨C⟩ := hu
  apply HalfChart.of_eventually C.e C.mem C.zero
  filter_upwards [C.e.open_source.mem_nhds C.mem,hv] with y hy hv'
  exact ⟨fun h ↦ (C.inside _ hy).mp h.1,fun h ↦ ⟨(C.inside _ hy).mpr h,hv'⟩⟩

variable [ChartedSpace Plane M]

theorem side_inter (hu : Side U x) (hv : V ∈ 𝓝 x) : Side (U ∩ V) x := by
  obtain ⟨C,b,a,hx,hs,hz,he⟩ := hu
  refine ⟨C,b,a,hx,hs,hz,?_⟩
  filter_upwards [he,hv] with y hy hv'
  exact ⟨fun h ↦ hy.mp h.1,fun h ↦ ⟨hy.mpr h,hv'⟩⟩

structure Tame (U : Set M) : Prop where
  opened : IsOpen U
  half : ∀ x ∈ frontier U, Nonempty (HalfChart U x)
  finite : {x ∈ frontier U | ¬ Side U x}.Finite

theorem tame_of_piecewise (h : Piecewise U) : Tame U := by
  refine ⟨h.opened,fun _ ↦ h.half,?_⟩
  obtain ⟨A,hA,he⟩ := h.split
  exact hA.subset (fun x hx ↦ (he x hx.1).elim (fun hs ↦ (hx.2 hs.2).elim) And.left)

namespace Tame

variable (H : Tame U)
include H

theorem charts : Line.Charts (frontier U) := line_charts H.opened H.half

theorem family [CompactSpace M] : Nonempty (Family (frontier U)) :=
  Family.of_charts _ isClosed_frontier.isCompact H.charts

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

/-- 可数张开图的坏值集之并仍为零测。除去原有例外点的有限像后，
同一水平同时横截于整个旧边界。 -/
theorem transverse [SecondCountableTopology M] (hf : ContMDiff J L₁ ∞ f) :
    ∀ᵐ t : ℝ, ∀ x ∈ frontier U, f x = t → Nonempty (Cross U f x) := by
  let A := {x ∈ frontier U | ¬ Side U x}
  have ha : ∀ᵐ t : ℝ, t ∉ f '' A := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using (H.finite.image f).measure_zero volume
  let B := {x | Side U x}
  rcases B.eq_empty_or_nonempty with hb|hb
  · filter_upwards [ha] with t ht x hx he
    exact (ht ⟨x,⟨hx,fun h ↦ Set.notMem_empty x (hb ▸ (show x ∈ B from h))⟩,he⟩).elim
  let P (V : Set M) := ∀ᵐ t : ℝ, ∀ y ∈ V, y ∈ frontier U → f y = t → Nonempty (Cross U f y)
  obtain ⟨V,hs,hp⟩ := Sard.countable_cover hb P (by
    intro x hx
    obtain ⟨C,hx'⟩ := patch_of_side hx
    exact ⟨C.V,C.opened,hx',C.ae_cross H.opened hf⟩)
  have hall : ∀ᵐ t : ℝ, ∀ n, ∀ y ∈ V n, y ∈ frontier U → f y = t → Nonempty (Cross U f y) :=
    ae_all_iff.mpr (fun n ↦ (hp n).2)
  filter_upwards [ha,hall] with t ht h x hx he
  have hx' : Side U x := by_contra fun hn ↦ ht ⟨x,⟨hx,hn⟩,he⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hs hx')
  exact h n x hn hx he



/-- 在普通点沿用原图，只有两条边界相遇时才需要新的局部图。 -/
theorem inter (G : Tame V) (hc : (frontier U ∩ frontier V).Finite)
    (hh : ∀ x ∈ frontier U ∩ frontier V, Nonempty (HalfChart (U ∩ V) x)) :
    Tame (U ∩ V) := by
  have classify {y : M} (hy : y ∈ frontier (U ∩ V)) :
      (y ∈ frontier U ∧ y ∈ V) ∨ (y ∈ frontier V ∧ y ∈ U) ∨
        y ∈ frontier U ∩ frontier V := by
    by_cases hv : y ∈ V
    · exact Or.inl ⟨(frontier_agree G.opened hv).mpr hy,hv⟩
    by_cases hu : y ∈ U
    · rw [inter_comm] at hy
      exact Or.inr (Or.inl ⟨(frontier_agree H.opened hu).mpr hy,hu⟩)
    right; right
    rw [G.opened.frontier_eq,H.opened.frontier_eq]
    exact ⟨⟨closure_mono inter_subset_left hy.1,hu⟩,closure_mono inter_subset_right hy.1,hv⟩
  refine ⟨H.opened.inter G.opened,?_,?_⟩
  · intro x hx
    rcases classify hx with h|h|h
    · exact half_inter (H.half x h.1) (G.opened.mem_nhds h.2)
    · rw [inter_comm]
      exact half_inter (G.half x h.1) (H.opened.mem_nhds h.2)
    exact hh x h
  · apply (H.finite.union (G.finite.union hc)).subset
    rintro x ⟨hx,hn⟩
    rcases classify hx with h|h|h
    · exact Or.inl ⟨h.1,fun hs ↦ hn (side_inter hs (G.opened.mem_nhds h.2))⟩
    · rw [inter_comm] at hn
      exact Or.inr (Or.inl ⟨h.1,fun hs ↦ hn (side_inter hs (H.opened.mem_nhds h.2))⟩)
    exact Or.inr (Or.inr h)

end Tame

end BKP.Coarea.Contour
