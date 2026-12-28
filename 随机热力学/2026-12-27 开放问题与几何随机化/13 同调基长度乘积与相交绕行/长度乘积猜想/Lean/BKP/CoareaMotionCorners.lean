module

public import BKP.CoareaMotionHalfPlane

/-!
# 实际单元的半平面与象限图

非严格不等式同时成立的点若不在开集内，则恰有一个或两个等号。
坐标图中所有其他不等式均严格成立。证明包含闭包的反向包含关系，
即每个满足非严格不等式的点都能从单元内逼近。
-/

@[expose] public noncomputable section

open Set Filter
open scoped Classical Topology

namespace BKP.Coarea.Motion

variable {M ι : Type*} [MetricSpace M] [ChartedSpace Plane M]

/-- 光滑的边界图。横坐标经平移反射后指向内侧。 -/
def Side (U : Set M) (x : M) : Prop :=
  ∃ (C : Patch M) (b : Prop) (a : ℝ), x ∈ C.e.target ∧ Smooth C ∧
    signShift b a (C.e.symm x).1 = 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < signShift b a (C.e.symm y).1

/-- 光滑的角点图。两个分量经平移反射后均指向内侧。 -/
def Quadrant (U : Set M) (x : M) : Prop :=
  ∃ (C : Patch M) (b d : Prop) (a c : ℝ), x ∈ C.e.target ∧ Smooth C ∧
    signShift b a (C.e.symm x).1 = 0 ∧ signShift d c (C.e.symm x).2 = 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ↔
      0 < signShift b a (C.e.symm y).1 ∧ 0 < signShift d c (C.e.symm y).2

variable {U : Set M} {x : M}

theorem Side.half (h : Side U x) : Nonempty (HalfChart U x) := by
  obtain ⟨C,b,a,hx,_,hz,he⟩ := h
  let d := (signShift b a).prodCongr (Homeomorph.refl ℝ)
  exact HalfChart.of_eventually (C.e.symm.transHomeomorph d) hx hz he

theorem Quadrant.half (h : Quadrant U x) : Nonempty (HalfChart U x) := by
  obtain ⟨C,b,d,a,c,hx,_,hz,hz',he⟩ := h
  let e := ((signShift b a).prodCongr (signShift d c)).trans unfoldCorner
  apply HalfChart.of_eventually (C.e.symm.transHomeomorph e) hx
  · change min (signShift b a (C.e.symm x).1) (signShift d c (C.e.symm x).2) = 0
    rw [hz,hz',min_self]
  · filter_upwards [he] with y hy
    exact hy.trans lt_min_iff.symm

namespace Walls

variable {W : Walls ι M} {δ : ℝ} {F : Finset M} {i k : ι}

def corners (W : Walls ι M) (δ : ℝ) : Set M :=
  {x | ∃ i k, i ≠ k ∧ W.gap i δ x = 0 ∧ W.gap k δ x = 0}

theorem gap_coord {C : Patch M} (h : C.Adapted (W.f i)) (hx : x ∈ C.e.target) :
    W.gap i δ x = signShift (W.upper i) (W.a i δ) (C.e.symm x).1 := by
  have he := h _ (C.e.map_target hx)
  rw [C.e.right_inv hx] at he
  unfold gap
  rw [he]
  rfl

variable [Fintype ι]

theorem Transverse.side (H : W.Transverse F δ) (hf : ∀ i, Continuous (W.f i))
    (hi : W.gap i δ x = 0) (hp : ∀ k, k ≠ i → 0 < W.gap k δ x) :
    Side (W.cell δ) x := by
  obtain ⟨C,hx,hsm,ha⟩ := (H.single i x hi).1
  refine ⟨C,W.upper i,W.a i δ,hx,hsm,(gap_coord ha hx).symm.trans hi,?_⟩
  filter_upwards [C.e.open_target.mem_nhds hx,(W.other_open hf i δ).mem_nhds hp] with y hy hy'
  rw [← gap_coord ha hy]
  refine ⟨fun h ↦ h i,fun h k ↦ ?_⟩
  by_cases he : k = i
  · rwa [he]
  exact hy' k he

theorem Transverse.quadrant (H : W.Transverse F δ) (hf : ∀ i, Continuous (W.f i))
    (hn : ∀ l, 0 ≤ W.gap l δ x) (hc : x ∈ W.corners δ) :
    Quadrant (W.cell δ) x := by
  obtain ⟨i,k,hik,hi,hk⟩ := hc
  obtain ⟨C,hx,hsm,ha,hb⟩ := H.pair i k hik x hi hk
  have hg {y : M} (hy : y ∈ C.e.target) :
      W.gap k δ y = signShift (W.upper k) (W.a k δ) (C.e.symm y).2 := by
    have he := hb _ (C.e.map_target hy)
    rw [C.e.right_inv hy] at he
    unfold gap
    rw [he]
    rfl
  refine ⟨C,W.upper i,W.upper k,W.a i δ,W.a k δ,hx,hsm,
    (gap_coord ha hx).symm.trans hi,(hg hx).symm.trans hk,?_⟩
  have hs : ∀ᶠ y in 𝓝 x, ∀ l, l ≠ i → l ≠ k → 0 < W.gap l δ y := by
    simp only [eventually_all]
    intro l hli hlk
    exact (W.gap_cont hf l δ).continuousAt.eventually (lt_mem_nhds
      (lt_of_le_of_ne (hn l) (H.triple i k l hik hli.symm hlk.symm x hi hk).symm))
  filter_upwards [C.e.open_target.mem_nhds hx,hs] with y hy hs'
  rw [← gap_coord ha hy,← hg hy]
  refine ⟨fun h ↦ ⟨h i,h k⟩,fun h l ↦ ?_⟩
  by_cases hli : l = i
  · exact hli.symm ▸ h.1
  by_cases hlk : l = k
  · exact hlk.symm ▸ h.2
  exact hs' l hli hlk

theorem Transverse.model (H : W.Transverse F δ) (hf : ∀ i, Continuous (W.f i))
    (hn : ∀ l, 0 ≤ W.gap l δ x) (hx : x ∉ W.cell δ) :
    (x ∉ W.corners δ ∧ Side (W.cell δ) x) ∨ (x ∈ W.corners δ ∧ Quadrant (W.cell δ) x) := by
  by_cases hc : x ∈ W.corners δ
  · exact Or.inr ⟨hc,H.quadrant hf hn hc⟩
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, 0 < W.gap i δ x from hx)
  have hi' := le_antisymm (not_lt.mp hi) (hn i)
  refine Or.inl ⟨hc,H.side hf hi' (fun k hk ↦ lt_of_le_of_ne (hn k) ?_)⟩
  exact fun he ↦ hc ⟨i,k,hk.symm,hi',he.symm⟩

theorem Transverse.half (H : W.Transverse F δ) (hf : ∀ i, Continuous (W.f i))
    (hn : ∀ l, 0 ≤ W.gap l δ x) (hx : x ∉ W.cell δ) :
    Nonempty (HalfChart (W.cell δ) x) :=
  (H.model hf hn hx).elim (fun h ↦ h.2.half) (fun h ↦ h.2.half)

theorem Transverse.closure_eq (H : W.Transverse F δ) (hf : ∀ i, Continuous (W.f i)) :
    closure (W.cell δ) = {x | ∀ i, 0 ≤ W.gap i δ x} := by
  ext x
  constructor
  · intro hx i
    exact closure_minimal (t := {y | 0 ≤ W.gap i δ y}) (fun _ h ↦ (h i).le)
      (isClosed_le continuous_const (W.gap_cont hf i δ)) hx
  · intro hn
    by_cases hin : x ∈ W.cell δ
    · exact subset_closure hin
    obtain ⟨C⟩ := H.half hf hn hin
    exact C.in_closure C.mem C.zero.ge



omit [Fintype ι] in
theorem Transverse.finite_pair [CompactSpace M] (H : W.Transverse F δ)
    (hf : ∀ i, Continuous (W.f i)) (hne : i ≠ k) :
    {x | W.gap i δ x = 0 ∧ W.gap k δ x = 0}.Finite := by
  have hc : IsCompact {x | W.gap i δ x = 0 ∧ W.gap k δ x = 0} :=
    ((isClosed_eq (W.gap_cont hf i δ) continuous_const).inter
      (isClosed_eq (W.gap_cont hf k δ) continuous_const)).isCompact
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨hx,hx'⟩
  obtain ⟨C,hm,_,ha,hb⟩ := H.pair i k hne x hx hx'
  have he {y : M} (hy : y ∈ C.e.target) (hi : W.gap i δ y = 0) (hk : W.gap k δ y = 0) :
      C.e.symm y = (W.a i δ,W.a k δ) := by
    have hi' := ha _ (C.e.map_target hy)
    have hk' := hb _ (C.e.map_target hy)
    rw [C.e.right_inv hy,W.gap_zero.mp hi] at hi'
    rw [C.e.right_inv hy,W.gap_zero.mp hk] at hk'
    exact Prod.ext hi'.symm hk'.symm
  refine ⟨C.e.target,C.e.open_target,eq_singleton_iff_unique_mem.mpr ⟨⟨hm,hx,hx'⟩,?_⟩⟩
  rintro y ⟨hy,hi,hk⟩
  exact C.e.symm.injOn hy hm ((he hy hi hk).trans (he hm hx hx').symm)

theorem Transverse.finite_corners [CompactSpace M] (H : W.Transverse F δ)
    (hf : ∀ i, Continuous (W.f i)) : (W.corners δ).Finite := by
  let A (i k : ι) := {x | W.gap i δ x = 0 ∧ W.gap k δ x = 0}
  have hb : (⋃ i, ⋃ k, ⋃ _ : i ≠ k, A i k).Finite :=
    Set.finite_iUnion (fun _ ↦ Set.finite_iUnion (fun _ ↦
      Set.finite_iUnion (fun h ↦ H.finite_pair hf h)))
  refine hb.subset ?_
  rintro x ⟨i,k,hik,hx⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hik,hx⟩⟩⟩

end Walls

/-- 光滑曲线组成的边界，只有有限个象限型角点。 -/
structure Piecewise (U : Set M) : Prop where
  opened : IsOpen U
  split : ∃ A : Set M, A.Finite ∧ ∀ x ∈ frontier U,
    (x ∉ A ∧ Side U x) ∨ (x ∈ A ∧ Quadrant U x)

theorem Walls.Transverse.piecewise [Fintype ι] [CompactSpace M]
    {W : Walls ι M} {δ : ℝ} {F : Finset M} (H : W.Transverse F δ)
    (hf : ∀ i, Continuous (W.f i)) : Piecewise (W.cell δ) := by
  refine ⟨W.cell_open hf δ,W.corners δ,H.finite_corners hf,?_⟩
  intro x hx
  exact H.model hf (W.nonneg hf hx) (fun h ↦ hx.2 (by rw [(W.cell_open hf δ).interior_eq]; exact h))

namespace Piecewise

variable (H : Piecewise U)
include H

theorem half (hx : x ∈ frontier U) : Nonempty (HalfChart U x) := by
  obtain ⟨_,_,h⟩ := H.split
  exact (h x hx).elim (fun e ↦ e.2.half) (fun e ↦ e.2.half)

/-- 每个边界点也能从外部逼近，故闭包不会填掉狭缝。 -/
theorem exterior (hx : x ∈ frontier U) : x ∈ closure (closure U)ᶜ := by
  obtain ⟨C⟩ := H.half hx
  obtain ⟨D⟩ := C.opposite
  exact D.in_closure D.mem D.zero.ge

theorem regular : interior (closure U) = U := by
  apply Set.Subset.antisymm _ (H.opened.subset_interior_iff.mpr subset_closure)
  intro x hx
  by_contra hn
  have h := H.exterior (x := x) (by rw [H.opened.frontier_eq]; exact ⟨interior_subset hx,hn⟩)
  rw [closure_compl] at h
  exact h hx

theorem frontier_closure : frontier (closure U) = frontier U := by
  rw [frontier,closure_closure,H.regular,H.opened.frontier_eq]

end Piecewise

end BKP.Coarea.Motion
