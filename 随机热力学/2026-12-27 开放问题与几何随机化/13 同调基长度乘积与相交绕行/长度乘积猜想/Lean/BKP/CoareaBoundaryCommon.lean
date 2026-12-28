module

public import BKP.CoareaBoundaryMarks

/-!
# 共同区域中的弧匹配

两条一维边界在开集 E 内一致，且从共同边界离开 E 只能经过有限
标点。删去这些点后，一条分割弧的内部要么全在 E，要么全不在 E。
两边的弧内部在 E 中相遇时，它们在相应边界内既开又闭，
由连通性得到包含关系。最后取闭包恢复端点。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval
open scoped Topology Classical

namespace BKP.Coarea.Contour

variable {M : Type*} [TopologicalSpace M] {E D K L : Set M}

def core (a : C(I,M)) (D : Set M) := range a \ D

variable {a b : C(I,M)}

theorem Clean.core_eq (ha : Clean D a) : core a D = a '' Ioo (0:I) 1 := by
  ext x
  constructor
  · rintro ⟨⟨s,rfl⟩,hs⟩
    have h₀ : (0:I) ≠ s := fun h ↦ hs (h ▸ ha.left)
    have h₁ : s ≠ (1:I) := fun h ↦ hs (h.symm ▸ ha.right)
    exact ⟨s,⟨(show (0:I) ≤ s from bot_le).lt_of_ne h₀,
      (show s ≤ (1:I) from le_top).lt_of_ne h₁⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨mem_range_self s,ha.inside s hs⟩

theorem Clean.connected (ha : Clean D a) : IsPreconnected (core a D) := by
  rw [ha.core_eq]
  exact isPreconnected_Ioo.image _ a.continuous.continuousOn

variable [T2Space M]

theorem Clean.dense (ha : Clean D a) : closure (core a D) = range a := by
  rw [ha.core_eq]
  refine Set.Subset.antisymm
    (closure_minimal (image_subset_range _ _) (isCompact_range a.continuous).isClosed) ?_
  rintro _ ⟨s,rfl⟩
  apply image_closure_subset_closure_image a.continuous
  refine ⟨s,?_,rfl⟩
  rw [closure_Ioo zero_ne_one]
  exact ⟨bot_le,le_top⟩

omit [T2Space M] in
/-- 连通集在一个相对闭集上具有开刻画时，不能跨过它的边界。 -/
theorem trap {T O C : Set M} (ht : IsPreconnected T) (ho : IsOpen O)
    (hc : IsClosed C) (he : ∀ x ∈ T, x ∈ O ↔ x ∈ C)
    (hm : (T ∩ O).Nonempty) : T ⊆ O := by
  have hu : T ⊆ O ∪ Cᶜ := fun x hx ↦ (em (x ∈ C)).elim
    (fun h ↦ Or.inl ((he _ hx).mpr h)) Or.inr
  intro x hx
  by_contra hn
  obtain ⟨y,hy,h₁,h₂⟩ := ht O Cᶜ ho hc.isOpen_compl hu hm
    ⟨x,hx,fun h ↦ hn ((he _ hx).mpr h)⟩
  exact h₂ ((he _ hy).mp h₁)

theorem Clean.open_arc (ha : Clean D a) (hs : range a ⊆ K) (hc : Line.Charts K)
    (hd : D.Finite) :
    ∃ O : Set M, IsOpen O ∧ ∀ x ∈ K, x ∈ O ↔ x ∈ core a D := by
  let b (t : I) : K := ⟨a t,hs (mem_range_self t)⟩
  have hb : Continuous b := a.continuous.subtype_mk _
  have hi : Injective b := fun _ _ h ↦ ha.injective (congrArg Subtype.val h)
  have ho : IsOpen ((Subtype.val : K → M) ⁻¹' core a D) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : x.val ∈ core a D := hx
    rw [ha.core_eq] at hx'
    obtain ⟨s,hz,he⟩ := hx'
    have he' : b s = x := Subtype.ext he
    have hi' := hc.interior hb hi.injOn hz
    rw [he'] at hi'
    have hn : x.val ∉ D := (show x.val ∈ core a D from hx).2
    filter_upwards [hi', (hd.isClosed.isOpen_compl.preimage continuous_subtypeVal).mem_nhds hn]
      with y hy hy'
    obtain ⟨t,rfl⟩ := hy
    exact ⟨mem_range_self t,hy'⟩
  obtain ⟨O,hO,hO'⟩ := isOpen_induced_iff.mp ho
  exact ⟨O,hO,fun x hx ↦ Set.ext_iff.mp hO' (⟨x,hx⟩ : K)⟩

theorem Clean.arc_contains (ha : Clean D a) (hb : Clean D b)
    (hs : range b ⊆ K) (hc : Line.Charts K) (hd : D.Finite)
    (hk : core a D ⊆ K) (hx : (core a D ∩ core b D).Nonempty) :
    range a ⊆ range b := by
  obtain ⟨O,hO,ho⟩ := hb.open_arc hs hc hd
  have he (x) (h : x ∈ core a D) : x ∈ O ↔ x ∈ range b :=
    (ho x (hk h)).trans ⟨fun h' ↦ h'.1,fun h' ↦ ⟨h',h.2⟩⟩
  obtain ⟨x,hx,hx'⟩ := hx
  have h := trap ha.connected hO (isCompact_range b.continuous).isClosed he
    ⟨x,hx,(ho _ (hk hx)).mpr hx'⟩
  rw [← ha.dense]
  exact closure_minimal (fun y hy ↦ (he y hy).mp (h hy)) (isCompact_range b.continuous).isClosed


/-- 共同区域及其余部分的分界已全部标记。 -/
structure Shared (K L E D : Set M) : Prop where
  left : Line.Charts K
  right : Line.Charts L
  marks : D.Finite
  opened : IsOpen E
  same : ∀ x ∈ E, x ∈ K ↔ x ∈ L
  border : ∃ C : Set M, IsClosed C ∧ ∀ x ∈ (K ∪ L) \ D, x ∈ E ↔ x ∈ C

def active (D E : Set M) (a : C(I,M)) := (core a D ∩ E).Nonempty

namespace Shared

variable (H : Shared K L E D)
include H

omit [T2Space M] in
theorem symm : Shared L K E D := by
  refine ⟨H.right,H.left,H.marks,H.opened,fun x h ↦ (H.same x h).symm,?_⟩
  rw [union_comm]
  exact H.border

omit [T2Space M] in
theorem common (ha : Clean D a) (hk : range a ⊆ K) (hx : active D E a) :
    core a D ⊆ E := by
  obtain ⟨C,hc,he⟩ := H.border
  exact trap ha.connected H.opened hc (fun x h ↦ he x ⟨Or.inl (hk h.1),h.2⟩) hx

theorem matching (ha : Clean D a) (hb : Clean D b)
    (hk : range a ⊆ K) (hl : range b ⊆ L)
    {x : M} (hx : x ∈ core a D) (hy : x ∈ core b D) (he : x ∈ E) : range a = range b := by
  have a' := H.common ha hk ⟨x,hx,he⟩
  have b' := H.symm.common hb hl ⟨x,hy,he⟩
  apply Set.Subset.antisymm
  · exact ha.arc_contains hb hl H.right H.marks
      (fun y h ↦ (H.same _ (a' h)).mp (hk h.1)) ⟨x,hx,hy⟩
  · exact hb.arc_contains ha hk H.left H.marks
      (fun y h ↦ (H.same _ (b' h)).mpr (hl h.1)) ⟨x,hy,hx⟩

end Shared

theorem Clean.outside (ha : Clean D a) (ho : IsOpen E) (hn : ¬ active D E a) :
    range a ⊆ Eᶜ := by
  rw [← ha.dense]
  exact closure_minimal (fun x hx h ↦ hn ⟨x,hx,h⟩) ho.isClosed_compl

end BKP.Coarea.Contour
