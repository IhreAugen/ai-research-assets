module

public import BKP.IntersectionTwoFactor
public import BKP.LineCircle

/-!
# 一维交界的端点与局部常值标签

将闭覆盖的交界看成嵌入圆的一部分。若一个连通分支含有相对边界点，
就在圆上缺掉的一点剪开。该分支成为闭区间，故只能有两个端点。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

open scoped Classical

namespace Mosaic


variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]

/-- 在嵌入圆上剪开后，闭连通真子集的相对边界至多有两点。 -/
theorem two_ends (H : Line.Charts Y) {C : Set Y} (hc : IsClosed C)
    (hp : IsPreconnected C) (x : Y) (hx : x ∈ C) (hb : x ∈ closure Cᶜ) :
    ∃ a b : Y, ∀ y ∈ C, y ∈ closure Cᶜ → y = a ∨ y = b := by
  have hco : IsOpen (connectedComponent x) := by
    obtain ⟨p,_,ho,he⟩ := H.component x
    rwa [← he]
  obtain ⟨w,hw,hn⟩ := mem_closure_iff_nhds.mp hb _
    (hco.mem_nhds mem_connectedComponent)
  obtain ⟨p,hi,ho,he⟩ := H.component w
  have hs : C ⊆ range p := by
    rw [he,← connectedComponent_eq hw]
    exact hp.subset_connectedComponent hx
  have ht (s : I) (hs : p s ∈ C) : s ∈ Iio 1 := by
    apply lt_of_le_of_ne (show s ≤ (1:I) from unitInterval.le_one s)
    rintro rfl
    exact hn (by simpa using hs)
  have hin {a b : I} (ha : p a ∈ C) (h : p a = p b) : a = b :=
    hi (ht a ha) (ht b (h ▸ ha)) h
  have hq : IsCompact (p ⁻¹' C) := (hc.preimage p.continuous).isCompact
  obtain ⟨t,rfl⟩ := hs hx
  have hne : (p ⁻¹' C).Nonempty := ⟨t,hx⟩
  obtain ⟨a,ha⟩ := hq.exists_isLeast hne
  obtain ⟨b,hb'⟩ := hq.exists_isGreatest hne
  have hseg : Icc a b ⊆ p ⁻¹' C := by
    intro s h
    have hc' : C ⊆ (p '' Iic s) ∪ (p '' Ici s) := by
      intro y hy
      obtain ⟨u,rfl⟩ := hs hy
      exact (le_total u s).imp (fun h' => ⟨u,h',rfl⟩) (fun h' => ⟨u,h',rfl⟩)
    obtain ⟨y,hy,⟨u,hu,he⟩,v,hv,he'⟩ := isPreconnected_closed_iff.mp hp _ _
      (isClosed_Iic.isCompact.image p.continuous).isClosed
      (isClosed_Ici.isCompact.image p.continuous).isClosed hc'
      ⟨p a,ha.1,a,h.1,rfl⟩ ⟨p b,hb'.1,b,h.2,rfl⟩
    have huv : u = v := hin (he.symm ▸ hy) (he.trans he'.symm)
    have hus : u = s := le_antisymm hu (huv.symm ▸ hv)
    exact hus ▸ (show p u ∈ C from he.symm ▸ hy)
  refine ⟨p a,p b,?_⟩
  intro y hy hf
  obtain ⟨u,rfl⟩ := hs hy
  by_cases h₁ : u = a
  · exact Or.inl (congrArg p h₁)
  by_cases h₂ : u = b
  · exact Or.inr (congrArg p h₂)
  have hu : u ∈ Ioo a b := ⟨lt_of_le_of_ne (ha.2 hy) (Ne.symm h₁),
    lt_of_le_of_ne (hb'.2 hy) h₂⟩
  have hc' : IsClosed (p '' (Ioo a b)ᶜ) :=
    (isOpen_Ioo.isClosed_compl.isCompact.image p.continuous).isClosed
  have hn' : p u ∉ p '' (Ioo a b)ᶜ := by
    rintro ⟨v,hv,he⟩
    exact hv ((hin hy he.symm) ▸ hu)
  obtain ⟨y,⟨⟨v,rfl⟩,hv⟩,hc''⟩ := mem_closure_iff_nhds.mp hf _
    (inter_mem (ho.mem_nhds (mem_range_self u)) (hc'.isOpen_compl.mem_nhds hn'))
  have hvi : v ∈ Ioo a b := by
    by_contra nh
    exact hv ⟨v,nh,rfl⟩
  exact (hc'' (hseg (Ioo_subset_Icc_self hvi))).elim


/-- 紧子空间中，用有限个开闭集区分有限标记所落的连通分支。 -/
theorem clopen_marks {X : Type*} (f : Y → X) (hf : Function.Injective f)
    {T : Set X} (hT : T.Finite) :
    ∃ g : Y → Set (X × X), (∀ x, ∀ᶠ y in 𝓝 x, g y = g x) ∧
      ∀ x y, f x ∈ T → f y ∈ T → g x = g y → y ∈ connectedComponent x := by
  have hsep (x y : Y) : ∃ A : Set Y, IsClopen A ∧ x ∈ A ∧
      (y ∈ A → y ∈ connectedComponent x) := by
    by_cases h : y ∈ connectedComponent x
    · exact ⟨univ,isClopen_univ,mem_univ _,fun _ => h⟩
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at h
    obtain ⟨A,hA⟩ := not_forall.mp h
    exact ⟨A,A.property.1,A.property.2,fun hy => (hA hy).elim⟩
  choose U hu ha hb using hsep
  let S := f ⁻¹' T
  have hs : S.Finite := hT.preimage hf.injOn
  let g := fun z : Y => {q : X × X | ∃ x ∈ S, ∃ y ∈ S, q = (f x,f y) ∧ z ∈ U x y}
  refine ⟨g,?_,?_⟩
  · intro z
    have he : ∀ᶠ w in 𝓝 z, ∀ x ∈ S, ∀ y ∈ S, w ∈ U x y ↔ z ∈ U x y := by
      apply hs.eventually_all.mpr
      intro x _
      apply hs.eventually_all.mpr
      intro y _
      by_cases h : z ∈ U x y
      · filter_upwards [(hu x y).isOpen.mem_nhds h] with w hw
        exact iff_of_true hw h
      filter_upwards [(hu x y).isClosed.isOpen_compl.mem_nhds h] with w hw
      exact iff_of_false hw h
    filter_upwards [he] with w hw
    ext q
    exact ⟨fun ⟨x,hx,y,hy,he,h⟩ => ⟨x,hx,y,hy,he,(hw x hx y hy).mp h⟩,
      fun ⟨x,hx,y,hy,he,h⟩ => ⟨x,hx,y,hy,he,(hw x hx y hy).mpr h⟩⟩
  intro x y hx hy he
  have hm : (f x,f y) ∈ g x := ⟨x,hx,y,hy,rfl,ha x y⟩
  obtain ⟨a,_,b,_,hab,h⟩ := (show (f x,f y) ∈ g y from he ▸ hm)
  have h₁ := hf (congrArg Prod.fst hab)
  have h₂ := hf (congrArg Prod.snd hab)
  subst a b
  exact hb x y h


/-- 在环境空间上为公共边 Z 赋标签。T 可以同时含其他边的端点。 -/
theorem edge_labels {X : Type*} [MetricSpace X] [CompactSpace X] {L Z T : Set X}
    (hL : IsClosed L) (hZ : IsClosed Z) (hs : Z ⊆ L) (H : Line.Charts ↥L)
    (hf : T.Finite) (he : ∀ x ∈ T, x ∈ Z → x ∈ closure (L \ Z)) :
    ∃ g : X → Set (X × X),
      (∀ x ∈ Z, ∀ᶠ y in 𝓝[Z] x, g y = g x) ∧
      ∀ l, Set.ncard {x | x ∈ T ∧ x ∈ Z ∧ g x = l} ≤ 2 := by
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL.isCompact
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hZ.isCompact
  obtain ⟨f,hl,hc⟩ := clopen_marks (Subtype.val : ↥Z → X) Subtype.val_injective hf
  let g : X → Set (X × X) := fun x => if h : x ∈ Z then f ⟨x,h⟩ else ∅
  have hg (x : ↥Z) : g x.val = f x := by simp [g,x.property]
  refine ⟨g,?_,?_⟩
  · intro x hx
    rw [nhdsWithin_eq_map_subtypeVal hx,eventually_map]
    filter_upwards [hl ⟨x,hx⟩] with y hy
    exact (hg y).trans (hy.trans (hg ⟨x,hx⟩).symm)
  intro l
  let S := {x | x ∈ T ∧ x ∈ Z ∧ g x = l}
  change S.ncard ≤ 2
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]
    simp
  let u : ↥Z := ⟨x,hx.2.1⟩
  let C : Set ↥L := Set.inclusion hs '' connectedComponent u
  have hclosed : IsClosed C :=
    (isClosed_connectedComponent.isCompact.image (continuous_inclusion hs)).isClosed
  have hpre : IsPreconnected C :=
    isPreconnected_connectedComponent.image _ (continuous_inclusion hs).continuousOn
  have hb (w : ↥Z) (hw : w.val ∈ T) : Set.inclusion hs w ∈ closure Cᶜ := by
    apply closure_subtype.mpr
    apply closure_mono _ (he _ hw w.property)
    rintro y ⟨hy,hz⟩
    refine ⟨⟨y,hy⟩,?_,rfl⟩
    rintro ⟨v,_,hv⟩
    exact hz ((show v.val = y from congrArg Subtype.val hv) ▸ v.property)
  obtain ⟨a,b,h⟩ := two_ends H hclosed hpre (Set.inclusion hs u)
    ⟨u,mem_connectedComponent,rfl⟩ (hb u hx.1)
  have hsub : S ⊆ {a.val,b.val} := by
    intro y hy
    let w : ↥Z := ⟨y,hy.2.1⟩
    have hfw : f u = f w := by
      rw [← hg u,← hg w]
      exact hx.2.2.trans hy.2.2.symm
    have hm : w ∈ connectedComponent u := hc u w hx.1 hy.1 hfw
    rcases h (Set.inclusion hs w) ⟨w,hm,rfl⟩ (hb w hy.1) with ha|hb
    · exact Or.inl (congrArg Subtype.val ha)
    exact Or.inr (congrArg Subtype.val hb)
  apply (Set.ncard_le_ncard hsub).trans
  by_cases hne : a.val = b.val
  · simp [hne]
  exact (Set.ncard_pair hne).le

end Mosaic
end BKP.Intersection
