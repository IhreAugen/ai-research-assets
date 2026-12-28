module

public import BKP.CoareaPolarSeparate

/-!
# 单个分离圈的两侧

任一补集分量在曲线上具有相对闭的接触集。
局部两侧各连通且在每个轴点都可达，使接触集也是相对开的。
因此每个补集分量的闭包都含有整条曲线，分量数至多为二。
-/

@[expose] public noncomputable section

open Set Filter Function BKP.Intersection BKP.Singular
open scoped Classical Topology

namespace BKP.Coarea.Nest

variable {X ι : Type*} [TopologicalSpace X] {C : Set X} {o x : X}

theorem touches_near (S : Sides C ι) (hx : x ∈ C)
    (ht : x ∈ closure (connectedComponentIn Cᶜ o)) :
    ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ closure (connectedComponentIn Cᶜ o) := by
  obtain ⟨i,hi⟩ := S.cover x
  obtain ⟨V,hv,hs,h⟩ := S.split i x hi hx _ ((S.isOpen i).mem_nhds hi)
  obtain ⟨z,hz,he⟩ := mem_closure_iff_nhds.mp ht _ hv
  have hm : {y | y ∈ V ∧ y ∉ C ∧ S.side i y = S.side i z} ⊆ connectedComponentIn Cᶜ o := by
    rw [connectedComponentIn_eq he]
    exact (h _).isPreconnected.subset_connectedComponentIn
      ⟨hz,connectedComponentIn_subset _ _ he,rfl⟩ (fun _ hy ↦ hy.2.1)
  filter_upwards [interior_mem_nhds.mpr hv] with y hy hy'
  rw [mem_closure_iff_nhds]
  intro W hw
  obtain ⟨w,⟨hw',hv'⟩,hc,hs'⟩ := S.nearby (hs (interior_subset hy)) hy' (S.side i z)
    (inter_mem hw (mem_interior_iff_mem_nhds.mp hy))
  exact ⟨w,hw',hm ⟨hv',hc,hs'⟩⟩

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

theorem full_closure (S : Sides C ι) (hc : IsClosed C) (hC : IsConnected C) (ho : o ∉ C) :
    C ⊆ closure (connectedComponentIn Cᶜ o) := by
  let K := closure (connectedComponentIn Cᶜ o)
  let D := (Subtype.val : C → X) ⁻¹' K
  let _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC.isPreconnected
  have hd : IsClopen D := by
    refine ⟨isClosed_closure.preimage continuous_subtypeVal, isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    filter_upwards [continuous_subtypeVal.continuousAt.eventually
      (touches_near S x.property hx)] with y hy
    exact hy y.property
  obtain ⟨y,hy,hy'⟩ := touches hc hC.nonempty ho
  have he := hd.eq_univ ⟨⟨y,hy'⟩,hy⟩
  exact fun x hx ↦ show (⟨x,hx⟩ : C) ∈ D by rw [he]; trivial

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem nonempty_inside (ho : o ∉ C) (hn : ¬ IsConnected Cᶜ) :
    (inside C o).Nonempty := by
  by_contra h
  have he : Cᶜ = connectedComponentIn Cᶜ o := Subset.antisymm
    (fun x hx ↦ by_contra (fun hh ↦ h ⟨x,hx,hh⟩)) (connectedComponentIn_subset _ _)
  exact hn (he.symm ▸ isConnected_connectedComponentIn_iff.mpr ho)

theorem frontier_inside (S : Sides C ι) (hc : IsClosed C) (hC : IsConnected C)
    (ho : o ∉ C) (hn : ¬ IsConnected Cᶜ) : frontier (inside C o) = C := by
  rw [(inside_open hc o).frontier_eq]
  obtain ⟨y,hy⟩ := nonempty_inside ho hn
  ext x
  constructor
  · intro hx
    by_contra he
    have hh : x ∈ connectedComponentIn Cᶜ o := by_contra (fun h ↦ hx.2 ⟨he,h⟩)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx.1 _ hc.isOpen_compl.connectedComponentIn hh
    exact hz'.2 hz
  intro hx
  refine ⟨?_,fun h ↦ h.1 hx⟩
  exact closure_mono (show connectedComponentIn Cᶜ y ⊆ inside C o from
    fun _ h ↦ ⟨connectedComponentIn_subset _ _ h,fun h' ↦
      disjoint_left.mp (component_disjoint hy) h' h⟩) (full_closure S hc hC hy.1 hx)


/-- 分离时，另一侧恰是一个分量。三个不同分量会在同一轴点附近占据
三个不同的局部侧标记，这与标记取值于二元域矛盾。 -/
theorem inside_component (S : Sides C ι) (hc : IsClosed C) (hC : IsConnected C)
    (ho : o ∉ C) (hx : x ∈ inside C o) :
    inside C o = connectedComponentIn Cᶜ x := by
  refine Subset.antisymm ?_ (fun _ h ↦ ⟨connectedComponentIn_subset _ _ h,fun h' ↦
    disjoint_left.mp (component_disjoint hx) h' h⟩)
  intro y hy
  obtain ⟨z,hz⟩ := hC.nonempty
  obtain ⟨i,hi⟩ := S.cover z
  obtain ⟨V,hv,_,h⟩ := S.split i z hi hz _ univ_mem
  have pick (w : X) (hw : w ∉ C) :
      ∃ a, {t | t ∈ V ∧ t ∉ C ∧ S.side i t = a} ⊆ connectedComponentIn Cᶜ w := by
    obtain ⟨t,ht,he⟩ := mem_closure_iff_nhds.mp (full_closure S hc hC hw hz) _ hv
    rw [connectedComponentIn_eq he]
    exact ⟨S.side i t,(h _).isPreconnected.subset_connectedComponentIn
      ⟨ht,connectedComponentIn_subset _ _ he,rfl⟩ (fun _ hu ↦ hu.2.1)⟩
  obtain ⟨a,ha⟩ := pick o ho
  obtain ⟨b,hb⟩ := pick x hx.1
  obtain ⟨c,hc⟩ := pick y hy.1
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨u,hu⟩ := (h a).nonempty
    exact disjoint_left.mp (component_disjoint hx) (ha hu) (hb hu)
  have hac : a ≠ c := by
    rintro rfl
    obtain ⟨u,hu⟩ := (h a).nonempty
    exact disjoint_left.mp (component_disjoint hy) (ha hu) (hc hu)
  have hbc : b = c := (show ∀ a b c : F₂, a ≠ b → a ≠ c → b = c by decide) a b c hab hac
  subst c
  obtain ⟨u,hu⟩ := (h b).nonempty
  rw [connectedComponentIn_eq (hb hu),← connectedComponentIn_eq (hc hu)]
  exact mem_connectedComponentIn hy.1

end BKP.Coarea.Nest
