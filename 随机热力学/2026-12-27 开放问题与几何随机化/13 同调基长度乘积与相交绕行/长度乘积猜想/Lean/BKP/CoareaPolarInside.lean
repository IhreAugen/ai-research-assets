module

public import BKP.CoareaPolarSides

/-!
# 分离圈所围区域继承边界图

在同一个局部平直化图内，由基点指定的内侧或者与原单元相同，
或者等于原单元的外侧。反向只需反射法向坐标。
只对有限个拐角以外的点使用光滑图。
-/

@[expose] public noncomputable section

open Set Filter Function BKP.Intersection BKP.Singular BKP.Coarea.Motion BKP.Coarea.Contour
open MeasureTheory BKP.Tree BKP.Tree.Paired
open scoped Classical Topology

namespace BKP.Coarea.Nest

variable {X ι : Type*} [MetricSpace X] {C U D : Set X} {o x : X}

theorem halves (ho : IsOpen U) (B : HalfChart U x) (hx : x ∈ C)
    (he : ∀ᶠ y in 𝓝 x, y ∈ frontier U ↔ y ∈ C) :
    ∃ V ∈ 𝓝 x, (∀ y ∈ V, y ∈ C ↔ (B.e y).1 = 0) ∧
      ∀ a : F₂, IsConnected {y | y ∈ V ∧ y ∉ C ∧
        (if 0 < (B.e y).1 then (1:F₂) else 0) = a} ∧ V ⊆ B.e.source := by
  obtain ⟨W,hw,hw',hm⟩ := mem_nhds_iff.mp he
  let e := (B.e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)).restrOpen W hw'
  have ha : ∀ y ∈ e.source, y ∈ C ↔ (e y).2 = 0 :=
    fun _ hy ↦ (hw hy.2).symm.trans (B.boundary ho hy.1)
  obtain ⟨V,hv,hs,h⟩ := LocallyFlat.chart_split e ha x ⟨B.mem,hm⟩ hx _
    (e.open_source.mem_nhds ⟨B.mem,hm⟩)
  exact ⟨V,hv,fun y hy ↦ ha y (hs hy),fun a ↦ ⟨h a,fun _ hy ↦ (hs hy).1⟩⟩

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

theorem chooses (S : Sides C ι) (hc : IsClosed C) (hC : IsConnected C) (ho : o ∉ C)
    (hn : ¬ IsConnected Cᶜ) (hu : IsOpen U) (B : HalfChart U x) (hx : x ∈ C)
    (he : ∀ᶠ y in 𝓝 x, y ∈ frontier U ↔ y ∈ C) :
    inside C o =ᶠ[𝓝 x] U ∨ inside C o =ᶠ[𝓝 x] (closure U)ᶜ := by
  obtain ⟨V,hv,hs,h⟩ := halves hu B hx he
  let E := connectedComponentIn Cᶜ o
  let f (y : X) := if 0 < (B.e y).1 then (1:F₂) else 0
  let K (a : F₂) := {y | y ∈ V ∧ y ∉ C ∧ f y = a}
  have ho' : IsOpen E := hc.isOpen_compl.connectedComponentIn
  have hd : Disjoint (inside C o) E := disjoint_left.mpr fun _ hy ↦ hy.2
  have he' : x ∈ frontier (inside C o) := by rwa [frontier_inside S hc hC ho hn]
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff_nhds.mp he'.1 V hv
  obtain ⟨b,hb,hb'⟩ := mem_closure_iff_nhds.mp (full_closure S hc hC ho hx) V hv
  have hK (t) : K t ⊆ inside C o ∪ E :=
    fun y hy ↦ or_iff_not_imp_right.mpr fun h' ↦ ⟨hy.2.1,h'⟩
  have haK : K (f a) ⊆ inside C o := (h _).1.isPreconnected.subset_left_of_subset_union
    (inside_open hc o) ho' hd (hK _) ⟨a,⟨ha,ha'.1,rfl⟩,ha'⟩
  have hbK : K (f b) ⊆ E := (h _).1.isPreconnected.subset_right_of_subset_union
    (inside_open hc o) ho' hd (hK _) ⟨b,⟨hb,connectedComponentIn_subset _ _ hb',rfl⟩,hb'⟩
  have hab : f a ≠ f b := fun h' ↦
    disjoint_left.mp hd ha' (hbK ⟨ha,ha'.1,h'⟩)
  have hiff (y) (hy : y ∈ V) : y ∈ inside C o ↔ y ∉ C ∧ f y = f a := by
    refine ⟨fun hy' ↦ ⟨hy'.1,?_⟩,fun hy' ↦ haK ⟨hy,hy'⟩⟩
    by_contra he
    have h' := (show ∀ a b y : F₂, a ≠ b → y ≠ a → y = b by decide) _ _ _ hab he
    exact disjoint_left.mp hd hy' (hbK ⟨hy,hy'.1,h'⟩)
  by_cases h' : 0 < (B.e a).1
  · left
    filter_upwards [hv] with y hy
    rw [hiff _ hy,B.inside _ ((h 0).2 hy),hs _ hy]
    simp [f,h']
    exact fun h ↦ h.ne'
  right
  filter_upwards [hv] with y hy
  rw [hiff _ hy,B.outside ((h 0).2 hy),hs _ hy]
  simp [f,h']
  exact ⟨fun h ↦ lt_of_le_of_ne h.2 h.1,fun h ↦ ⟨h.ne,h.le⟩⟩


omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem half_transfer (h : Nonempty (HalfChart U x)) (he : D =ᶠ[𝓝 x] U) :
    Nonempty (HalfChart D x) := by
  obtain ⟨B⟩ := h
  apply HalfChart.of_eventually B.e B.mem B.zero
  filter_upwards [he,B.e.open_source.mem_nhds B.mem] with y hy hs
  exact hy.trans (B.inside _ hs)

variable [ChartedSpace Plane X]

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem side_transfer (h : Side U x) (he : D =ᶠ[𝓝 x] U) : Side D x := by
  obtain ⟨C,b,a,hx,hs,hz,h⟩ := h
  refine ⟨C,b,a,hx,hs,hz,?_⟩
  filter_upwards [he,h] with y hy he'
  exact hy.trans he'

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem side_other (h : Side U x) : Side (closure U)ᶜ x := by
  obtain ⟨C,b,a,hx,hs,hz,h⟩ := h
  let d := (signShift b a).prodCongr (Homeomorph.refl ℝ)
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp h
  let B : HalfChart U x :=
    ⟨(C.e.symm.transHomeomorph d).restrOpen V ho,⟨hx,hm⟩,hz,fun _ hy ↦ hv hy.2⟩
  have hn (u) : signShift (¬b) a u = -signShift b a u := by
    by_cases hb : b <;> simp [signShift,hb]
  refine ⟨C,¬b,a,hx,hs,by rw [hn,hz,neg_zero],?_⟩
  filter_upwards [B.e.open_source.mem_nhds B.mem] with y hy
  rw [hn,Left.neg_pos_iff]
  exact B.outside hy

theorem inside_tame (S : Sides C ι) (hc : IsClosed C) (hC : IsConnected C) (ho : o ∉ C)
    (hn : ¬ IsConnected Cᶜ) (H : Tame U) (hs : C ⊆ frontier U)
    (he : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ frontier U ↔ y ∈ C) :
    Tame (inside C o) := by
  refine ⟨inside_open hc _,?_,?_⟩
  · rw [frontier_inside S hc hC ho hn]
    intro x hx
    obtain ⟨B⟩ := H.half _ (hs hx)
    rcases chooses S hc hC ho hn H.opened B hx (he x hx) with h|h
    · exact half_transfer ⟨B⟩ h
    exact half_transfer B.opposite h
  rw [frontier_inside S hc hC ho hn]
  apply H.finite.subset
  intro x hx
  refine ⟨hs hx.1,fun hh ↦ hx.2 ?_⟩
  obtain ⟨B⟩ := hh.half
  rcases chooses S hc hC ho hn H.opened B hx.1 (he x hx.1) with h|h
  · exact side_transfer hh h
  exact side_transfer (side_other hh) h

end BKP.Coarea.Nest

namespace BKP.Coarea.Motion.Geometry

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] [PreconnectedSpace X]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X m}
  {Z : Construction T ν W F} (G : Geometry Z) {o : X}

/-- 这里返回开域和精确边界，内侧不一定朝向原单元。 -/
theorem domain_inside (ho : o ∈ F) (i : G.CircleIndex) (hn : ¬ IsConnected (G.traceOf i)ᶜ) :
    Tame (G.inside o i) ∧ frontier (G.inside o i) = G.traceOf i ∧ IsConnected (G.inside o i) := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  let S := (G.traceOf_flat i).sides (G.traceOf_closed i)
  have h := G.traceOf_closed i
  have h' := G.traceOf_connected i
  have hb : o ∉ G.traceOf i := fun hx ↦ G.avoids i.1 i.2 hx ho
  refine ⟨Nest.inside_tame S h h' hb hn (tame_of_piecewise (G.piecewise i.1))
    ((G.circles i.1).boundary i.2) (fun _ hx ↦ (G.circles i.1).near hx),
    Nest.frontier_inside S h h' hb hn,?_⟩
  obtain ⟨x,hx⟩ := Nest.nonempty_inside hb hn
  rw [inside,Nest.inside_component S h h' hb hx]
  exact isConnected_connectedComponentIn_iff.mpr hx.1

def oneBoundary (ho : o ∈ F) (i : G.CircleIndex) (hn : ¬ IsConnected (G.traceOf i)ᶜ) :
    Family (frontier (G.inside o i)) where
  Idx := Unit
  enum := inferInstance
  p := fun _ ↦ G.source i
  simple := fun _ ↦ (G.circles i.1).simple i.2
  separate := fun a b h ↦ (h (Subsingleton.elim a b)).elim
  cover := by rw [(G.domain_inside ho i hn).2.1,iUnion_const]; rfl

end BKP.Coarea.Motion.Geometry
