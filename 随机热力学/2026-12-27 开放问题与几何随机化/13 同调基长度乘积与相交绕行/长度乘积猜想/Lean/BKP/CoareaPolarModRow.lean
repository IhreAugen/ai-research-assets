module

public import BKP.CoareaPolarInside

/-!
# 由单个分离圈读出的极点行

同一个单元的各个边界圈独立选择外侧基点。各内侧指示函数之和
与原单元的指示函数在边界之外只差一个模二常数。常数在任意两极
之间相减时消失。这一证明只读集合隶属，未假设缝的同调类独立。
-/

@[expose] public noncomputable section

open Set Filter Function BKP.Intersection BKP.Singular BKP.Coarea.Motion BKP.Coarea.Contour
open MeasureTheory BKP.Tree BKP.Tree.Paired BKP.Lattice
open scoped Classical Topology

namespace BKP.Coarea.Nest

variable {X ι : Type*} [TopologicalSpace X] {U : Set X} {x y : X}

theorem off_frontier (ho : IsOpen U) (hx : x ∉ frontier U) :
    ∀ᶠ z in 𝓝 x, bit U z = bit U x := by
  by_cases h : x ∈ U
  · filter_upwards [ho.mem_nhds h] with z hz
    simp [bit,h,hz]
  have he : x ∉ closure U := fun hc ↦ hx (by rw [ho.frontier_eq]; exact ⟨hc,h⟩)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with z hz
  simp [bit,h,show z ∉ U from fun h' ↦ hz (subset_closure h')]

theorem point_off (ho : IsOpen U) (x : X) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ z ∈ V, z ∉ frontier U := by
  by_cases h : x ∈ closure U
  · obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp h V hv
    exact ⟨z,hz,by rw [ho.frontier_eq]; exact fun he ↦ he.2 hz'⟩
  exact ⟨x,mem_of_mem_nhds hv,fun hx ↦ h hx.1⟩

theorem constant_off [PreconnectedSpace X] (ho : IsOpen U) {g : X → F₂}
    (h : ∀ x, ∃ a, ∀ᶠ y in 𝓝 x, y ∉ frontier U → g y = a)
    (hx : x ∉ frontier U) (hy : y ∉ frontier U) : g x = g y := by
  choose a ha using h
  have he : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V,hv,ho',hm⟩ := mem_nhds_iff.mp (ha x)
    filter_upwards [ho'.mem_nhds hm] with y hy
    obtain ⟨z,⟨hz,hz'⟩,ho''⟩ := point_off ho y (inter_mem (ha y) (ho'.mem_nhds hy))
    exact (hz ho'').symm.trans (hv hz' ho'')
  exact ((ha x).self_of_nhds hx).trans
    ((he.apply_eq_of_preconnectedSpace x y).trans ((ha y).self_of_nhds hy).symm)

theorem correction (ho : IsOpen U) {D : Set X}
    (h : D =ᶠ[𝓝 x] U ∨ D =ᶠ[𝓝 x] (closure U)ᶜ) :
    ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ frontier U → (bit D y : F₂) - bit U y = a := by
  rcases h with h|h
  · refine ⟨0,?_⟩
    filter_upwards [h] with y hy _
    simp [bit,hy]
  refine ⟨1,?_⟩
  filter_upwards [h] with y hy he
  by_cases hm : y ∈ U
  · have hn := mt hy.mp (show y ∉ (closure U)ᶜ from fun hz ↦ hz (subset_closure hm))
    simp [bit,hn,hm,ZMod.neg_eq_self_mod_two]
  have hd := hy.mpr (show y ∉ closure U from fun hz ↦
    he (by rw [ho.frontier_eq]; exact ⟨hz,hm⟩))
  simp [bit,hd,hm]

variable [Fintype ι] [PreconnectedSpace X]

theorem parity_sum (ho : IsOpen U) (D : ι → Set X) (hd : ∀ i, IsOpen (D i))
    (hg : ∀ i, frontier (D i) ⊆ frontier U)
    (h : ∀ x ∈ frontier U, ∃ i, (∀ j, j ≠ i → x ∉ frontier (D j)) ∧
      (D i =ᶠ[𝓝 x] U ∨ D i =ᶠ[𝓝 x] (closure U)ᶜ))
    (hx : x ∉ frontier U) (hy : y ∉ frontier U) :
    (∑ i, (bit (D i) x : F₂)) - bit U x = (∑ i, (bit (D i) y : F₂)) - bit U y := by
  apply constant_off ho (g := fun z ↦ (∑ i, (bit (D i) z : F₂)) - bit U z) _ hx hy
  intro z
  by_cases hz : z ∈ frontier U
  · obtain ⟨i,hi,hh⟩ := h z hz
    obtain ⟨a,ha⟩ := correction ho hh
    let T := Finset.univ.erase i
    have hf : ∀ᶠ w in 𝓝 z, ∀ j ∈ T, bit (D j) w = bit (D j) z :=
      (eventually_all_finset T).mpr (fun j hj ↦ off_frontier (hd j) (hi j (Finset.mem_erase.mp hj).1))
    refine ⟨(∑ j ∈ T, (bit (D j) z : F₂)) + a,?_⟩
    filter_upwards [ha,hf] with w hw he hn
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_assoc,hw hn]
    exact congrArg (· + a) (Finset.sum_congr rfl fun j hj ↦ congrArg Int.cast (he j hj))
  have hf : ∀ᶠ w in 𝓝 z, ∀ i, bit (D i) w = bit (D i) z :=
    eventually_all.mpr fun i ↦ off_frontier (hd i) (fun h ↦ hz (hg i h))
  refine ⟨(∑ i, (bit (D i) z : F₂)) - bit U z,?_⟩
  filter_upwards [hf,off_frontier ho hz] with w hw he _
  simp only [hw,he]

end BKP.Coarea.Nest

namespace BKP.Coarea.Motion.Geometry

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] [PreconnectedSpace X]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X m}
  {Z : Construction T ν W F} (G : Geometry Z) {o : X}

/-- 每一行的全部分量按内侧选取的极点差之和，即原边的割行。 -/
theorem inside_rows (ho : o ∈ F) (p n : Fin k → Fin m) (e : Branch Z.a T.J)
    (hn : ∀ i, ¬ IsConnected (G.traceOf ⟨e,i⟩)ᶜ) :
    (∑ i, seamCode (G.inside o ⟨e,i⟩) (T.p ∘ p) (T.p ∘ n)) = dualRow p n (.inl e) := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  let U := Z.domain (depth e) (below e)
  let D := fun i ↦ G.inside o ⟨e,i⟩
  have hu : IsOpen U := (G.piecewise e).opened
  have he (i) : frontier (D i) = G.traceOf ⟨e,i⟩ :=
    (G.domain_inside ho _ (hn i)).2.1
  have hd (i) : IsOpen (D i) := (G.domain_inside ho _ (hn i)).1.opened
  have hg (i) : frontier (D i) ⊆ frontier U := by
    rw [he]
    exact (G.circles e).boundary i
  have h (x) (hx : x ∈ frontier U) : ∃ i, (∀ j, j ≠ i → x ∉ frontier (D j)) ∧
      (D i =ᶠ[𝓝 x] U ∨ D i =ᶠ[𝓝 x] (closure U)ᶜ) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((G.circles e).exact_union.subset hx)
    refine ⟨i,?_,?_⟩
    · intro j hj
      rw [he]
      exact fun hz ↦ disjoint_left.mp ((G.circles e).separate hj) hz hi
    obtain ⟨B⟩ := (G.piecewise e).half hx
    exact Nest.chooses ((G.traceOf_flat ⟨e,i⟩).sides (G.traceOf_closed _))
      (G.traceOf_closed _) (G.traceOf_connected _) (fun h ↦ G.avoids _ _ h ho)
      (hn i) hu B hi ((G.circles e).near hi)
  have away (i) : T.p i ∉ frontier U :=
    Z.avoids_forbidden (depth_le e) (below_mem e)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  rw [dualRow_domain Z]
  funext j
  have hsum := Nest.parity_sum hu D hd hg h (away (p j)) (away (n j))
  simp only [Finset.sum_apply,seamCode,Int.cast_sub,Finset.sum_sub_distrib,comp_apply]
  change (∑ i, (bit (D i) (T.p (p j)) : F₂)) - ∑ i, (bit (D i) (T.p (n j)) : F₂) =
    (bit U (T.p (p j)) : F₂) - bit U (T.p (n j))
  linear_combination hsum

end BKP.Coarea.Motion.Geometry
