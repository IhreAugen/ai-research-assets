module

public import BKP.IntersectionSpan
public import BKP.IntersectionPair
public import BKP.Germ

/-!
# 引理 13 的边界核，开覆盖上的一般步骤

若闭子集 N 的外部与边界被不交开集覆盖，则 N 中被粘合消掉的同调类
由落在这些接缝邻域中的闭路生成。对任意这样的闭路都为零的线性泛函，
以局部原函数拼成全空间的一余循环。不使用相对同调长正合列。
-/

@[expose] public noncomputable section

namespace BKP.PaperSurface

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped NNReal Real
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

section Primitive
variable {X : Type*} [TopologicalSpace X]

/-- 同一个集合的不同道路分量可独立选取常数。 -/
theorem primitive_on (U : Set X) (E : ChainsMod F₂ X →ₗ[F₂] F₂)
    (hn : ∀ {x : X} (p : Path x x), (∀ t, p t ∈ U) → E (edge F₂ p.toContinuousMap) = 0) :
    ∃ g : X → F₂, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) →
      E (edge F₂ p.toContinuousMap) = g y - g x := by
  let src := fun (x : X) (h : x ∈ U) => (pathComponentIn_nonempty_iff.mpr h).some
  have hc (x : X) (h : x ∈ U) : JoinedIn U (src x h) x :=
    (show JoinedIn U x (src x h) from (pathComponentIn_nonempty_iff.mpr h).some_mem).symm
  let q := fun x h => (hc x h).somePath
  refine ⟨fun x => if h : x ∈ U then E (edge F₂ (q x h).toContinuousMap) else 0,?_⟩
  intro x y p hp
  have hx : x ∈ U := by simpa using hp 0
  have hy : y ∈ U := by simpa using hp 1
  simp only [dite_eq_left hx, dite_eq_left hy]
  have hs : src x hx = src y hy := by
    unfold src
    congr 1
    exact (pathComponentIn_congr (show y ∈ pathComponentIn U x from ⟨p,hp⟩)).symm
  let w := (q y hy).cast hs rfl
  have hm : range (((q x hx).trans p).trans w.symm) ⊆ U := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr (hc x hx).somePath_mem)
      (range_subset_iff.mpr hp)) (range_subset_iff.mpr (hc y hy).somePath_mem)
  have he := hn _ (range_subset_iff.mp hm)
  rw [Singular.join,Singular.join,Singular.reverse,map_add,map_add,map_neg,← sub_eq_add_neg,
    sub_eq_zero] at he
  exact eq_sub_of_add_eq' he

def inclusion (N : Set X) : C(↥N,X) := ⟨Subtype.val,continuous_subtypeVal⟩

variable [LocallyPathConnectedSpace X] {κ : Type*} {N : Set X}
  (U : κ → Set X)

/-- 在边界上至多有一张图。重叠发生在内点时，沿邻域路径计算差分。 -/
theorem extend_periods (E : ChainsMod F₂ ↥N →ₗ[F₂] F₂)
    (hn : ∀ i, ∀ {x : ↥N} (p : Path x x), (∀ t, (p t).val ∈ U i) →
      E (edge F₂ p.toContinuousMap) = 0)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hs : ∀ i j, i ≠ j → U i ∩ U j ⊆ interior N) :
    ∃ P : Potential X κ F₂, ∀ z : H1 F₂ ↥N,
      E z.val = P.functional (induced F₂ (inclusion N) z) := by
  choose g hg using fun i => primitive_on (Subtype.val ⁻¹' U i : Set ↥N) E (hn i)
  let v (i : κ) (x : X) := if h : x ∈ N then g i ⟨x,h⟩ else 0
  have ve (i : κ) (x : ↥N) : v i x.val = g i x := dite_eq_left x.property
  have shifts (i j : κ) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      ∀ᶠ y in 𝓝 x, v i y - v i x = v j y - v j x := by
    by_cases hij : i = j
    · subst j
      exact Eventually.of_forall (fun _ => rfl)
    obtain ⟨W,⟨hw,hx,hp⟩,hw'⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
      (inter_mem ((ho i).mem_nhds hi) ((ho j).mem_nhds hj))
    have hk : W ⊆ N := hw'.trans ((hs i j hij).trans interior_subset)
    filter_upwards [hw.mem_nhds hx] with y hy
    let h := hp.joinedIn x hx y hy
    let p : Path (⟨x,hk hx⟩ : ↥N) ⟨y,hk hy⟩ :=
      ⟨⟨fun t => ⟨h.somePath t,hk (h.somePath_mem t)⟩,h.somePath.continuous.subtype_mk _⟩,
        Subtype.ext h.somePath.source,Subtype.ext h.somePath.target⟩
    simp only [v,dite_eq_left (hk hx),dite_eq_left (hk hy)]
    exact (hg i p (fun t => (hw' (h.somePath_mem t)).1)).symm.trans
      (hg j p (fun t => (hw' (h.somePath_mem t)).2))
  let P : Potential X κ F₂ := ⟨U,ho,hc,v,shifts⟩
  refine ⟨P,fun z => sub_eq_zero.mp ?_⟩
  change (E - P.onChains.comp (pushChains F₂ (inclusion N))) z.val = 0
  refine Germ.zero_on_cycles _ (fun _ => 0) ?_ z
  intro x
  obtain ⟨i,hi⟩ := hc x.val
  refine ⟨Subtype.val ⁻¹' U i,continuous_subtypeVal.continuousAt.preimage_mem_nhds
    ((ho i).mem_nhds hi),?_⟩
  intro a b p hp
  rw [LinearMap.sub_apply,LinearMap.comp_apply,hg i _ hp,push_edge,P.eval_edge,
    Potential.integral,P.inc_chart _ isPreconnected_univ (i := i) (fun t _ => hp t)
    (mem_univ _) (mem_univ _)]
  change (g i b - g i a) - (v i (p 1).val - v i (p 0).val) = 0 - 0
  rw [p.target,p.source,ve,ve,sub_self,sub_self]

end Primitive

section Cover

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X] (N : Set X)

theorem interior_patch (x : ↥(interior N)) :
    ∃ W : Set X, IsOpen W ∧ W ⊆ interior N ∧ x.val ∈ W ∧
      ∀ {y : ↥N} (p : Path y y), (∀ t, (p t).val ∈ W) → loopClass F₂ p = 0 := by
  let _ : ChartedSpace Plane (↥(interior N)) :=
    TopologicalSpace.Opens.instChartedSpace (H := Plane)
      (⟨interior N,isOpen_interior⟩ : TopologicalSpace.Opens X)
  obtain ⟨V,hv,hz⟩ := Rectifiable.local_null x
  have hm : Subtype.val '' V ∈ 𝓝 x.val :=
    isOpen_interior.isOpenMap_subtypeVal.image_mem_nhds hv
  obtain ⟨W,hw,ho,hx⟩ := _root_.mem_nhds_iff.mp hm
  have hs : W ⊆ interior N := fun z h => by
    obtain ⟨v,_,rfl⟩ := hw h
    exact v.property
  refine ⟨W,ho,hs,hx,?_⟩
  intro y p hp
  have hy : y.val ∈ interior N := hs (by simpa using hp 0)
  let q : Path (⟨y.val,hy⟩ : ↥(interior N)) ⟨y.val,hy⟩ :=
    ⟨⟨fun t => ⟨(p t).val,hs (hp t)⟩,
      (continuous_subtypeVal.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (Subtype.val : ↥N → X) p.source),Subtype.ext (congrArg (Subtype.val : ↥N → X) p.target)⟩
  have hq : ∀ t, q t ∈ V := by
    intro t
    obtain ⟨v,hv',he⟩ := hw (hp t)
    exact (show v = q t from Subtype.ext he) ▸ hv'
  let k : C(↥(interior N),↥N) :=
    ⟨fun z => ⟨z.val,interior_subset z.property⟩,continuous_subtypeVal.subtype_mk _⟩
  have he := congrArg (induced F₂ k) (hz q hq)
  rw [induced_loop,map_zero] at he
  exact he

theorem ker_le {ι : Type*} (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hc : ∀ x ∉ interior N, ∃ i, x ∈ V i)
    (A : Submodule F₂ (H1 F₂ ↥N))
    (hv : ∀ i, ∀ {x : ↥N} (p : Path x x), (∀ t, (p t).val ∈ V i) → loopClass F₂ p ∈ A) :
    LinearMap.ker (induced F₂ (inclusion N)) ≤ A := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  choose W hw hw' hx hz using interior_patch N
  let U : ι ⊕ ↥(interior N) → Set X := Sum.elim V W
  have hu : ∀ i, IsOpen (U i) := Sum.rec ho hw
  have hcov : ∀ x, ∃ i, x ∈ U i := by
    intro x
    by_cases h : x ∈ interior N
    · exact ⟨.inr ⟨x,h⟩,hx ⟨x,h⟩⟩
    obtain ⟨i,hi⟩ := hc x h
    exact ⟨.inl i,hi⟩
  have hint : ∀ i j, i ≠ j → U i ∩ U j ⊆ interior N := by
    rintro (i|i) (j|j) h
    · exact fun _ hy => (disjoint_left.mp (hd i j (fun he => h (congrArg Sum.inl he)))
        hy.1 hy.2).elim
    · exact inter_subset_right.trans (hw' j)
    · exact inter_subset_left.trans (hw' i)
    · exact inter_subset_left.trans (hw' i)
  intro z hker
  by_contra hn
  obtain ⟨L,hL,hA⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨E,hE⟩ := LinearMap.exists_extend L
  have he : ∀ i, ∀ {x : ↥N} (p : Path x x), (∀ t, (p t).val ∈ U i) →
      E (edge F₂ p.toContinuousMap) = 0 := by
    rintro (i|i) x p hp
    · have hf := LinearMap.mem_ker.mp (hA (hv i p hp))
      rw [← hE] at hf
      exact hf
    exact (congrArg E (congrArg Subtype.val (hz i p hp))).trans (map_zero _)
  obtain ⟨P,hP⟩ := extend_periods U E he hu hcov hint
  apply hL
  rw [← hE]
  exact (hP z).trans (by rw [LinearMap.mem_ker.mp hker,map_zero])

end Cover

end BKP.PaperSurface
