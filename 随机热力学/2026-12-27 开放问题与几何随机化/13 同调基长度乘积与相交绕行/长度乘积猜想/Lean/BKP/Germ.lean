module

public import BKP.Local
public import BKP.IntersectionFlat
public import BKP.Induced

/-!
# 一链的线性函数在坐标邻域的原函数

取值空间不带拓扑。对三角形边界为零的任意线性读数，在每个坐标圆盘上
都等于某个函数的端点差。证明不要求每条路径与某条缝有限横截。
-/

@[expose] public noncomputable section
namespace BKP.Germ
open Set Filter Function unitInterval Singular Intersection
open scoped Topology
variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module F₂ V]

/-- 以每个点作下标，取一张邻域和一个原函数。 -/
structure Atlas (E : ChainsMod F₂ X →ₗ[F₂] V) where
  U : X → Set X
  isOpen : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  val : X → X → V
  inc : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
    E (edge F₂ p.toContinuousMap) = val i y - val i x

namespace Atlas
variable {E : ChainsMod F₂ X →ₗ[F₂] V}

theorem shifts [LocallyPathConnectedSpace X] (P : Atlas E) (i j x : X)
    (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    ∀ᶠ y in 𝓝 x, P.val i y - P.val i x = P.val j y - P.val j x := by
  obtain ⟨U,⟨hu,hx,hp⟩,hs⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
    (inter_mem ((P.isOpen i).mem_nhds hi) ((P.isOpen j).mem_nhds hj))
  filter_upwards [hu.mem_nhds hx] with y hy
  let h := hp.joinedIn x hx y hy
  exact (P.inc i h.somePath (fun t => (hs (h.somePath_mem t)).1)).symm.trans
    (P.inc j h.somePath (fun t => (hs (h.somePath_mem t)).2))

end Atlas

theorem local_val (E : ChainsMod F₂ X →ₗ[F₂] V) (i : X) (U : Set X)
    (hi : i ∈ U) (hp : IsPathConnected U)
    (hz : ∀ p : Path i i, (∀ t, p t ∈ U) → loopClass F₂ p = 0) :
    ∃ f : X → V, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) →
      E (edge F₂ p.toContinuousMap) = f y - f x := by
  classical
  let j := fun x (hx : x ∈ U) => hp.joinedIn i hi x hx
  let v := fun x (hx : x ∈ U) => (j x hx).somePath
  refine ⟨fun x => if h : x ∈ U then E (edge F₂ (v x h).toContinuousMap) else 0,?_⟩
  intro x y p h
  have hx : x ∈ U := by simpa using h 0
  have hy : y ∈ U := by simpa using h 1
  simp only [dite_eq_left hx, dite_eq_left hy]
  let q := ((v x hx).trans p).trans (v y hy).symm
  have hs : range q ⊆ U := by
    unfold q
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr (j _ hx).somePath_mem)
      (range_subset_iff.mpr h)) (range_subset_iff.mpr (j _ hy).somePath_mem)
  have hq : edge F₂ q.toContinuousMap = 0 :=
    congrArg Subtype.val (hz _ (range_subset_iff.mp hs))
  unfold q at hq
  rw [Singular.join, Singular.join, Singular.reverse, ← sub_eq_add_neg, sub_eq_zero] at hq
  rw [← hq, map_add, add_sub_cancel_left]

def atlas {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [CompactSpace M]
    (E : ChainsMod F₂ M →ₗ[F₂] V) : Atlas E := by
  apply Classical.choice
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨r,hr,hn⟩ := local_null_ball F₂ (X := M)
  choose U hU hsub using fun x : M =>
    (isOpen_isPathConnected_basis x).mem_iff.mp (Metric.ball_mem_nhds x hr)
  choose f hf using fun i => local_val E i (U i) (hU i).2.1 (hU i).2.2
    (fun p hp => hn i p (fun t => hsub i (hp t)))
  exact ⟨⟨U,fun i => (hU i).1,fun i => (hU i).2.1,f,hf⟩⟩

/-- 局部端点差公式沿任意连续路径成立。 -/
theorem path_local (E : ChainsMod F₂ X →ₗ[F₂] V) (g : X → V)
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ W) →
      E (edge F₂ p.toContinuousMap) = g b - g a) {a b : X} (p : Path a b) :
    E (edge F₂ p.toContinuousMap) = g b - g a := by
  let P := fun (s t : I) => E (edge F₂ (p.subpath s t).toContinuousMap) = g (p t) - g (p s)
  have ht : IsTrans I P := by
    constructor
    intro u v w huv hvw
    unfold P at *
    rw [← split_path F₂ p u v w,map_add,huv,hvw]
    abel
  have hn (s : I) : ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    obtain ⟨U,hu,hh⟩ := h (p s)
    obtain ⟨l,r,hs,hw,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (p.continuous.continuousAt.preimage_mem_nhds hu)
    have hj (s t : I) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) : P s t := by
      apply hh
      apply range_subset_iff.mp
      rw [Path.range_subpath]
      exact image_subset_iff.mpr ((uIcc_subset_Icc hs ht).trans hsub)
    filter_upwards [hw] with t h'
    exact ⟨hj _ _ hs h', hj _ _ h' hs⟩
  have hf := PreconnectedSpace.induction₂' P hn ht 0 1
  unfold P at hf
  rw [Path.subpath_zero_one] at hf
  change E (edge F₂ p.toContinuousMap) = g (p 1) - g (p 0) at hf
  simpa only [p.source,p.target] using hf

theorem zero_on_cycles (E : ChainsMod F₂ X →ₗ[F₂] V) (g : X → V)
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ W) →
      E (edge F₂ p.toContinuousMap) = g b - g a) (u : H1 F₂ X) : E u.val = 0 := by
  let T := Finsupp.linearCombination F₂ g
  have he : E.comp (boundaries F₂ X).mkQ = T.comp (boundary F₂ X) := by
    apply Finsupp.lhom_ext
    intro p r
    let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
    have hq : E ((boundaries F₂ X).mkQ (generator F₂ p)) = g (p 1) - g (p 0) :=
      path_local E g h q
    rw [show Finsupp.single p r = r • generator F₂ p by simp [generator],
      map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,hq,boundary_generator]
    simp [T]
  obtain ⟨e,hz,he'⟩ := u.property
  rw [← he', ← LinearMap.comp_apply,he,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]

end BKP.Germ
