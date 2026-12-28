module

public import BKP.IntersectionTwoPrimitive

/-!
# 将一维同调通过公共边关系模分解

先将 Germ 的局部端点差引理推广到整数系数，再取原一链商模上的恒等映射。
沿边重建后多出的端点项在循环上严格抵消，无需先将整个同调假定为自由模。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter Function unitInterval Singular
open scoped Topology

open scoped Classical

namespace Mosaic

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V]

/-- 以每个点作下标，取一张邻域和一个原函数。 -/
structure Atlas (E : ChainsMod ℤ X →ₗ[ℤ] V) where
  U : X → Set X
  isOpen : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  val : X → X → V
  inc : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
    E (edge ℤ p.toContinuousMap) = val i y - val i x

namespace Atlas
variable {E : ChainsMod ℤ X →ₗ[ℤ] V}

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

theorem local_val (E : ChainsMod ℤ X →ₗ[ℤ] V) (i : X) (U : Set X)
    (hi : i ∈ U) (hp : IsPathConnected U)
    (hz : ∀ p : Path i i, (∀ t, p t ∈ U) → loopClass ℤ p = 0) :
    ∃ f : X → V, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) →
      E (edge ℤ p.toContinuousMap) = f y - f x := by
  classical
  let j := fun x (hx : x ∈ U) => hp.joinedIn i hi x hx
  let v := fun x (hx : x ∈ U) => (j x hx).somePath
  refine ⟨fun x => if h : x ∈ U then E (edge ℤ (v x h).toContinuousMap) else 0,?_⟩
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
  have hq : edge ℤ q.toContinuousMap = 0 :=
    congrArg Subtype.val (hz _ (range_subset_iff.mp hs))
  unfold q at hq
  rw [Singular.join, Singular.join, Singular.reverse, ← sub_eq_add_neg, sub_eq_zero] at hq
  rw [← hq, map_add, add_sub_cancel_left]

def atlas {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [CompactSpace M]
    (E : ChainsMod ℤ M →ₗ[ℤ] V) : Atlas E := by
  apply Classical.choice
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨r,hr,hn⟩ := local_null_ball ℤ (X := M)
  choose U hU hsub using fun x : M =>
    (isOpen_isPathConnected_basis x).mem_iff.mp (Metric.ball_mem_nhds x hr)
  choose f hf using fun i => local_val E i (U i) (hU i).2.1 (hU i).2.2
    (fun p hp => hn i p (fun t => hsub i (hp t)))
  exact ⟨⟨U,fun i => (hU i).1,fun i => (hU i).2.1,f,hf⟩⟩

/-- 局部端点差公式沿任意连续路径成立。 -/
theorem path_local (E : ChainsMod ℤ X →ₗ[ℤ] V) (g : X → V)
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ W) →
      E (edge ℤ p.toContinuousMap) = g b - g a) {a b : X} (p : Path a b) :
    E (edge ℤ p.toContinuousMap) = g b - g a := by
  let P := fun (s t : I) => E (edge ℤ (p.subpath s t).toContinuousMap) = g (p t) - g (p s)
  have ht : IsTrans I P := by
    constructor
    intro u v w huv hvw
    unfold P at *
    rw [← split_path ℤ p u v w,map_add,huv,hvw]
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
  change E (edge ℤ p.toContinuousMap) = g (p 1) - g (p 0) at hf
  simpa only [p.source,p.target] using hf

theorem zero_on_cycles (E : ChainsMod ℤ X →ₗ[ℤ] V) (g : X → V)
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ W) →
      E (edge ℤ p.toContinuousMap) = g b - g a) (u : H1 ℤ X) : E u.val = 0 := by
  let T := Finsupp.linearCombination ℤ g
  have he : E.comp (boundaries ℤ X).mkQ = T.comp (boundary ℤ X) := by
    apply Finsupp.lhom_ext
    intro p r
    let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
    have hq : E ((boundaries ℤ X).mkQ (generator ℤ p)) = g (p 1) - g (p 0) :=
      path_local E g h q
    rw [show Finsupp.single p r = r • generator ℤ p by simp [generator],
      map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,hq,boundary_generator]
    simp [T]
  obtain ⟨e,hz,he'⟩ := u.property
  rw [← he', ← LinearMap.comp_apply,he,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]


variable {ι Λ : Type*} [Fintype ι] [LinearOrder ι]
  [LocallyPathConnectedSpace X]
  {E : ChainsMod ℤ X →ₗ[ℤ] V} (P : Atlas E) (D : Patches X ι Λ)
  (c : ι → X) (hsub : ∀ i, D.K i ⊆ P.U (c i))

include hsub in
theorem coherent : D.Coherent (fun i => P.val (c i)) := by
  intro i j x hi hj
  filter_upwards [P.shifts (c i) (c j) x (hsub i hi) (hsub j hj)] with y he
  apply sub_eq_zero.mp
  rw [show P.val (c i) y - P.val (c j) y - (P.val (c i) x - P.val (c j) x) =
    (P.val (c i) y - P.val (c i) x) - (P.val (c j) y - P.val (c j) x) by abel,he,sub_self]

include hsub in
theorem factor (z : H1 ℤ X) :
    D.restore _ (D.along (fun i => P.val (c i)) (coherent P D c hsub) z.val) = E z.val := by
  let g := fun i => P.val (c i)
  let H := coherent P D c hsub
  let F := E - (D.restore g).comp (D.along g H)
  apply (sub_eq_zero.mp (show F z.val = 0 from ?_)).symm
  apply zero_on_cycles F (D.centerValue g) _ z
  intro x
  let i := D.pick x
  have hx := (P.isOpen (c i)).mem_nhds (hsub i (D.picked x))
  have hw := isOpen_interior.mem_nhds (D.in_W g H x)
  refine ⟨_, inter_mem hx hw, ?_⟩
  intro a b p hp
  rw [LinearMap.sub_apply,LinearMap.comp_apply,
    D.recover_edge g H p (x := x) (fun t => (hp t).2),
    P.inc (c i) p (fun t => (hp t).1)]
  exact sub_sub_cancel _ _

/-- 一旦取得这种从属闭覆盖，奇异一维同调的挠子群就被二消去。
证明直接使用原始整数一链，无需定向。 -/
theorem torsion_twice (A : Atlas (LinearMap.id : ChainsMod ℤ X →ₗ[ℤ] ChainsMod ℤ X))
    (hA : ∀ i, D.K i ⊆ A.U (c i))
    {z : H1 ℤ X} {n : ℤ} (hn : n ≠ 0) (hz : n • z = 0) : (2:ℤ) • z = 0 := by
  let g := fun i => A.val (c i)
  let L := D.along g (coherent A D c hA)
  have hL : n • L z.val = 0 := by
    rw [← map_smul]
    exact (congrArg L (congrArg Subtype.val hz)).trans (map_zero L)
  have ht : (2:ℤ) • L z.val = 0 := (D.signed g).quotient hn hL
  have he : D.restore g (L z.val) = z.val := factor A D c hA z
  apply Subtype.ext
  change (2:ℤ) • z.val = 0
  rw [← he,← map_smul,ht,map_zero]

end Mosaic
end BKP.Intersection
