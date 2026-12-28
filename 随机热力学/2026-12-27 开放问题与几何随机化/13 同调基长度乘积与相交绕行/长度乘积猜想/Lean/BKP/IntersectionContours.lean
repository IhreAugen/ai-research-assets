module

public import BKP.IntersectionPolarity
public import BKP.TubeWidth
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# 零集的圆分解和双向交点计数

零集不需要是一条全局实函数的水平。它在每个点的一张图内等于正则水平，
故由紧一维流形的圆分解得到有限条互不相交的简单闭路。在每个命中点，
测试圈穿过水平，反过来水平分支也从测试圈的一侧到达另一侧。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle MeasureTheory
open scoped Topology

open scoped Bundle ContDiff

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M ι κ : Type*} [MetricSpace M]


/-- 紧集的简单圆分解；参数允许任意连续速度。 -/
structure Contours (K : Set M) where
  n : ℕ
  base : Fin n → M
  p : ∀ i, Path (base i) (base i)
  simple : ∀ i, Set.InjOn (p i) (Iio 1)
  apart : Pairwise fun i j => Disjoint (Set.range (p i)) (Set.range (p j))
  cover : K = ⋃ i, Set.range (p i)

namespace Contours

variable {K : Set M} (D : Contours K)

theorem of_charts (h : Line.Charts K) (hk : IsCompact K) : Nonempty (Contours K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨n,x,p,hi,hd,he⟩ := h.circles
  let q (j : Fin n) := (p j).map continuous_subtypeVal
  refine ⟨⟨n,fun i => (x i).val,q,?_,?_,?_⟩⟩
  · exact fun i _ ha _ hb he' => hi i ha hb (Subtype.ext he')
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨u,hu⟩
    exact disjoint_left.mp (hd hij) (mem_range_self s) ⟨u,Subtype.ext hu⟩
  ext y
  rw [mem_iUnion]
  constructor
  · intro hy
    obtain ⟨i,s,hs⟩ := he ⟨y,hy⟩
    exact ⟨i,s,congrArg Subtype.val hs⟩
  rintro ⟨i,s,rfl⟩
  exact (p i s).property

theorem subset (i : Fin D.n) : Set.range (D.p i) ⊆ K := by
  exact (subset_iUnion (fun j => Set.range (D.p j)) i).trans D.cover.symm.subset

theorem near {i : Fin D.n} {y : M} (hy : y ∈ Set.range (D.p i)) :
    ∀ᶠ z in 𝓝 y, z ∈ K → z ∈ Set.range (D.p i) := by
  have h : ∀ᶠ z in 𝓝 y, ∀ j, z ∈ Set.range (D.p j) → j = i := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ _ => hj
    have ho := (isCompact_range (D.p j).continuous).isClosed.isOpen_compl
    have hn : y ∈ (Set.range (D.p j))ᶜ := fun h => Set.disjoint_left.mp (D.apart hj) h hy
    filter_upwards [ho.mem_nhds hn] with z hz h'
    exact (hz h').elim
  filter_upwards [h] with z hz hzt
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.subset hzt)
  exact hz j hj ▸ hj

def cls : H1 F₂ M := ∑ i, loopClass F₂ (D.p i)

/-- 每个交点只属于一条分支，故可直接相加。 -/
theorem parity {C : Set M} (S : Sides C ι) (hc : IsClosed C) (hf : (C ∩ K).Finite)
    (ht : ∀ i t, t < 1 → D.p i t ∈ C → S.Crosses (D.p i) t) :
    S.parity D.cls = (C ∩ K).ncard := by
  let s := fun i => C ∩ Set.range (D.p i)
  have hu : C ∩ K = ⋃ i, s i := by
    exact (congrArg (C ∩ ·) D.cover).trans (inter_iUnion _ _)
  have hs (i) : (s i).Finite := hf.subset (inter_subset_inter_right _ (D.subset i))
  have hd : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro i j h
    exact (D.apart h).mono inter_subset_right inter_subset_right
  rw [cls,map_sum,hu,Set.ncard_iUnion_of_finite hs hd,finsum_eq_sum_of_fintype,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => S.parity_image _ hc (D.simple i) (ht i))

end Contours

variable [ChartedSpace Plane M] {A : Potential M ι F₂}

namespace Potential.Signed
variable {s : A.Signed} {c : ClosedGeodesic M}

theorem extend_local {i : ι} {x : M} (hx : x ∈ A.U i) (s : A.Signed) :
    ∃ g : M → ℝ, Continuous g ∧ g =ᶠ[𝓝 x] s.f i := by
  obtain ⟨K,hx,hc,hK⟩ := exists_mem_nhds_isClosed_subset ((A.isOpen i).mem_nhds hx)
  have h : ContinuousOn (s.f i) K :=
    fun y hy => (s.smooth i y (hK hy)).continuousAt.continuousWithinAt
  let f : C(K,ℝ) := ⟨K.domRestrict (s.f i),continuousOn_iff_continuous_domRestrict.mp h⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hc
  refine ⟨g,g.continuous,?_⟩
  filter_upwards [hx] with y hy
  exact DFunLike.congr_fun hg ⟨y,hy⟩

/-- 在正则交点附近，存在一个真正的全局连续函数，其局部零集由截面给出，
而且测试圈在此点处穿过它的零水平。 -/
theorem Marked.straddles (h : s.Marked c) {x : M}
    (hx : x ∈ Set.range c.path) (hz : x ∈ s.zeros) :
    ∃ g : M → ℝ, Continuous g ∧ Sides.Straddles (Set.range c.path) g 0 x ∧
      ∀ᶠ y in 𝓝 x, g y = 0 → y ∈ s.zeros := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨i,hi,d,hne,hd⟩ := h.regular v hz
  obtain ⟨g,hg,he⟩ := s.extend_local hi
  have hz' : g (c.path v) = 0 := he.self_of_nhds.trans (hz i hi)
  have hv : Ball.trace c g v = 0 := (Ball.trace_coe _ _ _).trans hz'
  have he' : Ball.trace c g =ᶠ[𝓝 (v:ℝ)] Ball.trace c (s.f i) := by
    have ht := ((Pair.circle_continuous c).comp (AddCircle.continuous_mk' 1)).continuousAt
      (x := (v:ℝ)) |>.tendsto
    rw [← Pair.circle_eq c v] at he
    exact he.comp_tendsto ht
  have hd := hd.congr_of_eventuallyEq he'
  refine ⟨g,hg,?_,?_⟩
  · intro W hw
    have hw' : ∀ᶠ u : ℝ in 𝓝 (v:ℝ), Pair.circle c (u : AddCircle (1:ℝ)) ∈ W := by
      apply ((Pair.circle_continuous c).comp (AddCircle.continuous_mk' 1)).continuousAt
      rw [← Pair.circle_eq] at hw
      exact hw
    constructor
    · by_contra hn
      apply hne
      apply IsLocalMin.hasDerivAt_eq_zero _ hd
      filter_upwards [hw'] with u hu
      rw [hv]
      exact le_of_not_gt fun h => hn ⟨_, hu, Pair.circle_mem _ _, h⟩
    · by_contra hn
      apply hne
      apply IsLocalMax.hasDerivAt_eq_zero _ hd
      filter_upwards [hw'] with u hu
      rw [hv]
      exact le_of_not_gt fun h => hn ⟨_, hu, Pair.circle_mem _ _, h⟩
  filter_upwards [he,(A.isOpen i).mem_nhds hi] with y hy hy' hyz
  exact (s.mem_zeros hy').mpr (hy.symm.trans hyz)

theorem Marked.crosses (h : s.Marked c) (D : Contours s.zeros) (S : Sides (Set.range c.path) κ)
    (i : Fin D.n) (t : I) (ht : t < 1) (hx : D.p i t ∈ Set.range c.path) :
    S.Crosses (D.p i) t := by
  have hf := h.finite.subset (inter_subset_inter_right _ (D.subset i))
  obtain ⟨g,hg,hs,hz⟩ := h.straddles hx (D.subset i ⟨t,rfl⟩)
  refine S.crosses_of_straddles _ hg (D.simple i)
    (Sides.finite_preimage _ (D.simple i) hf) ht hx hs ?_
  filter_upwards [hz,D.near (i := i) ⟨t,rfl⟩] with y hy hy' he
  exact hy' (hy he)

theorem Marked.eval (h : s.Marked c) (D : Contours s.zeros) (S : Sides (Set.range c.path) κ)
    (hc : Set.InjOn c.path (Iio 1)) :
    S.parity D.cls = A.functional (Pair.Cls c) := by
  rw [h.count hc]
  exact D.parity S (isCompact_range c.path.continuous).isClosed h.finite (h.crosses D S)

end Potential.Signed

namespace Potential.Signed
variable {s : A.Signed}

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- 在截面正则零点取子浸没坐标，并把竖直线段截在这一张标架内。
不要求截面能在整个曲面上写成单一标量函数。 -/
theorem zero_charts [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
    (h : ∀ x ∈ s.zeros, ∃ i, x ∈ A.U i ∧ mvfderiv J (s.f i) x ≠ 0) :
    Line.Charts s.zeros := by
  intro x
  obtain ⟨i,hi,hn⟩ := h x.val x.property
  have hs : Coarea.slope (s.f i) x.val ≠ 0 := by
    intro hz
    have hz' := (mfderiv J L₁ (s.f i) x.val).opNorm_zero_iff.mp hz
    apply hn
    unfold mvfderiv
    rw [hz']
    simp
  obtain ⟨C,hx,ha⟩ := Coarea.regular_patch
    ((s.smooth i x.val hi).of_le (by simp)) hs
  let coord := C.e.symm
  have inv (y : s.zeros) (hy : y.val ∈ C.e.target) (hu : y.val ∈ A.U i) :
      (0,(coord y.val).2) = coord y.val := by
    have h := ha _ (C.e.map_target hy)
    rw [C.e.right_inv hy] at h
    exact Prod.ext ((y.property i hu).symm.trans h) rfl
  let z := (coord x.val).2
  have hz : (0,z) ∈ C.e.source := (inv x hx hi).symm ▸ C.e.map_target hx
  have he : C.e (0,z) = x.val := by rw [show ((0:ℝ),z) = _ from inv x hx hi]; exact C.e.right_inv hx
  have ht : Tendsto (fun u : ℝ => ((0:ℝ),u)) (𝓝 z) (𝓝 (0,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hv : ∀ᶠ u in 𝓝 z, (0,u) ∈ C.e.source ∧ C.e (0,u) ∈ A.U i := by
    have hh : C.e (0,z) ∈ A.U i := he.symm ▸ hi
    exact ht.eventually ((C.e.open_source.eventually_mem hz).and
      ((C.e.continuousAt hz).eventually ((A.isOpen i).eventually_mem hh)))
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp hv
  have hl : z - d/2 < z := by linarith
  have hr : z < z + d/2 := by linarith
  obtain ⟨r,hc,hr',hu,ho⟩ := affine_interval (hl.trans hr)
  have hsub (t : I) : (0,r t) ∈ C.e.source ∧ C.e (0,r t) ∈ A.U i := by
    apply hb
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(hu t).1,(hu t).2]
  let p : C(I,s.zeros) := ⟨fun t => ⟨C.e (0,r t),
      (s.mem_zeros (hsub t).2).mpr (ha _ (hsub t).1)⟩,
    (C.e.continuousOn.comp_continuous (continuous_const.prodMk hc)
      (fun t => (hsub t).1)).subtype_mk _⟩
  have hit (y : s.zeros) (hy : y.val ∈ C.e.target) (hu : y.val ∈ A.U i)
      (hy' : (coord y.val).2 ∈ Ioo (z - d/2) (z+d/2)) :
      ∃ t ∈ Ioo (0:I) 1, p t = y := by
    obtain ⟨t,ht,het⟩ := ho hy'
    refine ⟨t,ht,Subtype.ext ?_⟩
    change C.e (0,r t) = y.val
    rw [het,inv y hy hu]
    exact C.e.right_inv hy
  refine ⟨p,?_,?_,hit x hx hi ⟨hl,hr⟩⟩
  · intro t u h
    exact hr' (congrArg Prod.snd
      (C.e.injOn (hsub t).1 (hsub u).1 (congrArg Subtype.val h)))
  · have hd' : ContinuousAt (fun y : s.zeros => (coord y.val).2) x :=
      ((C.e.continuousAt_symm hx).comp continuous_subtypeVal.continuousAt).snd
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (C.e.open_target.mem_nhds hx),continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((A.isOpen i).mem_nhds hi),hd'.preimage_mem_nhds (Ioo_mem_nhds hl hr)] with y hy hu hy'
    obtain ⟨t,_,ht⟩ := hit y hy hu hy'
    exact ⟨t,ht⟩

end Potential.Signed

variable [CompactSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 实现一个任意模二同调泛函。指定任意可数族简单测地线，所得有限不交圆族
同时横截它们，在每一条上的交数就是给定的泛函值。 -/
theorem dual_contours [Countable κ] (L : H1 F₂ M →ₗ[F₂] F₂)
    (c : κ → ClosedGeodesic M) (hc : ∀ i, Pair.Simple (c i)) :
    ∃ (K : Set M) (D : Contours K), ∀ i, ∀ {ι' : Type*} (S : Sides (Set.range (c i).path) ι'),
      S.parity D.cls = L (Pair.Cls (c i)) ∧
      ∀ j t, t < 1 → D.p j t ∈ Set.range (c i).path → S.Crosses (D.p j) t := by
  obtain ⟨A,hA⟩ := potential_exists L
  obtain ⟨s,hs,hu⟩ := Potential.Signed.marked_section A c
  obtain ⟨D⟩ := Contours.of_charts (Potential.Signed.zero_charts hs) s.closed.isCompact
  refine ⟨s.zeros,D,?_⟩
  intro i ι' S
  rw [← hA]
  exact ⟨(hu i).eval D S (fun _ h _ h' e =>
    hc i ⟨bot_le,h⟩ ⟨bot_le,h'⟩ e),(hu i).crosses D S⟩

namespace GeodesicBasis

variable (B : GeodesicBasis M)

/-- 曲面的每个模二同调泛函都是与有限条不交闭路之和的交数。
对偶曲线只用有限多个局部势的符号变化构造，不要求图的面可收缩。 -/
theorem represented (L : H1 F₂ M →ₗ[F₂] F₂) :
    ∃ (K : Set M) (D : Contours K), B.form D.cls = L := by
  obtain ⟨K,D,hD⟩ := dual_contours L B.loop B.simple
  refine ⟨K,D,B.realizes ?_⟩
  intro i
  rw [← B.cls i]
  exact (hD i (B.flat i).sides).1

theorem surjective : Function.Surjective B.form := by
  intro L
  obtain ⟨_,D,hD⟩ := B.represented L
  exact ⟨D.cls,hD⟩

theorem nonsingular : B.form.Nondegenerate :=
  B.nonsingular_of_surjective B.surjective

/-- 同一论证给出不可定向情形。自交可以非零。 -/
def duality : H1 F₂ M ≃ₗ[F₂] (H1 F₂ M →ₗ[F₂] F₂) :=
  LinearEquiv.ofBijective B.form ⟨by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro z hz
    have h := LinearMap.mem_ker.mp hz
    exact B.nonsingular.1 z (fun w => by rw [h,LinearMap.zero_apply]),B.surjective⟩

def pairing (ho : SurfaceOrientable M) : Pair.Intersection M :=
  ⟨B.form,B.nonsingular,B.alternating ho (fun c => ⟨(Tube.band_exists c).choose⟩),B.disjoint⟩

end GeodesicBasis

/-- 实际紧曲面上的模二对偶；不要求可定向、不设秩，也不以图分解为假设。 -/
def surfaceDuality [Nonempty M] : H1 F₂ M ≃ₗ[F₂] (H1 F₂ M →ₗ[F₂] F₂) :=
  (Classical.choice (geodesic_basis (M := M))).duality

/-- 可定向紧曲面上真实的交形式，由连续非零二形式消去自交。 -/
def orientedPairing [Nonempty M] (ho : SurfaceOrientable M) : Pair.Intersection M :=
  (Classical.choice (geodesic_basis (M := M))).pairing ho

section Canonical
variable [Nonempty M]

/-- 不指定几何基的双线性形式。 -/
def surfaceForm (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [CompactSpace M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] [Nonempty M] : LinearMap.BilinForm F₂ (H1 F₂ M) :=
  (Classical.choice (geodesic_basis (M := M))).form

theorem surfaceForm_basis (B : GeodesicBasis M) : surfaceForm M = B.form :=
  GeodesicBasis.unique _ _

theorem surfaceForm_nondegenerate : (surfaceForm M).Nondegenerate :=
  (Classical.choice (geodesic_basis (M := M))).nonsingular

theorem surfaceForm_symmetric (z w : H1 F₂ M) :
    surfaceForm M z w = surfaceForm M w z :=
  (Classical.choice (geodesic_basis (M := M))).symmetric z w

theorem surfaceForm_row (c : FlatLoop M) (hc : Segments.Polygonal c.path) :
    surfaceForm M c.cls = c.value :=
  (Classical.choice (geodesic_basis (M := M))).row c hc

theorem surfaceForm_geodesic (c : ClosedGeodesic M) (hc : Pair.Simple c) :
    surfaceForm M (Pair.Cls c) =
      (FlatLoop.ofGeodesic c hc (geodesic_flat (Diagonal.diagonal_C2 M) c hc)).value :=
  surfaceForm_row (FlatLoop.ofGeodesic c hc (geodesic_flat (Diagonal.diagonal_C2 M) c hc))
    (GraphResolution.geodesic_polygonal c)

theorem surfaceForm_disjoint (c d : ClosedGeodesic M) (hc : Pair.Simple c)
    (hd : Pair.Simple d) (he : Disjoint (Pair.Trace c) (Pair.Trace d)) :
    surfaceForm M (Pair.Cls c) (Pair.Cls d) = 0 :=
  (Classical.choice (geodesic_basis (M := M))).disjoint c d hc hd he

theorem orientedPairing_form (ho : SurfaceOrientable M) :
    (orientedPairing ho).form = surfaceForm M := rfl

theorem surfaceForm_alternating (ho : SurfaceOrientable M) (z : H1 F₂ M) :
    surfaceForm M z z = 0 := (orientedPairing ho).alternating z

/-- 每个类由有限条互不相交的简单闭路实现。 -/
theorem exists_contours (u : H1 F₂ M) : ∃ (K : Set M) (D : Contours K), D.cls = u := by
  let B := Classical.choice (geodesic_basis (M := M))
  obtain ⟨K,D,hD⟩ := B.represented (B.form u)
  exact ⟨K,D,B.duality.injective hD⟩

end Canonical

end BKP.Intersection
