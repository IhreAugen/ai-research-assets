module

public import BKP.PaperSurfaceGraph

/-!
# 引理 10 的非紧曲面版本

在一个足够小的紧球面上取距远端最近的点。近似最短路径都穿过该球面，因而经过这个点的折线仍满足距离相加。无需全曲面的紧性或完备性。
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


open Segments Pair Metric

section Local
variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

/-- 局部紧长度空间中，任意远端都确定一个近旁的中间点，可用于比较延伸。
整段最短路不一定存在。 -/
theorem near_mid (hi : Intrinsic X) {x a : X} (ha : 0 < dist x a) {r : ℝ} (hr : 0 < r) :
    ∃ z : X, 0 < dist x z ∧ dist x z < r ∧ dist x a = dist x z + dist z a := by
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨u,hu,hb⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨t,ht,htr⟩ := exists_between (lt_min (lt_min hr hu) ha)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp htr
  have hk : IsCompact (Metric.sphere x t) := hK.of_isClosed_subset Metric.isClosed_sphere (by
    intro z hz
    exact hb (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt (lt_min_iff.mp h₁).2)))
  have hit (p : Path x a) : ∃ s, p s ∈ Metric.sphere x t := by
    let f := fun s => dist (p s) x
    have h : t ∈ Icc (f 0) (f 1) := by
      unfold f
      rw [p.source,p.target,dist_self,dist_comm a]
      exact ⟨ht.le,h₂.le⟩
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from zero_le_one)
      ((p.continuous.dist continuous_const).continuousOn) h
    exact ⟨s,Metric.mem_sphere.mpr hs⟩
  obtain ⟨q,_⟩ := hi x a ⊤ (edist_lt_top _ _)
  obtain ⟨v,hv⟩ := hit q
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn ⟨q v,hv⟩
    (show Continuous (fun z => dist z a) from continuous_id.dist continuous_const).continuousOn
  have hzt : dist x z = t := (dist_comm _ _).trans (Metric.mem_sphere.mp hz)
  refine ⟨z,hzt ▸ ht,hzt.trans_lt (lt_min_iff.mp h₁).1,
    le_antisymm (dist_triangle x z a) ?_⟩
  by_contra! hlt
  obtain ⟨p,hp⟩ := hi.path_lt hlt
  obtain ⟨s,hs⟩ := hit p
  have hsa : dist z a ≤ dist (p s) a := hmin hs
  have hxs : dist x (p s) = t := (dist_comm _ _).trans (Metric.mem_sphere.mp hs)
  have hsum := add_le_add (p.subpath 0 s).edist_le_length (p.subpath s 1).edist_le_length
  rw [length_subpath p (show (0:I) ≤ s from bot_le),length_subpath p (show s ≤ 1 from le_top),
    arcLength_add_arcLength p (show (0:I) ≤ s from bot_le) (show s ≤ 1 from le_top),p.source,p.target,edist_dist,edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum
  exact (hsum.trans_lt hp).not_ge (ENNReal.ofReal_le_ofReal (by rw [hzt,hxs];gcongr))

theorem no_branch (hi : Intrinsic X) (hray : ∀ x : X, RaysAt x) :
    NonBranching X := by
  intro x a hxa
  obtain ⟨r,hr,h⟩ := hray x
  have ha : 0 < dist x a := by rwa [dist_comm]
  obtain ⟨z,hz,hzr,hza⟩ := near_mid hi ha hr
  have swap (b : X) (hb : dist a b = dist a x + dist x b) :
      dist z b = dist x z + dist x b := by
    have up := dist_triangle_left z b x
    have lo := dist_triangle_left a b z
    rw [dist_comm a x] at hb
    linarith
  refine ⟨r,hr,?_⟩
  intro b c hb he hab hac
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x b) with hx | hx
  · exact (dist_eq_zero.mp hx.symm).symm.trans (dist_eq_zero.mp (hx.symm ▸ he.symm))
  exact h z b c hzr hb (he ▸ hb) hz hx he (swap b hab) (swap c hac)

end Local

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem surface_no_branch (M : Type*) [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] : NonBranching M := by
  let _ := ChartedSpace.locallyCompactSpace Plane M
  let _ := continuous_tensor (M := M)
  apply no_branch riemannian_intrinsic
  intro x
  obtain ⟨V,hV⟩ := (Diagonal.diagonal_C2 M).in_tangent_chart x
  exact rays_of_square hV (local_lower x)

/-- 有限族可以包含常值段和反向重复。细分数据自带子段顺序及方向、
拓扑嵌入、顶点和全体边的几何像。 -/
theorem surface_segments {ι : Type*} [Fintype ι] {a b : ι → M}
    (p : ∀ i, Path (a i) (b i)) (hp : ∀ i, Minimizing (p i)) :
    ∃ S : Subdivision p, Geometric.Regular S.drawing ∧
      Nonempty (Geometric.Realization S.drawing.graph ≃ₜ (↥(⋃ i, range (p i)))) ∧
      (∑ e, (S.drawing.path e).length) ≤ (∑ i, (p i).length) ∧
      (∀ x ∈ range S.drawing.pos, Nonempty (Radial.Star S.drawing (tangentCoordinates x) x)) ∧
      ∀ (R : Type*) [CommRing R] (i : ι),
        (∑ j, edge R ((S.schedule i).part j).toContinuousMap) = edge R (p i).toContinuousMap := by
  obtain ⟨S⟩ := subdivide p (surface_no_branch M) hp
  exact ⟨S,S.regular,⟨S.homeomorph⟩,S.sum_le hp,
    fun x hx => Radial.surface_star (Diagonal.diagonal_C2 M) S.regular S.shortest x hx,
    fun R _ i => S.chain_sum R i (hp i)⟩

end BKP.PaperSurface
