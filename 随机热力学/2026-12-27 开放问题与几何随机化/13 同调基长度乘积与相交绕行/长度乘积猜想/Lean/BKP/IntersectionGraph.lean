module

public import BKP.IntersectionPair
public import BKP.Segments

/-!
# 用嵌入图构造有对偶闭路的简单圈分解

删边保留图到奇异同调的满射并使补集连通。对非零模二支撑逐次抽取
简单多边形，显式保留每条圈的边集和首边上的一个内点。原图补集稠密，
所以任一抽出圈族的补集仍连通。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular CoreIntegral Segments Graph
open scoped Topology


namespace GraphResolution

open Segments.Trails

variable {X V E F : Type*} [MetricSpace X] {D : Drawing X V E} {s : Finset E}

/-- 记录不仅是哪条奇异链，还包括抽取圈上每个点所在的原边。 -/
def LiesOn (D : Drawing X V E) (s : Finset E) (c : SimplePolygon X) : Prop :=
  ∀ x ∈ Set.range c.path, ∃ e ∈ s, x ∈ Set.range (D.path e)

/-- 在支撑中选择一条首边，删去该边，沿余下支撑找一条不重复经过点的返回路。
首边上选出的非顶点只能由本圈经过，后面抽出的圈无法触及它。 -/
theorem peel [DecidableEq E] (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hne : s.Nonempty) (h : flux D s = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ c : SimplePolygon X,
      edge F₂ c.path.toContinuousMap = chain D t ∧ LiesOn D t c ∧
      ∃ x ∈ Set.range c.path, ∀ e ∉ t, x ∉ Set.range (D.path e) := by
  obtain ⟨e,he⟩ := hne
  have hf := first hr hd e
  have h' : flux D s = atom (D.pos (D.graph.src e)) - atom (D.pos (D.graph.src e)) := by
    rw [h,sub_self]
  obtain ⟨t,ht,q,hq⟩ := find_arc hr hd hf.ne.symm (drop_first hf he h')
  have hne' : e ∉ t := fun he' => Finset.notMem_erase _ _ (ht he')
  have hsimple : InjOn ((D.path e).trans q) (Ico (0:I) 1) := by
    apply splice_inj (hr.inj e) hq.inj
    intro u v huv
    rcases hf.meet hne' hq u v huv with hv | hv
    · exact Or.inr ⟨by simp, hq.inj (hv.trans q.target.symm)⟩
    exact Or.inl (hq.inj (hv.trans q.source.symm))
  let c : SimplePolygon X :=
    ⟨_,(D.path e).trans q,hsimple,.join (.segment (hd e)) hq.poly⟩
  have him : Set.range c.path = Set.range (D.path e) ∪ Set.range q := Path.trans_range _ _
  refine ⟨insert e t, Finset.insert_subset he (ht.trans (Finset.erase_subset _ _)),
    Finset.insert_nonempty _ _,c,?_,?_,?_⟩
  · change edge F₂ ((D.path e).trans q).toContinuousMap = _
    rw [Singular.join,hq.chain,chain,chain,Finset.sum_insert hne']
  · intro x hx
    rw [him] at hx
    rcases hx with hx | hx
    · exact ⟨e,Finset.mem_insert_self _ _,hx⟩
    obtain ⟨j,hj,hj'⟩ := hq.trace _ hx
    exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩
  obtain ⟨x,hx,hx'⟩ := D.inner e
  refine ⟨x,him.symm ▸ Or.inl hx,?_⟩
  intro j hj hj'
  have hne : e ≠ j := fun he => hj (he ▸ Finset.mem_insert_self _ _)
  exact hx' (D.meet e j hne ⟨hx,hj'⟩)

/-- 归纳时把首圈独有的普通点显式传给最终分解。 -/
theorem decompose [DecidableEq E] (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (h : flux D s = 0) :
    ∃ (n : ℕ) (c : Fin n → SimplePolygon X),
      (∑ i, edge F₂ (c i).path.toContinuousMap) = chain D s ∧
      (∀ i, LiesOn D s (c i)) ∧
      (s.Nonempty → ∃ i, ∃ x ∈ Set.range (c i).path,
        ∀ j, j ≠ i → x ∉ Set.range (c j).path) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0,Fin.elim0,by simp [chain],by simp,by simp⟩
    obtain ⟨t,ht,ht',c,hc,hl,x,hx,honly⟩ := peel hr hd hn h
    have hz : flux D t = 0 := by rw [flux,← hc,endpoints_edge,sub_self]
    have hrest : flux D (s \ t) = 0 := by
      rw [flux_apply,Finset.sum_sdiff_eq_sub ht,← flux_apply,← flux_apply,h,hz,sub_zero]
    obtain ⟨n,u,hu,hl',_⟩ := ih _ (Finset.sdiff_ssubset ht ht') hrest
    refine ⟨n+1,Fin.cons c u,?_,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      change edge F₂ c.path.toContinuousMap + (∑ i, edge F₂ (u i).path.toContinuousMap) = _
      rw [hc,hu,add_comm]
      exact Finset.sum_sdiff ht
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro y hy
        obtain ⟨e,he,he'⟩ := hl y hy
        exact ⟨e,ht he,he'⟩
      · intro y hy
        obtain ⟨e,he,he'⟩ := hl' j y hy
        exact ⟨e,(Finset.mem_sdiff.mp he).1,he'⟩
    intro _
    refine ⟨0,x,hx,?_⟩
    intro j
    refine Fin.cases (fun h => (h rfl).elim) (fun k _ hy => ?_) j
    obtain ⟨e,he,he'⟩ := hl' k x hy
    exact honly e (Finset.mem_sdiff.mp he).2 he'


/-- 原图的补集稠密。非顶点属于某个区域闭包，有限个顶点可先在图外任意逼近。 -/
theorem outside_dense [Finite V] [ChartedSpace Plane X] (R : D.Regions s F) :
    Dense (D.outside s) := by
  have h : (Set.range D.pos)ᶜ ⊆ closure (D.outside s) := by
    intro x hx
    obtain ⟨f,hf⟩ := R.covers x hx
    exact closure_mono inter_subset_right (R.adherent f hf)
  intro x
  apply closure_minimal h isClosed_closure
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨W,_,hw,⟨y,hy,hy'⟩,_⟩ :=
    connected_patch (Set.finite_range D.pos).countable x hu
  exact ⟨y,hw hy,hy'⟩

/-- 这里完全不需要同调类先有单个简单代表。支撑可有多个连通分支。 -/
def GeometricResolution (X : Type*) [MetricSpace X] : Prop :=
  ∀ z : H1 F₂ X, z ≠ 0 →
    ∃ (n : ℕ) (c : Fin n → SimplePolygon X),
      (∑ i, loopClass F₂ (c i).path) = z ∧
      IsConnected (⋃ i, Set.range (c i).path)ᶜ ∧
      ∃ i, ∃ x ∈ Set.range (c i).path, ∀ j, j ≠ i → x ∉ Set.range (c j).path

/-- 补集稠密且连通的图已足够。由真实图同调的满射选取一条模二支撑链，
将其非空性和支撑信息一起传给抽圈算法。 -/
theorem resolution [Fintype E] [DecidableEq V]
    (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hc : IsConnected (D.outside Finset.univ)) (hdense : Dense (D.outside Finset.univ))
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj)) :
    GeometricResolution X := by
  classical
  intro z hz
  obtain ⟨g,hg⟩ := hon z
  have he : D.graph.pathMap F₂ D.pos D.path g.val = z.val := congrArg Subtype.val hg
  let s := Finset.univ.filter fun i => g.val i = 1
  have hs : chain D s = z.val := by
    rw [← he,Multi.pathMap_apply,chain,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) (g.val i) with h|h <;> simp [h]
  have hne : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hs
    apply hz
    exact Subtype.ext (by simpa [chain] using hs.symm)
  have hflux : flux D s = 0 := by
    rw [flux,hs]
    exact LinearMap.mem_ker.mp (by rw [ker_endpoints]; exact z.property)
  obtain ⟨n,c,hsum,hl,hx⟩ := decompose hr hd hflux
  refine ⟨n,c,?_,?_,hx hne⟩
  · apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hsum.trans hs
  apply hc.subset_closure _ (fun x _ => hdense x)
  intro x hx h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨e,_,he⟩ := hl i x hi
  exact hx.2 _ (Finset.mem_univ e) he

/-- 面边界为零的有限图先按已有删边定理合并两侧不同的面，然后抽圈。
原先补集有任意多个区域，且区域无需是圆盘。 -/
theorem of_regions [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F] [ConnectedSpace X] [ChartedSpace Plane X]
    (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (R : D.Regions Finset.univ F) (hn : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj)) :
    GeometricResolution X := by
  obtain ⟨t,hc,ho⟩ := Drawing.connected_reduction R hn hon
  have hr' : Geometric.Regular (D.shrink t) :=
    ⟨fun e => hr.inj e.val, fun e => hr.avoid e.val⟩
  apply resolution hr' (fun e => hd e.val) _ _ ho
  · rwa [Drawing.outside_shrink]
  rw [Drawing.outside_shrink]
  exact (outside_dense R).mono (D.outside_anti (Finset.subset_univ t))


/-! ## 闭测地线确实是有限最短弧的拼接 -/

theorem midpoint_split {x y : X} (p : Path x y) (a b : I) :
    (p.subpath a (Icc.convexComb a b half)).trans (p.subpath (Icc.convexComb a b half) b) =
      p.subpath a b := by
  ext t
  rw [Path.trans_apply]
  split
  · change p (Icc.convexComb a (Icc.convexComb a b half) _) = p (Icc.convexComb a b t)
    congr 1
    apply Subtype.ext
    simp only [Icc.coe_convexComb,half]
    ring
  · change p (Icc.convexComb (Icc.convexComb a b half) b _) = p (Icc.convexComb a b t)
    congr 1
    apply Subtype.ext
    simp only [Icc.coe_convexComb,half]
    ring

theorem interpolation_dist (a b s t : I) :
    dist (Icc.convexComb a b s) (Icc.convexComb a b t) = dist a b * dist s t := by
  rw [dist_comm s t]
  simp only [Subtype.dist_eq,Real.dist_eq,Icc.coe_convexComb]
  rw [← abs_mul]
  exact congrArg abs (by ring)

theorem gap_of_short {a b : I} (h : dist a b < 1/2) : circleGap a b = dist a b := by
  rw [Subtype.dist_eq,Real.dist_eq] at h
  rw [circleGap,min_eq_left (by linarith)]
  rfl

theorem dist_unit_bound (s t : I) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [s.property.1,s.property.2,t.property.1,t.property.2]

theorem min_of_short (c : ClosedGeodesic X) {δ : ℝ}
    (h : ∀ s t : I, circleGap s t < δ → dist (c.path s) (c.path t) = c.len * circleGap s t)
    (a b : I) (hab : dist a b < min δ (1/2)) :
    Minimizing (c.path.subpath a b) := by
  have hk (u v : I) (huv : dist u v < min δ (1/2)) :
      dist (c.path u) (c.path v) = c.len * dist u v := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp huv
    have hg := gap_of_short h₂
    exact (h u v (hg ▸ h₁)).trans (congrArg (c.len * ·) hg)
  intro s t
  change dist (c.path (Icc.convexComb a b s)) (c.path (Icc.convexComb a b t)) = _
  have ht : dist (Icc.convexComb a b s) (Icc.convexComb a b t) < min δ (1/2) := by
    rw [interpolation_dist]
    exact (mul_le_of_le_one_right dist_nonneg (dist_unit_bound s t)).trans_lt hab
  rw [hk _ _ ht, interpolation_dist,hk a b hab,mul_assoc]

theorem polygonal_cast {x y u v : X} (p : Path x y) (hu : u = x) (hv : v = y)
    (h : Polygonal (p.cast hu hv)) : Polygonal p := by
  subst u
  subst v
  exact h

/-- 局部最短的正半径给出统一二分深度。每次都在参数正中间拆分，
因此拼回去的是原参数化本身，不只是同伦或同调意义下的代表。 -/
theorem geodesic_polygonal (c : ClosedGeodesic X) : Polygonal c.path := by
  obtain ⟨δ,hδ,h⟩ := c.localMin
  let r := min δ (1/2)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have aux (n : ℕ) (a b : I) (ha : dist a b < 2^n * r) :
      Polygonal (c.path.subpath a b) := by
    induction n generalizing a b with
    | zero =>
      rw [pow_zero,one_mul] at ha
      exact .segment (min_of_short c h a b ha)
    | succ n ih =>
      rw [pow_succ] at ha
      let m := Icc.convexComb a b half
      have hm : dist a m = dist a b * (1/2) := by
        have he := interpolation_dist a b 0 half
        rw [Icc.convexComb_zero] at he
        rw [show dist (0:I) half = 1/2 by norm_num [Subtype.dist_eq,Real.dist_eq,half]] at he
        exact he
      have hm' : dist m b = dist a b * (1/2) := by
        have he := interpolation_dist a b half 1
        rw [Icc.convexComb_one] at he
        rw [show dist half (1:I) = 1/2 by norm_num [Subtype.dist_eq,Real.dist_eq,half]] at he
        exact he
      rw [← midpoint_split]
      exact .join (ih a m (by rw [hm]; linarith)) (ih m b (by rw [hm']; linarith))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) (show (1:ℝ) < 2 by norm_num)
  have he := aux n 0 1 ((dist_unit_bound 0 1).trans_lt ((div_lt_iff₀ hr).mp hn))
  rw [Path.subpath_zero_one] at he
  exact polygonal_cast c.path c.path.source c.path.target he


/-! ## 只涉及简单多边形的几何接口 -/

/-- 局部输入是多边形像能在每一点化为横轴。 -/
def FlatPolygons (X : Type*) [MetricSpace X] : Prop :=
  ∀ c : SimplePolygon X, LocallyFlat (Set.range c.path)

def polygons (X : Type*) [MetricSpace X] : Set (FlatLoop X) := {c | Polygonal c.path}

def asFlat (hf : FlatPolygons X) (c : SimplePolygon X) : FlatLoop X where
  base := c.base
  path := c.path
  simple := fun _ hu _ hv h => c.simple ⟨bot_le,hu⟩ ⟨bot_le,hv⟩ h
  flat := hf c

/-- 每一项使用原简单多边形的原参数化，故支撑、独占点和奇异同调等式均保留。 -/
theorem exposed (h : GeometricResolution X) (hf : FlatPolygons X) (z : H1 F₂ X)
    (hz : z ≠ 0) : ∃ r : Resolution (polygons X) z, r.Exposed := by
  obtain ⟨n,c,hsum,hc,hx⟩ := h z hz
  let r : Resolution (polygons X) z :=
    ⟨n,fun i => asFlat hf (c i),fun i => (c i).polygonal,hsum⟩
  exact ⟨r,hc,hx⟩

/-- 同一对简单多边形允许先作一个与恒等同伦的同胚，使两者局部横截。
此条件容许原始多边形重合一段或相切。 -/
def MovePolygons (X : Type*) [MetricSpace X] : Prop :=
  ∀ d ∈ polygons X, ∀ c ∈ polygons X, c ≠ d → d.Movable c

def system (h : GeometricResolution X) (hf : FlatPolygons X) (hm : MovePolygons X) :
    LoopSystem X :=
  LoopSystem.of_resolution _ (exposed h hf) hm

/-- 非定向曲面也有非退化对称型。这里只在每个多边形旁使用局部两侧。
若一条圈是单侧的，Intersection.LoopSystem.self_one 仍然适用。 -/
theorem nonsingular [ChartedSpace Plane X] (h : GeometricResolution X)
    (hf : FlatPolygons X) (hm : MovePolygons X) :
    (system h hf hm).form.Nondegenerate := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  exact (system h hf hm).nonsingular (exposed h hf)

/-- 双侧推离仅用于交替性。外部闭测地线自动属于同一个多边形族。 -/
def pairing [ChartedSpace Plane X] (h : GeometricResolution X)
    (hf : FlatPolygons X) (hm : MovePolygons X)
    (hor : ∀ c ∈ polygons X, c.TwoSided) : Pair.Intersection X := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  refine (system h hf hm).pairing (exposed h hf) hor ?_
  intro c hc
  have hp := geodesic_polygonal c
  let p : SimplePolygon X := ⟨c.base,c.path,hc,hp⟩
  refine ⟨hf p,?_⟩
  exact hm _ hp

/-- 从真实有限图、面资料和多边形局部几何出发，交给相交对定理的接口。
未输入秩个圈、任何配对矩阵或者预先存在的交数泛函。 -/
def pairing_of_regions [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F] [ConnectedSpace X] [ChartedSpace Plane X]
    (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (R : D.Regions Finset.univ F) (hn : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hf : FlatPolygons X) (hm : MovePolygons X)
    (hor : ∀ c ∈ polygons X, c.TwoSided) : Pair.Intersection X :=
  pairing (of_regions hr hd R hn hon) hf hm hor

end GraphResolution

end BKP.Intersection
