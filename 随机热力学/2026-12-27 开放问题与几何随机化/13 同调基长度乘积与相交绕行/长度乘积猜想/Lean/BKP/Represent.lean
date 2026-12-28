module

public import BKP.Geodesic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# 任意奇异一维同调类的可求长代表和有限生成性

上游给出一个统一的球半径，球内以球心为基点的闭路同调为零。
先将连续奇异边局部替换为可求长路径。把所有端点连接到同一基点后，
原边界为零保证连接弧在模边界的链中相消。
当系数环是整数的商时，任意系数都可由闭路重复或反向走过实现。
紧空间再取有限网，证明任意交换系数环下的一维同调模有限生成。
-/

@[expose] public noncomputable section

open scoped ENNReal Topology
open Set unitInterval Filter BKP.Singular

namespace BKP.Represent

variable {R : Type*} [CommRing R] {X : Type*} [MetricSpace X]
variable {x y b : X} {r : ℝ}

/-- 球内同调消失是唯一的局部拓扑条件。允许闭路本身不可求长。 -/
def BallTrivial (R : Type*) [CommRing R] (X : Type*) [MetricSpace X] (r : ℝ) : Prop :=
  ∀ (x : X) (p : Path x x), (∀ t, dist (p t) x < r) → loopClass R p = 0

lemma in_ball_of_length_lt {p : Path x y} (h : p.length < ENNReal.ofReal r) (t : I) :
    dist (p t) x < r := by
  have ht := (on_path_edist p t 0).trans_lt h
  rw [p.source, edist_dist] at ht
  exact lt_of_not_ge fun hge => ht.not_ge (ENNReal.ofReal_le_ofReal hge)

theorem BallTrivial.short (h : BallTrivial R X r) : Geodesic.ShortTrivial R X r :=
  fun x p hp => h x p (in_ball_of_length_lt hp)

/-- 同端点的两弧都留在以起点为心的球内，则它们的链在模边界后相等。 -/
theorem BallTrivial.compare (h : BallTrivial R X r) {p q : Path x y}
    (hp : ∀ t, dist (p t) x < r) (hq : ∀ t, dist (q t) x < r) :
    edge R p.toContinuousMap = edge R q.toContinuousMap := by
  have ht : ∀ t, dist ((p.trans q.symm) t) x < r := by
    intro t
    rw [Path.trans_apply]
    split
    · exact hp _
    · exact hq _
  have he := congrArg Subtype.val (h x _ ht)
  change edge R (p.trans q.symm).toContinuousMap = 0 at he
  rw [Singular.join, Singular.reverse, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

/-- 连续性给出局部参数小区间，整个子弧都在以起点为心的球内。 -/
lemma subpath_near (p : Path x y) (s : I) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 s, ∀ u : I, dist ((p.subpath s t) u) (p s) < r := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (p.continuous.continuousAt (x := s)) r hr
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  intro u
  change dist (p (Icc.convexComb s t u)) (p s) < r
  apply hd
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
  rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_convexComb,
    show (1 - (u : ℝ)) * s + u * t - s = (u : ℝ) * (t - (s : ℝ)) by ring,
    abs_mul, abs_of_nonneg u.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) u.property.2).trans_lt ht

/-- 即使输入路径长度无穷，也能更换同端点的可求长代表。 -/
theorem rectify (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r) (p : Path x y) :
    ∃ q : Path x y, q.length ≠ ⊤ ∧ edge R q.toContinuousMap = edge R p.toContinuousMap := by
  let P : I → I → Prop := fun s t =>
    ∃ q : Path (p s) (p t), q.length ≠ ⊤ ∧
      edge R q.toContinuousMap = edge R (p.subpath s t).toContinuousMap
  have htrans : IsTrans I P := by
    constructor
    rintro s t u ⟨q, hq, heq⟩ ⟨v, hv, hev⟩
    refine ⟨q.trans v, ?_, ?_⟩
    · rw [Path.length_trans]
      exact ENNReal.add_ne_top.mpr ⟨hq, hv⟩
    · rw [Singular.join, heq, hev, split_path]
  have hlocal : ∀ s : I, ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    intro s
    filter_upwards [subpath_near p s hr] with t ht
    have hd : dist (p s) (p t) < r := by
      have he := ht 1
      rw [(p.subpath s t).target, dist_comm] at he
      exact he
    obtain ⟨q, hq⟩ := hi.path_lt hd
    have hf := (hq.trans ENNReal.ofReal_lt_top).ne
    have he := h.compare (in_ball_of_length_lt hq) ht
    refine ⟨⟨q, hf, he⟩, q.symm, ?_, ?_⟩
    · rwa [Path.length_symm]
    · rw [← Path.symm_subpath p s t, Singular.reverse, Singular.reverse, he]
  obtain ⟨q, hq, he⟩ := PreconnectedSpace.induction₂' P hlocal htrans 0 1
  exact ⟨q.cast p.source.symm p.target.symm, hq,
    he.trans (congrArg _ (Geodesic.whole_subpath p))⟩

/-- 把没有指定端点的奇异边视为有端点的路径。 -/
def asArc (f : C(I, X)) : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩

theorem rectify_edge (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r) (f : C(I, X)) :
    ∃ q : Path (f 0) (f 1), q.length ≠ ⊤ ∧ edge R q.toContinuousMap = edge R f :=
  rectify hi hr h (asArc f)


/-! ## 奇异循环的端点消去 -/

/-- 以 b 为基点，在两端插入固定连接弧。 -/
def anchored (c : ∀ z : X, Path b z) (p : Path x y) : Path b b :=
  ((c x).trans p).trans (c y).symm

theorem anchored_edge (R : Type*) [CommRing R] (c : ∀ z : X, Path b z) (p : Path x y) :
    edge R (anchored c p).toContinuousMap =
      edge R (c x).toContinuousMap + edge R p.toContinuousMap - edge R (c y).toContinuousMap := by
  rw [anchored, Singular.join, Singular.join, Singular.reverse, sub_eq_add_neg]

theorem anchored_finite {c : ∀ z : X, Path b z} (hc : ∀ z, (c z).length ≠ ⊤)
    {p : Path x y} (hp : p.length ≠ ⊤) : (anchored c p).length ≠ ⊤ := by
  rw [anchored, Path.length_trans, Path.length_trans, Path.length_symm]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hc x, hp⟩, hc y⟩

theorem connectors (hi : Intrinsic X) (b : X) :
    ∃ c : ∀ z : X, Path b z, ∀ z, (c z).length ≠ ⊤ := by
  choose c hc using fun z => hi b z ⊤ (edist_lt_top _ _)
  exact ⟨c, fun z => (hc z).ne⟩

/-- 从任意链减去以其边界为系数的固定连接弧。
这个线性算子在循环上等于取商映射。 -/
def closeChain (R : Type*) [CommRing R] (c : ∀ z : X, Path b z) :
    Edges R X →ₗ[R] ChainsMod R X :=
  (boundaries R X).mkQ - (Finsupp.linearCombination R
    (fun z => edge R (c z).toContinuousMap)).comp (boundary R X)

theorem closeChain_generator (R : Type*) [CommRing R] (c : ∀ z : X, Path b z)
    (f : C(I, X)) : closeChain R c (generator R f) =
      edge R (c (f 0)).toContinuousMap + edge R f - edge R (c (f 1)).toContinuousMap := by
  rw [closeChain, LinearMap.sub_apply, LinearMap.comp_apply, boundary_generator, map_sub,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  unfold edge
  abel

theorem closeChain_cycle (c : ∀ z : X, Path b z) {u : Edges R X}
    (hu : u ∈ LinearMap.ker (boundary R X)) :
    closeChain R c u = (boundaries R X).mkQ u := by
  rw [closeChain, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hu,
    map_zero, sub_zero]

/-- 每一个基于 b 的有限长闭路若在子模 T 中，则所有一维同调类都在 T 中。
证明逐个处理任意有限支撑奇异链的生成元，再用零边界消去所有加上的弧。 -/
theorem cycles_le (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r) (b : X)
    (T : Submodule R (ChainsMod R X))
    (hT : ∀ p : Path b b, p.length ≠ ⊤ → edge R p.toContinuousMap ∈ T) :
    cyclesMod R X ≤ T := by
  obtain ⟨c, hc⟩ := connectors hi b
  have hgen : ∀ f : C(I, X), closeChain R c (generator R f) ∈ T := by
    intro f
    obtain ⟨q, hq, he⟩ := rectify_edge hi hr h f
    have ht := hT (anchored c q) (anchored_finite hc hq)
    rwa [anchored_edge, he, ← closeChain_generator] at ht
  have hall : ∀ u : Edges R X, closeChain R c u ∈ T := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact T.zero_mem
    | add v w hv hw => rw [map_add]; exact T.add_mem hv hw
    | single f a =>
      rw [← Finsupp.smul_single_one, map_smul]
      exact T.smul_mem a (hgen f)
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
  rw [← closeChain_cycle c hu]
  exact hall u

/-- 同一基点的可求长闭路类在加减法下封闭。
加法对应拼接，负号对应反向走过原闭路。 -/
def loopGroup (R : Type*) [CommRing R] (b : X) : AddSubgroup (ChainsMod R X) where
  carrier := {a | ∃ p : Path b b, p.length ≠ ⊤ ∧ edge R p.toContinuousMap = a}
  zero_mem' := by
    exact ⟨Path.refl b, by simp, constant_edge R b⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p.trans q, by rw [Path.length_trans]; exact ENNReal.add_ne_top.mpr ⟨hp, hq⟩,
      Singular.join R p q⟩
  neg_mem' := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.symm, by rwa [Path.length_symm], Singular.reverse R p⟩

/-- 若每个系数都来自某个整数，整数倍可由重复拼接与反向实现。
这里包括 ℤ 和所有 ZMod n。 -/
def loopModule (hR : Function.Surjective ((↑) : ℤ → R)) (b : X) :
    Submodule R (ChainsMod R X) where
  __ := loopGroup R b
  smul_mem' := by
    intro a z hz
    obtain ⟨n, rfl⟩ := hR a
    rw [Int.cast_smul_eq_zsmul]
    exact (loopGroup R b).zsmul_mem hz n

/-- 每个同调类都可由基点事先指定的一条有限长闭路表示。 -/
theorem of_class (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r)
    (hR : Function.Surjective ((↑) : ℤ → R)) (b : X) (a : H1 R X) :
    ∃ p : Path b b, p.length ≠ ⊤ ∧ loopClass R p = a := by
  have hm : a.val ∈ loopModule hR b :=
    cycles_le hi hr h b (loopModule hR b) (fun p hp => ⟨p, hp, rfl⟩) a.property
  obtain ⟨p, hp, he⟩ := hm
  exact ⟨p, hp, Subtype.ext he⟩


/-! ## 有限网与有限生成

下面使有限生成性独立于整数到系数环是否满射。
关键在于直接生成整个循环子模，避免使用 Noether 条件。
-/

variable {V : Type*}

/-- 两个网格点间的有向短边。 -/
abbrev NearPair (z : V → X) (r : ℝ) :=
  {e : V × V // dist (z e.1) (z e.2) < r / 2}

def meshArc (hi : Intrinsic X) {z : V → X} (e : NearPair z r) :
    Path (z e.val.1) (z e.val.2) :=
  (hi.path_lt e.property).choose

lemma meshArc_lt (hi : Intrinsic X) {z : V → X} (e : NearPair z r) :
    (meshArc hi e).length < ENNReal.ofReal (r / 2) :=
  (hi.path_lt e.property).choose_spec

/-- 将网格短边两端接到固定基点，得到有限个候选闭路。 -/
def meshLoop (hi : Intrinsic X) (c : ∀ z : X, Path b z) {z : V → X}
    (e : NearPair z r) : Path b b :=
  anchored c (meshArc hi e)

theorem meshLoop_finite (hi : Intrinsic X) {c : ∀ z : X, Path b z}
    (hc : ∀ z, (c z).length ≠ ⊤) {z : V → X} (e : NearPair z r) :
    (meshLoop hi c e).length ≠ ⊤ :=
  anchored_finite hc ((meshArc_lt hi e).trans ENNReal.ofReal_lt_top).ne

def meshChain (R : Type*) [CommRing R] (hi : Intrinsic X) (c : ∀ z : X, Path b z)
    {z : V → X} (e : NearPair z r) : ChainsMod R X :=
  edge R (meshLoop hi c e).toContinuousMap

abbrev meshSpan (R : Type*) [CommRing R] (hi : Intrinsic X) (c : ∀ z : X, Path b z)
    (z : V → X) (r : ℝ) :=
  Submodule.span R (Set.range (meshChain R hi c (z := z) (r := r)))

/-- 同端点且长度小于 r/2 的网格弧可互换。 -/
theorem mesh_step (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r)
    (c : ∀ z : X, Path b z) {z : V → X} {i j : V}
    (p : Path (z i) (z j)) (hp : p.length < ENNReal.ofReal (r / 2)) :
    edge R (anchored c p).toContinuousMap ∈ meshSpan R hi c z r := by
  let e : NearPair z r := ⟨(i,j), dist_lt_of_length_lt hp⟩
  have hsum := ENNReal.add_lt_add hp (meshArc_lt hi e)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
  have he : edge R (anchored c p).toContinuousMap = meshChain R hi c e := by
    unfold meshChain meshLoop
    rw [anchored_edge, anchored_edge, h.short.compare hsum]
  rw [he]
  exact Submodule.subset_span (Set.mem_range_self _)

/-- 由小段和两条连接弧拼成的网格路径长度严格小于 r/2。 -/
lemma mesh_reroute_lt {z : V → X} {a : X → V} (t : ∀ x : X, Path x (z (a x)))
    (ht : ∀ x, (t x).length < ENNReal.ofReal (r / 8)) (hr : 0 < r)
    {p : Path x y} (hp : p.length < ENNReal.ofReal (r / 8)) :
    (reroute a z t p).length < ENNReal.ofReal (r / 2) := by
  rw [reroute_length]
  have hsum := ENNReal.add_lt_add (ENNReal.add_lt_add (ht x) hp) (ht y)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  exact hsum.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

/-- 将有限长闭路分段投影到网格。在每个参数节点，网格连接弧与
到基点的弧都恰好抵消，故原闭路类属于这些网格闭路生成的子模。 -/
theorem loop_in_meshSpan (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r)
    (c : ∀ z : X, Path b z) {z : V → X} {a : X → V} (t : ∀ x : X, Path x (z (a x)))
    (ht : ∀ x, (t x).length < ENNReal.ofReal (r / 8)) {p : Path x x} (hp : p.length ≠ ⊤) :
    edge R p.toContinuousMap ∈ meshSpan R hi c z r := by
  let L := fun u => edge R (c (z (a u))).toContinuousMap - edge R (t u).toContinuousMap
  let T := meshSpan R hi c z r
  let P : I → I → Prop := fun i j =>
    L (p i) + edge R (p.subpath i j).toContinuousMap - L (p j) ∈ T
  have step : ∀ i j, (p.subpath i j).length < ENNReal.ofReal (r / 8) → P i j := by
    intro i j hij
    have ht' := mesh_step hi hr h c _ (mesh_reroute_lt t ht hr hij)
    have he : edge R (anchored c (reroute a z t (p.subpath i j))).toContinuousMap =
        L (p i) + edge R (p.subpath i j).toContinuousMap - L (p j) := by
      rw [anchored_edge, reroute, Singular.join, Singular.join, Singular.reverse]
      unfold L
      abel
    rwa [he] at ht'
  have htrans : IsTrans I P := by
    constructor
    intro i j k hij hjk
    have he : L (p i) + edge R (p.subpath i k).toContinuousMap - L (p k) =
        (L (p i) + edge R (p.subpath i j).toContinuousMap - L (p j)) +
        (L (p j) + edge R (p.subpath j k).toContinuousMap - L (p k)) := by
      rw [← split_path R p i j k]
      abel
    unfold P
    rw [he]
    exact T.add_mem hij hjk
  have hlocal : ∀ i : I, ∀ᶠ j in 𝓝 i, P i j ∧ P j i := by
    intro i
    filter_upwards [short_subpaths hp i (show 0 < r / 8 by positivity)] with j hij
    exact ⟨step i j hij, step j i (by rwa [← Path.symm_subpath p i j, Path.length_symm])⟩
  have he := PreconnectedSpace.induction₂' P hlocal htrans 0 1
  unfold P at he
  rw [Geodesic.whole_subpath, p.source, p.target, add_comm, add_sub_cancel_right] at he
  exact he

/-- 双向包含。有限网格闭路本身都是循环，因此不是只得到有限生成模的一个子模。 -/
theorem meshSpan_eq (hi : Intrinsic X) (hr : 0 < r) (h : BallTrivial R X r)
    (c : ∀ z : X, Path b z) {z : V → X} {a : X → V} (t : ∀ x : X, Path x (z (a x)))
    (ht : ∀ x, (t x).length < ENNReal.ofReal (r / 8)) :
    meshSpan R hi c z r = cyclesMod R X := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, rfl⟩
    exact (loopClass R (meshLoop hi c e)).property
  · exact cycles_le hi hr h b _ (fun _ hp => loop_in_meshSpan hi hr h c t ht hp)


/-- 在紧空间上给出实际有限个可求长闭路生成元。
网格取半径 r/8，再在每个点和所选网格点间取比这个半径短的弧。 -/
theorem finite_generators [CompactSpace X] (hi : Intrinsic X) (hr : 0 < r)
    (h : BallTrivial R X r) (b : X) :
    ∃ F : Set (Path b b), F.Finite ∧ (∀ p ∈ F, p.length ≠ ⊤) ∧
      Submodule.span R ((fun p : Path b b => edge R p.toContinuousMap) '' F) =
        cyclesMod R X := by
  obtain ⟨S, _, hfin, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ (X := X)) (show 0 < r / 8 by positivity)
  let z := fun v : S => v.val
  have hnear : ∀ x : X, ∃ v : S, dist x (z v) < r / 8 := by
    intro x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ x))
    obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, hys⟩, hxy⟩
  choose a ha using hnear
  choose t ht using fun x => hi.path_lt (ha x)
  obtain ⟨c, hc⟩ := connectors hi b
  let Q : NearPair z r → Path b b := meshLoop hi c
  have hfinite : Finite S := hfin
  refine ⟨Set.range Q, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact meshLoop_finite hi hc e
  · rw [← Set.range_comp]
    exact meshSpan_eq hi hr h c t ht

/-- 任意交换系数环的有限生成性。只需 X 非空，连通性已经蕴含在内蕴性中。 -/
theorem finite_module [Nonempty X] [CompactSpace X] (hi : Intrinsic X)
    (hr : 0 < r) (h : BallTrivial R X r) : Module.Finite R (H1 R X) := by
  obtain ⟨F, hF, _, he⟩ := finite_generators hi hr h (Classical.arbitrary X)
  apply Module.Finite.iff_fg.mpr
  rw [← he]
  exact Submodule.fg_span (hF.image _)

end BKP.Represent

namespace BKP

open Represent

variable {X : Type*} [MetricSpace X] {R : Type*} [CommRing R]

/-- 在任意指定基点处取可求长闭路代表。该结论不需要空间紧。 -/
theorem loop_of_class (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass R p = 0)
    (hR : Function.Surjective ((↑) : ℤ → R)) (b : X) (a : H1 R X) :
    ∃ p : Path b b, p.length ≠ ⊤ ∧ loopClass R p = a := by
  obtain ⟨r, hr, h⟩ := hloc
  exact of_class hi hr h hR b a

theorem loop_of_class_modTwo (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass F₂ p = 0)
    (b : X) (a : H1 F₂ X) : ∃ p : Path b b, p.length ≠ ⊤ ∧ loopClass F₂ p = a :=
  loop_of_class hi hloc ZMod.intCast_surjective b a

theorem loop_of_class_int (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass ℤ p = 0)
    (b : X) (a : H1 ℤ X) : ∃ p : Path b b, p.length ≠ ⊤ ∧ loopClass ℤ p = a :=
  loop_of_class hi hloc (fun n => ⟨n, by simp⟩) b a

variable [CompactSpace X] [Nonempty X]

theorem finite_H1 (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass R p = 0) : Module.Finite R (H1 R X) := by
  obtain ⟨r, hr, h⟩ := hloc
  exact finite_module hi hr h

/-- 模二同调不仅有限生成，所有同调类组成的集合也有限。 -/
theorem finite_H1_modTwo (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass F₂ p = 0) :
    Module.Finite F₂ (H1 F₂ X) ∧ Finite (H1 F₂ X) := by
  have hf := finite_H1 hi hloc
  exact ⟨hf, Module.finite_of_finite (R := F₂)⟩

/-- 不再预先假设存在代表。对于任意非零类，利用前面的可求长代表和
Geodesic 中的紧性定理取得该类的最短闭测地线。 -/
theorem geodesic_of_class (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass R p = 0)
    (hR : Function.Surjective ((↑) : ℤ → R)) {a : H1 R X} (ha : a ≠ 0) :
    ∃ γ : ClosedGeodesic X, loopClass R γ.path = a ∧
      ∀ {x : X} (p : Path x x), loopClass R p = a → γ.path.length ≤ p.length := by
  obtain ⟨u, hu, he⟩ := loop_of_class hi hloc hR (Classical.arbitrary X) a
  obtain ⟨r, hr, h⟩ := hloc
  have ht : BallTrivial R X r := h
  obtain ⟨γ, hγ, hmin⟩ := geodesic_minimizer hi ⟨r, hr, ht.short⟩ u hu
    (fun hz => ha (he.symm.trans hz))
  exact ⟨γ, hγ.trans he, fun p hp => hmin p (hp.trans he.symm)⟩


/-! ## 第 4 节中极小值的取得

模二同调只有有限多个类。每一非零类先取上述最短闭测地线，
然后只需在有限个类或有限个有序基中取极小值。
这也覆盖乘积目标，无须对近极小序列逐项另求长度上界。
-/

/-- 正模二秩时，同调收缩长度由某条非零闭测地线达到。 -/
theorem shortest_nonzero_modTwo (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass F₂ p = 0)
    (hrank : 0 < modTwoRank X) :
    ∃ γ : ClosedGeodesic X, loopClass F₂ γ.path ≠ 0 ∧
      ∀ {x : X} (p : Path x x), loopClass F₂ p ≠ 0 → γ.path.length ≤ p.length := by
  obtain ⟨hfinite, hclasses⟩ := finite_H1_modTwo hi hloc
  let A := {a : H1 F₂ X // a ≠ 0}
  have hn : Nontrivial (H1 F₂ X) :=
    (Module.finrank_pos_iff_of_free F₂ (H1 F₂ X)).mp hrank
  obtain ⟨a, ha⟩ := exists_ne (0 : H1 F₂ X)
  choose g hg hmin using fun u : A => geodesic_of_class hi hloc ZMod.intCast_surjective u.property
  obtain ⟨u, _, hu⟩ := Set.exists_min_image Set.univ (fun i => (g i).path.length)
    (Set.toFinite _) ⟨⟨a, ha⟩, Set.mem_univ _⟩
  refine ⟨g u, (hg u).symm ▸ u.property, ?_⟩
  intro x p hp
  let v : A := ⟨loopClass F₂ p, hp⟩
  exact (hu v (Set.mem_univ _)).trans (hmin v p rfl)

/-- 目标函数在所有可求长闭路基上取到最小值，并同时要求每个成员在其类中最短。 -/
def OptimalModTwoBasis (X : Type*) [MetricSpace X]
    (cost : (Fin (modTwoRank X) → ℝ) → ℝ) : Prop :=
  ∃ (B : Module.Basis (Fin (modTwoRank X)) F₂ (H1 F₂ X))
    (γ : Fin (modTwoRank X) → ClosedGeodesic X),
    (∀ i, loopClass F₂ (γ i).path = B i) ∧
    (∀ i {x : X} (p : Path x x), loopClass F₂ p = B i → (γ i).path.length ≤ p.length) ∧
    ∀ (D : Module.Basis (Fin (modTwoRank X)) F₂ (H1 F₂ X))
      (base : Fin (modTwoRank X) → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      cost (fun i => (γ i).len) ≤ cost (fun i => (p i).length.toReal)

/-- 有限有序基中最小化任意对非负长度逐项单调的目标函数。
辅助代数基仅用于证明有序基集合非空，不假定任何一组曲线已给出基。 -/
theorem optimal_modTwo_basis (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass F₂ p = 0)
    (cost : (Fin (modTwoRank X) → ℝ) → ℝ)
    (hcost : ∀ u v, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → cost u ≤ cost v) :
    OptimalModTwoBasis X cost := by
  obtain ⟨hfinite, hclasses⟩ := finite_H1_modTwo hi hloc
  let A := {a : H1 F₂ X // a ≠ 0}
  choose g hg hmin using fun u : A => geodesic_of_class hi hloc ZMod.intCast_surjective u.property
  let Bases := Module.Basis (Fin (modTwoRank X)) F₂ (H1 F₂ X)
  let family := fun (B : Bases) (i : Fin (modTwoRank X)) => g ⟨B i, B.ne_zero i⟩
  have hFB : Finite Bases := Finite.of_injective
    (fun B : Bases => (B : Fin (modTwoRank X) → H1 F₂ X)) DFunLike.coe_injective
  let start : Bases := Module.finBasis F₂ (H1 F₂ X)
  obtain ⟨B, _, hbest⟩ := Set.exists_min_image Set.univ
    (fun D => cost (fun i => (family D i).len)) (Set.toFinite _) ⟨start, Set.mem_univ _⟩
  refine ⟨B, family B, fun i => hg ⟨B i, B.ne_zero i⟩, ?_, ?_⟩
  · intro i x p hp
    exact hmin ⟨B i, B.ne_zero i⟩ p hp
  · intro D base p hf he
    apply (hbest D (Set.mem_univ _)).trans
    apply hcost _ _ (fun i => (family D i).len_pos.le)
    intro i
    exact ENNReal.toReal_mono (hf i) (hmin ⟨D i, D.ne_zero i⟩ (p i) (he i))

theorem shortest_sum_basis (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass F₂ p = 0) :
    OptimalModTwoBasis X (fun len => ∑ i, len i) :=
  optimal_modTwo_basis hi hloc _ (fun _ _ _ h => Finset.sum_le_sum (fun i _ => h i))

theorem shortest_product_basis (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass F₂ p = 0) :
    OptimalModTwoBasis X (fun len => ∏ i, len i) :=
  optimal_modTwo_basis hi hloc _ (fun _ _ h h' =>
    Finset.prod_le_prod₀ (fun i _ => h i) (fun i _ => h' i))

end BKP
