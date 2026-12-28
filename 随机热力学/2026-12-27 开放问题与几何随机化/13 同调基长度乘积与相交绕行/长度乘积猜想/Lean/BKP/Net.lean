module
public import BKP.Intrinsic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Connected.Clopen

@[expose] public noncomputable section
namespace BKP
open scoped Bundle ContDiff ENNReal Topology
open Set unitInterval MeasureTheory Bundle Manifold Singular Filter

/-!
# 把曲面上的闭路换成有限图中的闭路

原稿 §4 引理 5 第 2 段。用“局部可作替换”和区间连通性实现任意细分。
端点间的连接弧附着在点上，所以邻段的连接弧在链中严格抵消。
-/

open Classical

variable {X : Type*} [MetricSpace X] {x y : X}

/-- 从路径起点起算的累计弧长。 -/
def elapsed (p : Path x y) := variationOnFromTo p univ 0

theorem rect_bv {p : Path x y} (hp : p.length ≠ ⊤) :
    BoundedVariationOn p univ := by
  rwa [Path.length_eq_eVariationOn] at hp

theorem elapsed_continuous {p : Path x y} (hp : p.length ≠ ⊤) :
    Continuous (elapsed p) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((rect_bv hp).continuousAt_variationOnFromTo_iff 0 t).mpr p.continuous.continuousAt

lemma subpath_finite {p : Path x y} (hp : p.length ≠ ⊤) (s t : I) :
    (p.subpath s t).length ≠ ⊤ := by
  rw [Path.length_eq_eVariationOn] at hp
  have h (u v : I) (huv : u ≤ v) : (p.subpath u v).length ≠ ⊤ := by
    rw [length_subpath p huv, arcLength]
    exact ne_top_of_le_ne_top hp (eVariationOn.mono p (subset_univ _))
  rcases le_total s t with hst | hts
  · exact h _ _ hst
  · rw [← Path.symm_subpath, Path.length_symm]
    exact h _ _ hts

theorem elapsed_sub {p : Path x y} (hp : p.length ≠ ⊤) {s t : I} (h : s ≤ t) :
    elapsed p t - elapsed p s = (p.subpath s t).length.toReal := by
  have he := variationOnFromTo.add (rect_bv hp).locallyBoundedVariationOn
    (mem_univ (0 : I)) (mem_univ s) (mem_univ t)
  unfold elapsed
  rw [← he, add_sub_cancel_left, variationOnFromTo.eq_of_le _ _ h, univ_inter,
    length_subpath p h]
  rfl

theorem subpath_length_eq {p : Path x y} (hp : p.length ≠ ⊤) (s t : I) :
    (p.subpath s t).length = ENNReal.ofReal |elapsed p t - elapsed p s| := by
  rcases le_total s t with hst | hts
  · rw [elapsed_sub hp hst, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (subpath_finite hp s t)]
  · rw [abs_sub_comm, elapsed_sub hp hts, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (subpath_finite hp t s), ← Path.symm_subpath p t s, Path.length_symm]

theorem short_subpaths {p : Path x y} (hp : p.length ≠ ⊤) (s : I)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 s, (p.subpath s t).length < ENNReal.ofReal δ := by
  have h := ((elapsed_continuous hp).continuousAt (x := s)).sub
    (continuousAt_const (y := elapsed p s))
  filter_upwards [h.abs.eventually_lt (continuousAt_const (y := δ))
    (by simp [hδ])] with t ht
  rw [subpath_length_eq hp, ENNReal.ofReal_lt_ofReal_iff hδ]
  exact ht

/-- 原文中“非零模二同调的长度至少为 1”的直接路径表述。 -/
def UnitSystole (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a : X) (p : Path a a), p.length < 1 → loopClass F₂ p = 0

theorem short_relation (hs : UnitSystole X) {p p' : Path x y}
    (h : p.length + p'.length < 1) :
    edge F₂ p.toContinuousMap = edge F₂ p'.toContinuousMap := by
  have he := hs x (p.trans p'.symm) (by simpa only [Path.length_trans, Path.length_symm] using h)
  have he' := congrArg Subtype.val he
  change edge F₂ (p.trans p'.symm).toContinuousMap = 0 at he'
  rw [Singular.join, Singular.reverse, ← sub_eq_add_neg] at he'
  exact sub_eq_zero.mp he'

theorem short_halves (hs : UnitSystole X) {p p' : Path x y}
    (h : p.length < ENNReal.ofReal (1/2)) (h' : p'.length < ENNReal.ofReal (1/2)) :
    edge F₂ p.toContinuousMap = edge F₂ p'.toContinuousMap := by
  apply short_relation hs
  have hsum := ENNReal.add_lt_add h h'
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hsum
  norm_num at hsum
  exact hsum

/-- 任意一族端点连接弧。先沿起点连接弧倒走，再过原弧，最后去终点网格顶点。 -/
def reroute {V : Type*} (a : X → V) (z : V → X) (c : ∀ v : X, Path v (z (a v)))
    (p : Path x y) : Path (z (a x)) (z (a y)) :=
  ((c x).symm.trans p).trans (c y)

theorem reroute_chain {V : Type*} (a : X → V) (z : V → X)
    (c : ∀ v : X, Path v (z (a v))) (p : Path x y) :
    edge F₂ (reroute a z c p).toContinuousMap =
    -edge F₂ (c x).toContinuousMap + edge F₂ p.toContinuousMap + edge F₂ (c y).toContinuousMap := by
  rw [reroute, Singular.join, Singular.join, Singular.reverse]

theorem reroute_transitive {V : Type*} (a : X → V) (z : V → X)
    (c : ∀ v : X, Path v (z (a v))) (p : Path x y)
    (W : Submodule F₂ (ChainsMod F₂ X)) :
    IsTrans I (fun s t => edge F₂ (reroute a z c (p.subpath s t)).toContinuousMap ∈ W) := by
  constructor
  intro s t u hs ht
  have he :
      edge F₂ (reroute a z c (p.subpath s t)).toContinuousMap +
      edge F₂ (reroute a z c (p.subpath t u)).toContinuousMap =
      edge F₂ (reroute a z c (p.subpath s u)).toContinuousMap := by
    rw [reroute_chain, reroute_chain, reroute_chain, ← split_path F₂ p s t u]
    abel
  exact he ▸ W.add_mem hs ht

/-- 网格采用有向端点对作边标签，允许双边或自环。后面从中抽取独立子族。 -/
abbrev Near {V : Type*} (z : V → X) :=
  {e : V × V // dist (z e.1) (z e.2) < 1/2}

variable {V : Type*} {z : V → X}

def netArc (hi : Intrinsic X) (e : Near z) : Path (z e.val.1) (z e.val.2) :=
  (hi.path_lt e.property).choose

theorem netArc_lt (hi : Intrinsic X) (e : Near z) :
    (netArc hi e).length < ENNReal.ofReal (1/2) := (hi.path_lt e.property).choose_spec

def netChain (hi : Intrinsic X) (e : Near z) : ChainsMod F₂ X :=
  edge F₂ (netArc hi e).toContinuousMap

def netSpan (hi : Intrinsic X) (z : V → X) : Submodule F₂ (ChainsMod F₂ X) :=
  Submodule.span F₂ (range (netChain hi (z := z)))

theorem short_in_netSpan (hi : Intrinsic X) (hs : UnitSystole X) {v w : V}
    (p : Path (z v) (z w)) (h : p.length < ENNReal.ofReal (1/2)) :
    edge F₂ p.toContinuousMap ∈ netSpan hi z := by
  let e : Near z := ⟨(v, w), dist_lt_of_length_lt h⟩
  rw [short_halves hs h (netArc_lt hi e)]
  exact Submodule.subset_span (mem_range_self (f := netChain hi (z := z)) e)

lemma reroute_length {a : X → V} (c : ∀ v : X, Path v (z (a v))) (p : Path x y) :
    (reroute a z c p).length = (c x).length + p.length + (c y).length := by
  simp only [reroute, Path.length_trans, Path.length_symm]

lemma add_three_short {e f g : ℝ≥0∞} {r δ : ℝ}
    (he : e < ENNReal.ofReal r) (hf : f < ENNReal.ofReal δ) (hg : g < ENNReal.ofReal r)
    (hr : 0 < r) (hδ : 0 < δ) (h : r + δ + r ≤ 1/2) :
    e + f + g < ENNReal.ofReal (1/2) := by
  have hi := ENNReal.add_lt_add (ENNReal.add_lt_add he hf) hg
  rw [← ENNReal.ofReal_add hr.le hδ.le, ← ENNReal.ofReal_add (by positivity) hr.le] at hi
  exact hi.trans_le (ENNReal.ofReal_le_ofReal h)

/-- 原稿的“细分后替换”论证。每个局部替换与选定图边之差长小于一。
使用区间上的连通归纳，将有限次拼接和消去写成传递闭包。 -/
theorem loop_in_netSpan (hi : Intrinsic X) (hs : UnitSystole X)
    {a : X → V} (c : ∀ v : X, Path v (z (a v))) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1/4)
    {p : Path x x} (hp : p.length ≠ ⊤)
    (hc : ∀ s : I, (c (p s)).length < ENNReal.ofReal r) :
    (loopClass F₂ p : ChainsMod F₂ X) ∈ netSpan hi z := by
  let P : I → I → Prop := fun s t =>
    edge F₂ (reroute a z c (p.subpath s t)).toContinuousMap ∈ netSpan hi z
  let δ := 1/2 - 2*r
  have hδ : 0 < δ := by unfold δ; linarith
  have step (s t : I) (h : (p.subpath s t).length < ENNReal.ofReal δ) : P s t := by
    apply short_in_netSpan hi hs
    rw [reroute_length]
    exact add_three_short (hc s) h (hc t) hr hδ (by unfold δ; linarith)
  have localStep : ∀ s : I, ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    intro s
    filter_upwards [short_subpaths hp s hδ] with t h
    exact ⟨step s t h, step t s (by rwa [← Path.symm_subpath p s t, Path.length_symm])⟩
  have h := PreconnectedSpace.induction₂' P localStep
    (reroute_transitive a z c p (netSpan hi z)) 0 1
  have hp' : (p.subpath 0 1).toContinuousMap = p.toContinuousMap := by
    ext u
    change p (Icc.convexComb 0 1 u) = p u
    simp
  unfold P at h
  rw [reroute_chain, hp'] at h
  have he : edge F₂ (c (p 0)).toContinuousMap = edge F₂ (c (p 1)).toContinuousMap := by
    conv_lhs => rw [p.source]
    conv_rhs => rw [p.target]
  rw [he, add_comm (-_), add_assoc, neg_add_cancel, add_zero] at h
  exact h

end BKP
