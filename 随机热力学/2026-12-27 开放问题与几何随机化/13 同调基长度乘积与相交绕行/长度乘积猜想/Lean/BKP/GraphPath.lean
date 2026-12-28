module

public import BKP.Graph
public import BKP.Intrinsic
public import Mathlib.Algebra.Field.ZMod

/-!
# 第二节和第四节之间的桥：变换系数、给图圈接上实际路径

边标签记录各条平行边。关联矩阵沿用 Graph.lean 的首端加一、末端减一约定。
奇异边的边界使用相反约定，不影响核。
-/

@[expose] public section
noncomputable section
open Finset Module BKP.Singular
open scoped BigOperators ENNReal

namespace BKP.Graph.Multi
variable {V E X : Type*} [Fintype E]

section Coefficients
variable [DecidableEq V]

/-- 任意交换环系数的关联映射。 -/
def incidence (G : Multi V E) (R : Type*) [CommRing R] : (E → R) →ₗ[R] (V → R) where
  toFun x v := ∑ e, x e * ((if G.src e = v then (1 : R) else 0) -
      (if G.dst e = v then 1 else 0))
  map_add' x y := by ext v; simp [add_mul, sum_add_distrib]
  map_smul' a x := by ext v; simp [mul_assoc, Finset.mul_sum]

/-- 全图圈空间。 -/
def cycles (G : Multi V E) (R : Type*) [CommRing R] : Submodule R (E → R) :=
  LinearMap.ker (G.incidence R)

/-- 仅保留 s 中的边，仍用原图的边标签。 -/
def cyclesOn (G : Multi V E) (R : Type*) [CommRing R] (s : Finset E) :
    Submodule R (E → R) where
  carrier := {x | x ∈ G.cycles R ∧ ∀ i, i ∉ s → x i = 0}
  zero_mem' := ⟨(G.cycles R).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(G.cycles R).add_mem hx.1 hy.1, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨(G.cycles R).smul_mem _ hx.1, fun i hi => by simp [hx.2 i hi]⟩

lemma mem_cycles (G : Multi V E) {R : Type*} [CommRing R] (x : E → R) :
    x ∈ G.cycles R ↔ ∀ v, ∑ e, x e * ((if G.src e = v then (1 : R) else 0) -
      (if G.dst e = v then 1 else 0)) = 0 := by
  rw [cycles, LinearMap.mem_ker, funext_iff]
  rfl

lemma mem_cyclesOn (G : Multi V E) {R : Type*} [CommRing R]
    (s : Finset E) (x : E → R) :
    x ∈ G.cyclesOn R s ↔ x ∈ G.cycles R ∧ ∀ i, i ∉ s → x i = 0 := Iff.rfl

end Coefficients

section Paths
variable [MetricSpace X]

/-- 每个顶点给定位置，每条边给定一条真实拓扑路径。 -/
def pathMap (G : Multi V E) (R : Type*) [CommRing R] (pos : V → X)
    (p : ∀ e, Path (pos (G.src e)) (pos (G.dst e))) :
    (E → R) →ₗ[R] ChainsMod R X where
  toFun x := ∑ e, x e • edge R (p e).toContinuousMap
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma pathMap_apply (G : Multi V E) (R : Type*) [CommRing R] (pos : V → X)
    (p : ∀ e, Path (pos (G.src e)) (pos (G.dst e))) (x : E → R) :
    G.pathMap R pos p x = ∑ e, x e • edge R (p e).toContinuousMap := rfl

end Paths


section FieldRank
variable [DecidableEq V]

def delta (R : Type*) [CommRing R] (v : V) : V → R :=
  fun w => if v = w then 1 else 0

def vector (G : Multi V E) (R : Type*) [CommRing R] (e : E) : V → R :=
  delta R (G.src e) - delta R (G.dst e)

lemma incidence_sum (G : Multi V E) (R : Type*) [CommRing R] (x : E → R) :
    G.incidence R x = ∑ e, x e • G.vector R e := by
  funext v
  simp [incidence, vector, delta, Finset.sum_apply]

lemma incidence_single (G : Multi V E) (R : Type*) [CommRing R] [DecidableEq E] (e : E) :
    G.incidence R (Pi.single e 1) = G.vector R e := by
  rw [G.incidence_sum, sum_eq_single e]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

def evaluate (R : Type*) [CommRing R] [Fintype V] (p : V → R) :
    (V → R) →ₗ[R] R where
  toFun y := ∑ i, p i * y i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

omit [Fintype E] in
lemma eval_delta (R : Type*) [CommRing R] [Fintype V] (p : V → R) (v : V) :
    evaluate R p (delta R v) = p v := by
  change ∑ i, p i * delta R v i = _
  rw [sum_eq_single v]
  · simp [delta]
  · intro i _ hi
    simp [delta, hi.symm]
  · simp

lemma potential_sum (G : Multi V E) [Fintype V] {R : Type*} [CommRing R]
    {x : E → R} (hx : x ∈ G.cycles R) (p : V → R) :
    ∑ e, x e * (p (G.src e) - p (G.dst e)) = 0 := by
  have h := congrArg (evaluate R p) (show G.incidence R x = 0 from hx)
  simpa [G.incidence_sum, vector, eval_delta] using h

/-- 换域时不直接转送原系数（例如整数 2 在模二中会消失）。
    若某条边在一个域中能承载非零圈流，则另一域中删去该边后的关联像
    必须含其列。否则两个端点由一个二值势隔开，原圈流在这个割上不守恒。 -/
theorem transfer_pivot (G : Multi V E) [Fintype V] {R : Type*} [Field R]
    (K : Type*) [Field K] {s : Finset E} {x : E → R} (hx : x ∈ G.cyclesOn R s)
    {a : E} (ha : x a ≠ 0) :
    ∃ y ∈ G.cyclesOn K s, y a = 1 := by
  classical
  let S : Submodule K (E → K) :=
    { carrier := {y | ∀ i, i ∉ s.erase a → y i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by intro u v hu hv i hi; simp [hu i hi, hv i hi]
      smul_mem' := by intro r u hu i hi; simp [hu i hi] }
  let W := S.map (G.incidence K)
  have hsa : a ∈ s := Classical.byContradiction fun h => ha (hx.2 a h)
  have him : G.vector K a ∈ W := by
    by_contra hn
    let p : V → R := fun v => if delta K (G.src a) - delta K v ∈ W then 1 else 0
    have hs : p (G.src a) = 1 := by simp [p]
    have ht : p (G.dst a) = 0 := by
      change delta K (G.src a) - delta K (G.dst a) ∉ W at hn
      simp [p, hn]
    have h := G.potential_sum hx.1 p
    rw [sum_eq_single a] at h
    · simp [hs,ht,ha] at h
    · intro i _ hia
      by_cases hi : i ∈ s
      · have hcol : delta K (G.src i) - delta K (G.dst i) ∈ W := by
          refine ⟨Pi.single i 1, ?_, G.incidence_single K i⟩
          intro j hj
          exact Pi.single_eq_of_ne (by rintro rfl; exact hj (mem_erase.mpr ⟨hia,hi⟩)) _
        have he : delta K (G.src a) - delta K (G.src i) ∈ W ↔
            delta K (G.src a) - delta K (G.dst i) ∈ W := by
          constructor
          · intro h'
            simpa only [sub_add_sub_cancel] using W.add_mem h' hcol
          · intro h'
            simpa only [sub_sub_sub_cancel_right] using W.sub_mem h' hcol
        simp [p, he]
      · simp [hx.2 i hi]
    · simp
  obtain ⟨z,hz,hz'⟩ := him
  have hz0 : z a = 0 := hz a (notMem_erase _ _)
  refine ⟨Pi.single a 1 - z, ⟨?_, ?_⟩, by simp [hz0]⟩
  · change G.incidence K (Pi.single a 1 - z) = 0
    rw [map_sub, G.incidence_single, hz', sub_self]
  · intro i hi
    have hn : i ≠ a := by rintro rfl; contradiction
    have he : z i = 0 := hz i (fun h => hi (mem_erase.mp h).2)
    simp [Pi.single_eq_of_ne hn, he]

lemma pivot_rank (G : Multi V E) [DecidableEq E] {R : Type*} [Field R]
    {s : Finset E} {a : E} {x : E → R} (hx : x ∈ G.cyclesOn R s) (ha : x a ≠ 0) :
    finrank R (G.cyclesOn R s) = finrank R (G.cyclesOn R (s.erase a)) + 1 := by
  have hn : x ∉ G.cyclesOn R (s.erase a) := fun h => ha (h.2 _ (notMem_erase _ _))
  have he : G.cyclesOn R s = G.cyclesOn R (s.erase a) ⊔ Submodule.span R {x} := by
    refine le_antisymm ?_ (sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
    · intro y hy
      refine Submodule.mem_sup.mpr ⟨y - (y a / x a) • x, ⟨?_, ?_⟩,
        (y a / x a) • x, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩, sub_add_cancel _ _⟩
      · exact (G.cycles R).sub_mem hy.1 ((G.cycles R).smul_mem _ hx.1)
      · intro i hi
        by_cases h : i = a
        · subst i; simp [div_mul_cancel₀ _ ha]
        · have his : i ∉ s := fun h' => hi (mem_erase.mpr ⟨h,h'⟩)
          simp [hx.2 i his, hy.2 i his]
    · intro y hy
      exact ⟨hy.1, fun i hi => hy.2 _ (fun h => hi (mem_erase.mp h).2)⟩
  rw [he, Submodule.finrank_sup_span_singleton hn]

variable [Fintype V]

/-- 对任何保留边集、任何两个域，图关联核秩相同。 -/
theorem finrank_change (G : Multi V E) (R K : Type*) [Field R] [Field K] (s : Finset E) :
    finrank R (G.cyclesOn R s) = finrank K (G.cyclesOn K s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hz : G.cyclesOn R s = ⊥
    · have hz' : G.cyclesOn K s = ⊥ := by
        apply le_bot_iff.mp
        intro x hx
        rw [Submodule.mem_bot]
        funext i
        by_contra h
        obtain ⟨y,hy,hy'⟩ := G.transfer_pivot R hx h
        rw [hz, Submodule.mem_bot] at hy
        simp [hy] at hy'
      rw [hz,hz',finrank_bot,finrank_bot]
    obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hz
    obtain ⟨a,ha⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx' (funext h)
    have hsa : a ∈ s := Classical.byContradiction fun h => ha (hx.2 a h)
    obtain ⟨y,hy,hy'⟩ := G.transfer_pivot K hx ha
    rw [G.pivot_rank hx ha, G.pivot_rank hy (show y a ≠ 0 by simp [hy']),
      ih _ (Finset.erase_ssubset hsa)]

theorem finrank_cyclesOn (G : Multi V E) (R : Type*) [Field R] (s : Finset E) :
    finrank R (G.cyclesOn R s) = finrank ℚ (G.onEdges s) := by
  have he : G.cyclesOn ℚ s = G.onEdges s := by
    ext x
    rw [G.mem_cyclesOn, G.mem_cycles, G.mem_onEdges, ← kept_edges, mem_kept]
    apply and_congr_left'
    rw [funext_iff]
    simp [boundary_apply, Finset.sum_apply, col, atOne]
  rw [← he, G.finrank_change R ℚ]

omit [Fintype V] in
@[simp] lemma cyclesOn_univ (G : Multi V E) (R : Type*) [CommRing R] :
    G.cyclesOn R univ = G.cycles R := by
  ext x
  simp [G.mem_cyclesOn]

theorem finrank_cycles (G : Multi V E) (R : Type*) [Field R] :
    finrank R (G.cycles R) = G.rank := by
  rw [← G.cyclesOn_univ R, G.finrank_cyclesOn R, onEdges, cutSpace, kept_univ, inf_top_eq]
  rfl

end FieldRank


section Connectivity
variable [DecidableEq V] [DecidableEq E]

/-- 二正则连通支撑不允许提前闭合成真子圈。若一个子流已在某点经过，
    它已用满该点全部的两个端位。沿边传播后，全部端位都已使用。 -/
theorem simple_support (G : Multi V E) {s : Finset E} (hs : G.SimpleCycle s)
    {x : Vec E} (hx : x ∈ G.space) (hsub : edges x ⊆ s) (hne : (edges x).Nonempty) :
    edges x = s := by
  have hvsub : G.vertices (edges x) ⊆ G.vertices s := by
    intro v hv
    obtain ⟨e,he⟩ := G.vertex_edge hv
    obtain ⟨he',hv'⟩ := mem_filter.mp he
    rcases hv' with rfl | rfl
    · exact G.src_mem (hsub he')
    · exact G.dst_mem (hsub he')
  have full (v : V) (hv : v ∈ G.vertices (edges x)) :
      ((edges x).filter fun i => G.src i = v) = s.filter (fun i => G.src i = v) ∧
      ((edges x).filter fun i => G.dst i = v) = s.filter (fun i => G.dst i = v) := by
    have hd := G.flow_degree hx v hv
    have htot := hs.2.2 v (hvsub hv)
    unfold degree at hd htot
    have h1 := Finset.filter_subset_filter (fun i => G.src i = v) hsub
    have h2 := Finset.filter_subset_filter (fun i => G.dst i = v) hsub
    have hc1 := card_le_card h1
    have hc2 := card_le_card h2
    exact ⟨eq_of_subset_of_card_le h1 (by omega), eq_of_subset_of_card_le h2 (by omega)⟩
  have use_all (i : E) (hi : i ∈ s) (h : G.src i ∈ G.vertices (edges x)) :
      i ∈ edges x := by
    have hm : i ∈ s.filter (fun j => G.src j = G.src i) := mem_filter.mpr ⟨hi,rfl⟩
    rw [← (full _ h).1] at hm
    exact (mem_filter.mp hm).1
  have closed (i : E) (hi : i ∈ s) :
      G.src i ∈ G.vertices (edges x) ↔ G.dst i ∈ G.vertices (edges x) := by
    refine ⟨fun h => G.dst_mem (use_all i hi h), ?_⟩
    intro h
    have hm : i ∈ s.filter (fun j => G.dst j = G.dst i) := mem_filter.mpr ⟨hi,rfl⟩
    rw [← (full _ h).2] at hm
    exact G.src_mem (mem_filter.mp hm).1
  obtain ⟨e,he⟩ := hne
  refine Finset.Subset.antisymm hsub ?_
  intro i hi
  exact use_all i hi (hs.2.1 (fun v => v ∈ G.vertices (edges x)) closed
    _ (G.src_mem (hsub he)) _ (G.src_mem hi) (G.src_mem he))

end Connectivity

section Realization
variable [DecidableEq V] [MetricSpace X]
variable (G : Multi V E) (z : E → ℤ)
variable (pos : V → X) (p : ∀ e, Path (pos (G.src e)) (pos (G.dst e)))

/-- 在 s 上选取的边的有向净端点。 -/
def imbalance (s : Finset E) : Vec V := ∑ e ∈ s, (z e : ℚ) • G.col e

/-- 一个真实拓扑路径同时实现所选边的起讫点、长度和链。
    路径的选择与系数环无关。 -/
structure Realizes (s : Finset E) (u v : V) (q : Path (pos u) (pos v)) : Prop where
  ends : G.imbalance z s = atOne u - atOne v
  length : q.length = ∑ e ∈ s, (p e).length
  chain : ∀ (R : Type) [CommRing R],
    edge R q.toContinuousMap = ∑ e ∈ s, (z e : R) • edge R (p e).toContinuousMap

omit [Fintype E] in
lemma single_route (e : E) (he : z e = 1 ∨ z e = -1) :
    ∃ u v : V, ∃ q : Path (pos u) (pos v),
      (z e : ℚ) • G.col e = atOne u - atOne v ∧
      q.length = (p e).length ∧
      (∀ (R : Type) [CommRing R], edge R q.toContinuousMap =
        (z e : R) • edge R (p e).toContinuousMap) ∧
      (u = G.src e ∨ u = G.dst e) := by
  rcases he with h | h
  · refine ⟨G.src e, G.dst e, p e, ?_, rfl, ?_, Or.inl rfl⟩
    · simp [col,h]
    · intro R _
      simp [h]
  · refine ⟨G.dst e, G.src e, (p e).symm, ?_, Path.length_symm _, ?_, Or.inr rfl⟩
    · simp [col,h]
    · intro R _
      simp [h, BKP.Singular.reverse]

variable [DecidableEq E]

omit [Fintype E] in
lemma prepend {e : E} {s : Finset E} {u v w : V}
    {q : Path (pos u) (pos v)} {r : Path (pos v) (pos w)}
    (hf : e ∉ s)
    (he : (z e : ℚ) • G.col e = atOne u - atOne v)
    (hl : q.length = (p e).length)
    (hc : ∀ (R : Type) [CommRing R], edge R q.toContinuousMap =
      (z e : R) • edge R (p e).toContinuousMap)
    (ht : G.Realizes z pos p s v w r) :
    G.Realizes z pos p (insert e s) u w (q.trans r) := by
  constructor
  · rw [imbalance, sum_insert hf, he, ← imbalance, ht.ends, sub_add_sub_cancel]
  · rw [Path.length_trans, hl, ht.length, sum_insert hf]
  · intro R _
    rw [BKP.Singular.join, hc, ht.chain, sum_insert hf]

omit [Fintype E] in
/-- 从供给点出发，每次删去一条有正流出的边。到达需求点就停止。
    这里先允许留下若干未走过的闭支撑，随后由二正则连通性排除。 -/
lemma extract_route (s : Finset E) (u v : V) (hz : ∀ e ∈ s, z e = 1 ∨ z e = -1)
    (h : G.imbalance z s = atOne u - atOne v) :
    ∃ D ⊆ s, ∃ q : Path (pos u) (pos v), G.Realizes z pos p D u v q := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases huv : u = v
    · subst u
      refine ⟨∅, Finset.empty_subset _, Path.refl _, ?_, ?_, ?_⟩
      · simp [imbalance]
      · simp
      · intro R _
        rw [sum_empty]
        exact BKP.Singular.constant_edge R (pos v)
    have hpos : 0 < ∑ e ∈ s, (z e : ℚ) * G.col e u := by
      have hu := congrFun h u
      simp only [imbalance, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        atOne_self, atOne_ne (Ne.symm huv)] at hu
      rw [hu]
      norm_num
    obtain ⟨e,he,hue⟩ : ∃ i ∈ s, 0 < (z i : ℚ) * G.col i u := by
      by_contra! hno
      exact hpos.not_ge (Finset.sum_nonpos hno)
    obtain ⟨a,b,q,heq,hl,hc,_⟩ := G.single_route z pos p _ (hz e he)
    have hau : a = u := by
      by_contra hne
      have hu := congrFun heq u
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, atOne_ne hne] at hu
      rw [hu] at hue
      by_cases hbu : b = u
      · norm_num [hbu] at hue
      · simp [atOne_ne hbu] at hue
    subst a
    have hnext : G.imbalance z (s.erase e) = atOne b - atOne v := by
      have hsplit : (z e : ℚ) • G.col e + G.imbalance z (s.erase e) = G.imbalance z s :=
        add_sum_erase _ (fun i => (z i : ℚ) • G.col i) he
      rw [heq,h] at hsplit
      exact add_left_cancel (hsplit.trans (sub_add_sub_cancel _ _ _).symm)
    obtain ⟨D,hD,r,hr⟩ := ih _ (erase_ssubset he) b
      (fun i hi => hz i (mem_erase.mp hi).2) hnext
    refine ⟨insert e D, insert_subset he (hD.trans (erase_subset _ _)), q.trans r, ?_⟩
    exact G.prepend z pos p (fun h => notMem_erase _ _ (hD h)) heq hl hc hr

end Realization

section Loops
variable [DecidableEq V] [DecidableEq E] [MetricSpace X]

omit [DecidableEq E] in
lemma imbalance_support (G : Multi V E) {z : E → ℤ} (hz : z ∈ G.cyclesZ) :
    G.imbalance z (intEdges z) = 0 := by
  have h : G.boundary (rational z) = 0 := (G.mem_cyclesZ z).mp hz
  rw [imbalance, Finset.sum_subset (Finset.subset_univ _)]
  · exact h
  · intro e _ he
    simp [intEdges] at he
    simp [he]

lemma no_early_return (G : Multi V E) {z : E → ℤ} {u : V} {pos : V → X}
    {p : ∀ e, Path (pos (G.src e)) (pos (G.dst e))}
    {D : Finset E} {q : Path (pos u) (pos u)} (h : G.Realizes z pos p D u u q)
    (hs : G.SimpleCycle (intEdges z)) (hD : D ⊆ intEdges z) (hne : D.Nonempty) :
    D = intEdges z := by
  let f : Vec E := fun i => if i ∈ D then (z i : ℚ) else 0
  have hsup : edges f = D := by
    ext i
    by_cases hi : i ∈ D
    · have hzi : z i ≠ 0 := (mem_filter.mp (hD hi)).2
      simp [f,hi,hzi]
    · simp [f,hi]
  have hf : f ∈ G.space := by
    change G.boundary f = 0
    rw [boundary_apply, ← Finset.sum_subset (Finset.subset_univ D)]
    · have heq : ∑ e ∈ D, f e • G.col e = G.imbalance z D :=
        sum_congr rfl (fun e he => by simp [f,he])
      rw [heq, h.ends, sub_self]
    · intro i _ hi
      simp [f,hi]
  rw [← hsup]
  exact G.simple_support hs hf (hsup ▸ hD) (hsup ▸ hne)

/-- 任意连通二正则支撑上的带符号单位整数圈都由一条闭路实现。
    各边可相交或折返，长度等式仍是路径长度按参数计重的等式。
    所选路径同时适用于整数、模二及任意小交换环。 -/
theorem realize_signed (G : Multi V E) (pos : V → X)
    (p : ∀ e, Path (pos (G.src e)) (pos (G.dst e)))
    (z : E → ℤ) (hz : z ∈ G.cyclesZ) (hs : G.SimpleCycle (intEdges z))
    (hunit : ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) :
    ∃ v ∈ G.vertices (intEdges z), ∃ q : Path (pos v) (pos v),
      q.length = (∑ e ∈ intEdges z, (p e).length) ∧
      ∀ (R : Type) [CommRing R], edge R q.toContinuousMap =
        G.pathMap R pos p (fun e => (z e : R)) := by
  have signs (i : E) (hi : i ∈ intEdges z) : z i = 1 ∨ z i = -1 :=
    (hunit i).resolve_left (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := hs.1
  obtain ⟨u,v,q,heq,hl,hc,hu⟩ := G.single_route z pos p _ (signs e he)
  have hbal : G.imbalance z ((intEdges z).erase e) = atOne v - atOne u := by
    have hsplit : (z e : ℚ) • G.col e + G.imbalance z ((intEdges z).erase e)
        = G.imbalance z (intEdges z) := add_sum_erase _ (fun i => (z i : ℚ) • G.col i) he
    rw [heq, G.imbalance_support hz] at hsplit
    apply add_left_cancel
    exact hsplit.trans (by rw [sub_add_sub_cancel,sub_self])
  obtain ⟨D,hD,r,hr⟩ := G.extract_route z pos p _ _ _
    (fun i hi => signs i (mem_erase.mp hi).2) hbal
  have hreal := G.prepend z pos p (fun h => notMem_erase _ _ (hD h)) heq hl hc hr
  have hall := G.no_early_return hreal hs (insert_subset he (hD.trans (erase_subset _ _)))
    (insert_nonempty _ _)
  rw [hall] at hreal
  have hstart : u ∈ G.vertices (intEdges z) := by
    rcases hu with rfl | rfl
    · exact G.src_mem he
    · exact G.dst_mem he
  refine ⟨u,hstart,q.trans r,hreal.length,?_⟩
  intro R _
  rw [hreal.chain R, G.pathMap_apply]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [intEdges] at hi
  simp [hi]

end Loops

section Reduction
variable [DecidableEq V]

/-- 将整数边流映到任意交换环的圈空间。 -/
def reduceCycle (G : Multi V E) (R : Type*) [CommRing R] (z : G.cyclesZ) :
    G.cycles R := by
  refine ⟨fun e => (z.val e : R), (G.mem_cycles _).mpr ?_⟩
  intro v
  have h := congrArg (Int.castRingHom R) (z.property v)
  simpa using h

@[simp] lemma reduceCycle_apply (G : Multi V E) (R : Type*) [CommRing R]
    (z : G.cyclesZ) (e : E) :
    (G.reduceCycle R z : E → R) e = (z.val e : R) := rfl

/-- 整数基的支撑在任何域中保持，因为每个非零坐标均为 1 或 -1。 -/
lemma reduce_support (G : Multi V E) (R : Type*) [Field R] [DecidableEq R] (z : G.cyclesZ)
    (hz : ∀ e, z.val e = 0 ∨ z.val e = 1 ∨ z.val e = -1) :
    univ.filter (fun i => (G.reduceCycle R z : E → R) i ≠ 0) = intEdges z.val := by
  ext i
  rw [intEdges, mem_filter, mem_filter, reduceCycle_apply]
  rcases hz i with h | h | h <;> simp [h]

/-- 单位三角坐标给出任意域上的线性无关性。 -/
lemma reduced_independent (G : Multi V E) (R : Type*) [Field R] {n : ℕ}
    (P : Fin n → G.cyclesZ) (mark : Fin n → E)
    (diag : ∀ i, (P i : E → ℤ) (mark i) = 1)
    (tri : ∀ i j, i < j → (P j : E → ℤ) (mark i) = 0) :
    LinearIndependent R (fun i => G.reduceCycle R (P i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro y hy i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrArg (fun z : G.cycles R => z.val (mark i)) hy
    change (↑(∑ j, y j • G.reduceCycle R (P j)) : E → R) (mark i) = 0 at h
    rw [Submodule.coe_sum, Finset.sum_apply, sum_eq_single i] at h
    · simpa [Submodule.coe_smul_of_tower, diag] using h
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj | hj
      · simp [ih j hj]
      · simp [tri i j hj]
    · simp

variable [Fintype V]

/-- 图消元的整数圈基逐坐标换到 R 后仍是一组基。R 可为模二域。 -/
theorem reduce_basis (G : Multi V E) (R : Type*) [Field R] {n : ℕ}
    (P : Module.Basis (Fin n) ℤ G.cyclesZ) (mark : Fin n → E)
    (diag : ∀ i, (P i : E → ℤ) (mark i) = 1)
    (tri : ∀ i j, i < j → (P j : E → ℤ) (mark i) = 0) :
    ∃ Q : Module.Basis (Fin n) R (G.cycles R), ∀ i, Q i = G.reduceCycle R (P i) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  have hcard : Fintype.card (Fin n) = finrank R (G.cycles R) := by
    rw [G.finrank_cycles, ← G.integer_rank, Module.finrank_eq_card_basis P]
  have hlin := G.reduced_independent R P mark diag tri
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hlin hcard, ?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end Reduction


section Final
variable [Fintype V] [DecidableEq V] [DecidableEq E] [MetricSpace X]

/-- 图引理的几何版本。给定任意顶点位置和各边的实际路径，得到一组域系数的
    图圈基，各由单条闭路径实现。长度按走过的边计重，允许无限长。 -/
theorem realized_basis (G : Multi V E) (R : Type) [Field R] [DecidableEq R]
    (pos : V → X) (p : ∀ e, Path (pos (G.src e)) (pos (G.dst e)))
    (d c : E → ℝ) (hd : ∀ i, 0 < d i) (hc : ∀ i, 0 ≤ c i) (hr : 0 < G.rank) :
    ∃ (Q : Module.Basis (Fin G.rank) R (G.cycles R))
      (mark : Fin G.rank → E) (s : Fin G.rank → Finset E)
      (v : Fin G.rank → V) (q : ∀ i, Path (pos (v i)) (pos (v i))),
      Function.Injective mark ∧
      (∀ i, G.SimpleCycle (s i)) ∧
      (∀ i, s i = univ.filter (fun e => (Q i : E → R) e ≠ 0)) ∧
      (∀ i, (Q i : E → R) (mark i) = 1) ∧
      (∀ i j, i < j → (Q j : E → R) (mark i) = 0) ∧
      (∀ i, (q i).length = ∑ e ∈ s i, (p e).length) ∧
      (∀ i, edge R (q i).toContinuousMap = G.pathMap R pos p (Q i)) ∧
      (∑ i, (∑ e ∈ s i, d e) * c (mark i)) ≤
        2 * logFactor G.rank * ∑ e, d e * c e := by
  have hZ := G.weighted_cycle_basis d c hd hc (by rwa [G.integer_rank])
  rw [G.integer_rank] at hZ
  obtain ⟨P,m,hm,hs,hu,hdiag,htri,hbound⟩ := hZ
  obtain ⟨Q,hQ⟩ := G.reduce_basis R P m hdiag htri
  have each (i : Fin G.rank) : ∃ v : V, ∃ q : Path (pos v) (pos v),
      q.length = (∑ e ∈ intEdges (P i), (p e).length) ∧
      edge R q.toContinuousMap = G.pathMap R pos p (Q i) := by
    obtain ⟨v,_,q,hq,he⟩ := G.realize_signed pos p _ (P i).property (hs i) (hu i)
    refine ⟨v,q,hq,?_⟩
    rw [hQ]
    exact he R
  choose v q hlen hch using each
  refine ⟨Q,m,fun i => intEdges (P i),v,q,hm,hs,?_,?_,?_,hlen,hch,hbound⟩
  · intro i
    rw [hQ, G.reduce_support R _ (hu i)]
  · intro i
    simp [hQ, hdiag]
  · intro i j hij
    simp [hQ, htri i j hij]

/-- 第四节构造网格时用的无权版本。 -/
theorem realized_sum_basis (G : Multi V E) (R : Type) [Field R]
    (pos : V → X) (p : ∀ e, Path (pos (G.src e)) (pos (G.dst e)))
    (d : E → ℝ) (hd : ∀ i, 0 < d i) (hp : ∀ i, (p i).length ≤ ENNReal.ofReal (d i))
    (hr : 0 < G.rank) :
    ∃ (Q : Module.Basis (Fin G.rank) R (G.cycles R))
      (v : Fin G.rank → V) (q : ∀ i, Path (pos (v i)) (pos (v i))),
      (∀ i, edge R (q i).toContinuousMap = G.pathMap R pos p (Q i)) ∧
      ∑ i, (q i).length ≤ ENNReal.ofReal (2 * logFactor G.rank * ∑ e, d e) := by
  classical
  obtain ⟨Q,_,s,v,q,_,_,_,_,_,hlen,hch,hbound⟩ :=
    G.realized_basis R pos p d (fun _ => 1) hd (fun _ => zero_le_one) hr
  simp only [mul_one] at hbound
  refine ⟨Q,v,q,hch,?_⟩
  apply le_trans _ (ENNReal.ofReal_le_ofReal hbound)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun e _ => (hd e).le)]
  refine sum_le_sum fun i _ => ?_
  rw [hlen, ENNReal.ofReal_sum_of_nonneg (fun e _ => (hd e).le)]
  exact sum_le_sum fun e _ => hp e

end Final

end BKP.Graph.Multi
