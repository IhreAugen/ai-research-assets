module

public import BKP.Net
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# 同一非零同调类中的最短代表是闭测地线

本文件只使用紧度量空间、内蕴距离及短闭路在指定系数环中同调为零。
极小化时保留自由移动的基点和同调类，不要求曲面已配备法坐标。
采用最小 Lipschitz 常数的紧化。累计弧长重参数化表明它恰为最短长度，
再通过替换短弧证明局部等距，包括跨过参数缝的短弧。
-/

@[expose] public noncomputable section

open scoped ENNReal NNReal Topology
open Set unitInterval Filter
open BKP.Singular

namespace BKP.Geodesic

variable {X : Type*} [MetricSpace X] {x y : X} {R : Type*} [CommRing R]

/-- K 是沿参数每单位时间的行走距离上界。 -/
def Speed (K : ℝ) (f : I → X) : Prop :=
  ∀ s t, dist (f s) (f t) ≤ K * dist s t

lemma Speed.lipschitz {K : ℝ} {f : I → X} (h : Speed K f) (hK : 0 ≤ K) :
    LipschitzWith ⟨K, hK⟩ f :=
  lipschitzWith_iff_dist_le_mul.mpr h

/-- 时间段的速度上界也控制弧长。对任意分割加总，右侧望远镜消去。 -/
theorem Speed.arc {K : ℝ} {f : I → X} (h : Speed K f) (hK : 0 ≤ K) (s t : I) :
    arcLength f s t ≤ ENNReal.ofReal (K * ((t : ℝ) - s)) := by
  unfold arcLength
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hs⟩⟩
  have hi (i : ℕ) : (u i : ℝ) ≤ u (i + 1) := hu (Nat.le_succ i)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (K * ((u (i+1) : ℝ) - u i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hi i))]
        using h (u (i + 1)) (u i)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, K * ((u (i+1) : ℝ) - u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => mul_nonneg hK (sub_nonneg.mpr (hi i))
    _ = ENNReal.ofReal (K * ((u n : ℝ) - u 0)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i : ℝ))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub (hs n).2 (hs 0).1) hK)

theorem Speed.length {K : ℝ} {p : Path x y} (h : Speed K p) (hK : 0 ≤ K) :
    p.length ≤ ENNReal.ofReal K := by
  simpa [Path.length] using h.arc hK 0 1

theorem Speed.interval {K : ℝ} {p : Path x y} (h : Speed K p) (hK : 0 ≤ K)
    {s t : I} (hst : s ≤ t) :
    (p.subpath s t).length ≤ ENNReal.ofReal (K * ((t : ℝ) - s)) := by
  rw [length_subpath p hst]
  exact h.arc hK _ _

lemma elapsed_zero (p : Path x y) : elapsed p 0 = 0 := by
  simp [elapsed, variationOnFromTo.self]

lemma elapsed_one {p : Path x y} (hf : p.length ≠ ⊤) : elapsed p 1 = p.length.toReal := by
  have h := elapsed_sub hf (show (0 : I) ≤ 1 from zero_le_one)
  rw [elapsed_zero, sub_zero, length_subpath p zero_le_one] at h
  exact h

lemma elapsed_mono {p : Path x y} (hf : p.length ≠ ⊤) : Monotone (elapsed p) := by
  intro s t h
  exact sub_nonneg.mp ((elapsed_sub hf h).symm ▸ ENNReal.toReal_nonneg)

lemma dist_le_elapsed {p : Path x y} (hf : p.length ≠ ⊤) (s t : I) :
    dist (p s) (p t) ≤ |elapsed p t - elapsed p s| := by
  have h := (p.subpath s t).edist_le_length
  rw [subpath_length_eq hf, edist_dist, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h
  exact h

/-- 把累计长度归一化到参数区间。允许原路径含任意多段停顿。 -/
def clock {p : Path x y} (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) (t : I) : I :=
  ⟨elapsed p t / p.length.toReal,
    div_nonneg ((elapsed_zero p) ▸ elapsed_mono hf (unitInterval.nonneg t)) hp.le,
    (div_le_one hp).mpr ((elapsed_one hf) ▸ elapsed_mono hf (unitInterval.le_one t))⟩

lemma clock_continuous {p : Path x y} (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) :
    Continuous (clock hf hp) :=
  ((elapsed_continuous hf).div_const _).subtype_mk _

lemma clock_zero {p : Path x y} (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) :
    clock hf hp 0 = 0 := by
  ext
  simp [clock, elapsed_zero]

lemma clock_one {p : Path x y} (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) :
    clock hf hp 1 = 1 := by
  ext
  simp [clock, elapsed_one hf, hp.ne']

lemma clock_onto {p : Path x y} (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) :
    Function.Surjective (clock hf hp) := by
  intro t
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
    (clock_continuous hf hp).continuousOn (show t ∈ Icc _ _ by
      rw [clock_zero, clock_one]
      exact ⟨unitInterval.nonneg t, unitInterval.le_one t⟩)
  exact ⟨a, ha⟩


lemma dist_le_clock {p : Path x y} (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) (s t : I) :
    dist (p s) (p t) ≤ p.length.toReal * dist (clock hf hp s) (clock hf hp t) := by
  have h (u : I) : p.length.toReal * (clock hf hp u : ℝ) = elapsed p u :=
    mul_div_cancel₀ _ hp.ne'
  rw [Subtype.dist_eq, Real.dist_eq, ← abs_of_pos hp, ← abs_mul,
    mul_sub, h, h, abs_sub_comm]
  exact dist_le_elapsed hf s t

/-- 以归一化弧长作时间。任取时钟的右逆即可，右逆不必连续。
时钟纤维上原路径不动，所以复合后的路径仍然 Lipschitz 连续。
参数的直线同伦保持闭路同调类。 -/
theorem arclength_loop (R : Type*) [CommRing R] {p : Path x x}
    (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) :
    ∃ q : Path x x, Speed p.length.toReal q ∧ loopClass R q = loopClass R p ∧
      q.length = p.length := by
  choose pick hpick using clock_onto hf hp
  let g := p ∘ pick
  have hs : Speed p.length.toReal g := by
    intro s t
    have h := dist_le_clock hf hp (pick s) (pick t)
    rw [hpick, hpick] at h
    exact h
  have he : ∀ t, g (clock hf hp t) = p t := by
    intro t
    have h := dist_le_clock hf hp (pick (clock hf hp t)) t
    rw [hpick, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have h0 : g 0 = x := by
    have h := he 0
    rwa [clock_zero, p.source] at h
  have h1 : g 1 = x := by
    have h := he 1
    rwa [clock_one, p.target] at h
  let q : Path x x := ⟨⟨g, (hs.lipschitz hp.le).continuous⟩, h0, h1⟩
  let H : C(I × I, X) := ⟨fun z => g (Icc.convexComb (clock hf hp z.2) z.2 z.1), by
    exact (hs.lipschitz hp.le).continuous.comp
      (Icc.continuous_convexComb_prod.comp
        (((clock_continuous hf hp).comp continuous_snd).prodMk
          (continuous_snd.prodMk continuous_fst)))⟩
  have hm : Monotone (clock hf hp) := fun _ _ hst =>
    div_le_div_of_nonneg_right (elapsed_mono hf hst) hp.le
  have hlen : q.length = p.length := by
    rw [Path.length_eq_eVariationOn, Path.length_eq_eVariationOn]
    change eVariationOn g univ = eVariationOn p univ
    rw [← show g ∘ clock hf hp = (p : I → X) from funext he,
      eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn _),
      image_univ, (clock_onto hf hp).range_eq]
  refine ⟨q, hs, Eq.symm (free_homotopy R H ?_ ?_ ?_), hlen⟩
  · intro t
    change g (Icc.convexComb (clock hf hp t) t 0) = p t
    rw [Icc.convexComb_zero, he]
  · intro t
    change g (Icc.convexComb (clock hf hp t) t 1) = g t
    rw [Icc.convexComb_one]
  · intro t
    change g (Icc.convexComb (clock hf hp 0) 0 t) = g (Icc.convexComb (clock hf hp 1) 1 t)
    rw [clock_zero, clock_one, Icc.convexComb_eq, Icc.convexComb_eq, h0, h1]

/-! ## 同调类对一致接近的闭路局部不变 -/

/-- 几何部分提供的唯一局部拓扑输入。 -/
def ShortTrivial (R : Type*) [CommRing R] (X : Type*) [MetricSpace X] (r : ℝ) : Prop :=
  ∀ (x : X) (p : Path x x), p.length < ENNReal.ofReal r → loopClass R p = 0

variable {r : ℝ}

lemma ShortTrivial.lower (h : ShortTrivial R X r) {p : Path x x} (hn : loopClass R p ≠ 0) :
    ENNReal.ofReal r ≤ p.length :=
  le_of_not_gt fun hl => hn (h _ p hl)

lemma ShortTrivial.positive (h : ShortTrivial R X r) (hr : 0 < r) {p : Path x x}
    (hn : loopClass R p ≠ 0) (hf : p.length ≠ ⊤) : 0 < p.length.toReal :=
  ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hr).trans_le (h.lower hn)).ne' hf

/-- 两条同端点短弧之差是短闭路，故它们的奇异链在模边界后相同。 -/
lemma ShortTrivial.compare (h : ShortTrivial R X r) {p q : Path x y}
    (hl : p.length + q.length < ENNReal.ofReal r) :
    edge R p.toContinuousMap = edge R q.toContinuousMap := by
  have he := congrArg Subtype.val (h x (p.trans q.symm)
    (by simpa only [Path.length_trans, Path.length_symm] using hl))
  change edge R (p.trans q.symm).toContinuousMap = 0 at he
  rw [Singular.join, Singular.reverse, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he


lemma whole_subpath (p : Path x y) : (p.subpath 0 1).toContinuousMap = p.toContinuousMap := by
  ext u
  change p (Icc.convexComb 0 1 u) = p u
  simp

/-- 两条闭路逐点距离小于 r/4 时，用短连接弧沿参数细分成四边形。
每个四边形给出短闭路，内部连接弧在链中相消。
对首尾参数使用相同的连接弧，允许闭路基点移动。 -/
theorem ShortTrivial.close (h : ShortTrivial R X r) (hr : 0 < r) (hi : Intrinsic X)
    {p : Path x x} {q : Path y y} (hp : p.length ≠ ⊤) (hq : q.length ≠ ⊤)
    (hd : ∀ t, dist (p t) (q t) < r / 4) : loopClass R p = loopClass R q := by
  have hr4 : 0 < r / 4 := by positivity
  let C := fun (a b : X) (hab : dist a b < r / 4) => Classical.choose (hi.path_lt hab)
  let c := fun t => C (p t) (q t) (hd t)
  have hc : ∀ t, (c t).length < ENNReal.ofReal (r / 4) :=
    fun t => Classical.choose_spec (hi.path_lt (hd t))
  let P := fun s t : I =>
    edge R (p.subpath s t).toContinuousMap + edge R (c t).toContinuousMap =
      edge R (c s).toContinuousMap + edge R (q.subpath s t).toContinuousMap
  have step : ∀ s t, (p.subpath s t).length < ENNReal.ofReal (r / 4) →
      (q.subpath s t).length < ENNReal.ofReal (r / 4) → P s t := by
    intro s t hpt hqt
    have hl : ((p.subpath s t).trans (c t)).length + ((c s).trans (q.subpath s t)).length <
        ENNReal.ofReal r := by
      rw [Path.length_trans, Path.length_trans]
      have hsum := ENNReal.add_lt_add (ENNReal.add_lt_add hpt (hc t))
        (ENNReal.add_lt_add (hc s) hqt)
      rw [← ENNReal.ofReal_add hr4.le hr4.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        show r / 4 + r / 4 + (r / 4 + r / 4) = r by ring] at hsum
      exact hsum
    have hrel := h.compare hl
    rw [Singular.join, Singular.join] at hrel
    exact hrel
  have htrans : IsTrans I P := by
    constructor
    intro a b d hab hbd
    unfold P at *
    rw [← split_path R p a b d, ← split_path R q a b d]
    calc
      _ = edge R (p.subpath a b).toContinuousMap +
          (edge R (p.subpath b d).toContinuousMap + edge R (c d).toContinuousMap) :=
        add_assoc _ _ _
      _ = _ := by rw [hbd, ← add_assoc, hab, add_assoc]
  have hlocal : ∀ s : I, ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    intro s
    filter_upwards [short_subpaths hp s hr4, short_subpaths hq s hr4] with t hpt hqt
    exact ⟨step s t hpt hqt, step t s
      (by rwa [← Path.symm_subpath p s t, Path.length_symm])
      (by rwa [← Path.symm_subpath q s t, Path.length_symm])⟩
  have he := PreconnectedSpace.induction₂' P hlocal htrans 0 1
  have hsame : ∀ (a b a' b' : X) (h₁ : dist a b < r / 4) (h₂ : dist a' b' < r / 4),
      a = a' → b = b' →
      edge R (C a b h₁).toContinuousMap = edge R (C a' b' h₂).toContinuousMap := by
    rintro a b _ _ _ _ rfl rfl
    rfl
  have h01 : edge R (c 0).toContinuousMap = edge R (c 1).toContinuousMap :=
    hsame _ _ _ _ (hd 0) (hd 1) (p.source.trans p.target.symm) (q.source.trans q.target.symm)
  unfold P at he
  rw [whole_subpath, whole_subpath, h01, add_comm (edge R (c 1).toContinuousMap)] at he
  exact Subtype.ext (add_right_cancel he)

/-! ## 有速度上界的闭路紧化 -/

/-- 目标紧时，有共同速度上界的路径族在一致拓扑下紧。 -/
theorem compact_speed [CompactSpace X] (K : ℝ) (hK : 0 ≤ K) :
    IsCompact {f : C(I, X) | Speed K f} := by
  let S := {f : C(I, X) | Speed K f}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have he : ContinuousMap.toFun '' S = {f : I → X | LipschitzWith ⟨K,hK⟩ f} := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact Speed.lipschitz hg hK
      · intro hf
        change LipschitzWith ⟨K, hK⟩ f at hf
        exact ⟨⟨f, hf.continuous⟩, lipschitzWith_iff_dist_le_mul.mp hf, rfl⟩
    rw [he]
    exact (isClosed_setOfPred_lipschitzWith _).isCompact
  · exact (LipschitzWith.uniformEquicontinuous (fun f : S => (f.val : I → X))
      ⟨K, hK⟩ (fun f => Speed.lipschitz f.property hK)).equicontinuous


/-- 基点由路径本身给出。 -/
def asLoop (f : C(I, X)) (hf : f 0 = f 1) : Path (f 0) (f 0) := ⟨f, rfl, hf.symm⟩

/-- 第一坐标是速度上界。第二坐标是同调类指定的闭路。 -/
def pool (K : ℝ) (a : H1 R X) : Set (ℝ × C(I, X)) :=
  {w | w.1 ∈ Icc 0 K ∧ Speed w.1 w.2 ∧ w.2 0 = w.2 1 ∧ edge R w.2 = a.val}

/-- 紧化过程的关键。速度上界、首尾相等都在极限下保持，
同调类的保持则需要前面的短闭路论证。 -/
theorem ShortTrivial.pool_closed (h : ShortTrivial R X r) (hr : 0 < r)
    (hi : Intrinsic X) (K : ℝ) (a : H1 R X) : IsClosed (pool K a) := by
  apply isClosed_of_closure_subset
  intro w hw
  have hint : w.1 ∈ Icc 0 K :=
    closure_minimal (s := pool K a) (fun _ hv => hv.1) (isClosed_Icc.preimage continuous_fst) hw
  have hs : Speed w.1 w.2 := by
    intro s t
    have hclosed : IsClosed {v : ℝ × C(I, X) |
        dist (v.2 s) (v.2 t) ≤ v.1 * dist s t} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (s := pool K a) (fun _ hv => hv.2.1 s t) hclosed hw
  have he : w.2 0 = w.2 1 := by
    have hclosed : IsClosed {v : ℝ × C(I, X) | v.2 0 = v.2 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (s := pool K a) (fun _ hv => hv.2.2.1) hclosed hw
  refine ⟨hint, hs, he, ?_⟩
  obtain ⟨v, hv, hd⟩ := (Metric.mem_closure_iff.mp hw) (r / 4) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hd
  let p := asLoop w.2 he
  let q := asLoop v.2 hv.2.2.1
  have hp : p.length ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Speed.length (p := p) hs hint.1)
  have hq : q.length ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Speed.length (p := q) hv.2.1 hv.1.1)
  have heq := h.close hr hi hp hq (fun t => (ContinuousMap.dist_apply_le_dist t).trans_lt hd.2)
  exact (congrArg Subtype.val heq).trans hv.2.2.2

theorem ShortTrivial.pool_compact [CompactSpace X] (h : ShortTrivial R X r) (hr : 0 < r)
    (hi : Intrinsic X) (K : ℝ) (hK : 0 ≤ K) (a : H1 R X) : IsCompact (pool K a) := by
  apply (isCompact_Icc.prod (compact_speed (X := X) K hK)).of_isClosed_subset
    (h.pool_closed hr hi K a)
  intro w hw
  exact ⟨hw.1, fun s t => (hw.2.1 s t).trans
    (mul_le_mul_of_nonneg_right hw.1.2 dist_nonneg)⟩

/-- 任意非零同调类的有限长代表都可按弧长放入相应紧集。 -/
theorem ShortTrivial.pool_mem (h : ShortTrivial R X r) (hr : 0 < r) {a : H1 R X}
    (ha : a ≠ 0) {p : Path x x} (he : loopClass R p = a) (hf : p.length ≠ ⊤)
    {K : ℝ} (hK : p.length.toReal ≤ K) :
    ∃ f : C(I, X), (p.length.toReal, f) ∈ pool K a := by
  obtain ⟨q, hs, hq, _⟩ := arclength_loop R hf (h.positive hr (he ▸ ha) hf)
  exact ⟨q.toContinuousMap, ⟨ENNReal.toReal_nonneg, hK⟩, hs, q.source.trans q.target.symm,
    congrArg Subtype.val (hq.trans he)⟩


/-- 保留同调类的极小化允许改变基点。速度上界已经规范成总长度。 -/
structure Shortest (R : Type*) [CommRing R] {X : Type*} [MetricSpace X]
    {x : X} (p : Path x x) : Prop where
  finite : p.length ≠ ⊤
  speed : Speed p.length.toReal p
  minimal : ∀ {y : X} (q : Path y y), loopClass R q = loopClass R p → p.length ≤ q.length

/-- 由 Arzelà–Ascoli 取最小速度上界。对每个竞争者按弧长重新参数化后，
这个最小上界不超过其长度。极小点自身的长度又不超过该上界，故两者相等。 -/
theorem exists_shortest [CompactSpace X] (hi : Intrinsic X) (hr : 0 < r)
    (h : ShortTrivial R X r) {p : Path x x}
    (hf : p.length ≠ ⊤) (hn : loopClass R p ≠ 0) :
    ∃ (y : X) (q : Path y y), loopClass R q = loopClass R p ∧ Shortest R q := by
  let K := p.length.toReal
  let a := loopClass R p
  obtain ⟨f, hmem⟩ := h.pool_mem hr hn (p := p) rfl hf le_rfl
  obtain ⟨w, hw, hmin⟩ := (h.pool_compact hr hi K ENNReal.toReal_nonneg a).exists_isMinOn
    ⟨(K, f), hmem⟩ continuous_fst.continuousOn
  let q := asLoop w.2 hw.2.2.1
  have he : loopClass R q = a := Subtype.ext hw.2.2.2
  have hu : q.length ≤ ENNReal.ofReal w.1 := Speed.length (p := q) hw.2.1 hw.1.1
  have lower : ∀ {z : X} (u : Path z z), loopClass R u = a → ENNReal.ofReal w.1 ≤ u.length := by
    intro z u heq
    by_contra! hbad
    have huf := (hbad.trans ENNReal.ofReal_lt_top).ne
    have hk := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal hw.1.1] at hk
    obtain ⟨g, hg⟩ := h.pool_mem hr hn heq huf (hk.le.trans hw.1.2)
    exact hk.not_ge (hmin hg)
  have hl : q.length = ENNReal.ofReal w.1 := hu.antisymm (lower q he)
  refine ⟨w.2 0, q, he, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu, ?_, ?_⟩
  · rw [hl, ENNReal.toReal_ofReal hw.1.1]
    exact hw.2.1
  · intro z u heq
    exact hu.trans (lower u (heq.trans he))


/-! ## 替换短弧与跨接缝的局部极小性 -/

/-- 任意分解成两弧的表示。即使两弧之和只给出同一同调类，
只要两个长度预算之和等于最小长度，短弧就必须实现端点距离。
若有更短的连接弧，它和被换掉的一弧形成同调为零的闭路。 -/
theorem Shortest.shortcut {p : Path x x} (hs : Shortest R p)
    (hi : Intrinsic X) (h : ShortTrivial R X r)
    {u v : X} (a : Path u v) (b : Path v u)
    {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hsmall : l + l ≤ r)
    (htot : l + m = p.length.toReal)
    (ha : a.length ≤ ENNReal.ofReal l) (hb : b.length ≤ ENNReal.ofReal m)
    (he : edge R a.toContinuousMap + edge R b.toContinuousMap = edge R p.toContinuousMap) :
    dist u v = l := by
  apply le_antisymm
  · have hu := a.edist_le_length.trans ha
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hl] at hu
  · by_contra! hd
    obtain ⟨q, hq⟩ := hi.path_lt hd
    have hsum := ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha) hq ha
    rw [← ENNReal.ofReal_add hl hl] at hsum
    have hc := h.compare (hsum.trans_le (ENNReal.ofReal_le_ofReal hsmall))
    have heq : loopClass R (q.trans b) = loopClass R p := by
      apply Subtype.ext
      change edge R (q.trans b).toContinuousMap = _
      rw [Singular.join, hc]
      exact he
    have hlt := ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb) hq hb
    rw [← ENNReal.ofReal_add hl hm, htot, ENNReal.ofReal_toReal hs.finite] at hlt
    have hmin := hs.minimal _ heq
    rw [Path.length_trans] at hmin
    exact hlt.not_ge hmin

/-- 对 s ≤ t，补弧从 t 走向 1，跨过闭路的接缝，再从 0 走向 s。 -/
def across (p : Path x x) (s t : I) : Path (p t) (p s) :=
  ((p.subpath t 1).cast rfl p.target.symm).trans
    ((p.subpath 0 s).cast p.source.symm rfl)

theorem across_add (R : Type*) [CommRing R] (p : Path x x) (s t : I) :
    edge R (p.subpath s t).toContinuousMap + edge R (across p s t).toContinuousMap =
      edge R p.toContinuousMap := by
  rw [across, Singular.join]
  change edge R (p.subpath s t).toContinuousMap +
    (edge R (p.subpath t 1).toContinuousMap + edge R (p.subpath 0 s).toContinuousMap) = _
  rw [← add_assoc, split_path R p s t 1, add_comm, split_whole]

theorem Speed.across_length {p : Path x x} {K : ℝ} (hs : Speed K p) (hK : 0 ≤ K)
    (s t : I) : (across p s t).length ≤ ENNReal.ofReal (K * (1 - ((t : ℝ) - s))) := by
  rw [across, Path.length_trans]
  change (p.subpath t 1).length + (p.subpath 0 s).length ≤ _
  have h := add_le_add (hs.interval hK (show t ≤ (1 : I) from unitInterval.le_one t))
    (hs.interval hK (show (0 : I) ≤ s from unitInterval.nonneg s))
  change _ ≤ ENNReal.ofReal (K * (1 - (t : ℝ))) + ENNReal.ofReal (K * ((s : ℝ) - 0)) at h
  have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have h₂ : 0 ≤ (s : ℝ) - 0 := sub_nonneg.mpr s.property.1
  rw [← ENNReal.ofReal_add (mul_nonneg hK h₁) (mul_nonneg hK h₂),
    show K * (1 - (t : ℝ)) + K * ((s : ℝ) - 0) = K * (1 - ((t : ℝ) - s)) by ring] at h
  exact h


theorem across_length_add (p : Path x x) {s t : I} (hst : s ≤ t) :
    (p.subpath s t).length + (across p s t).length = p.length := by
  rw [across, Path.length_trans]
  change (p.subpath s t).length +
    ((p.subpath t 1).length + (p.subpath 0 s).length) = p.length
  have h0 : (0 : I) ≤ s := unitInterval.nonneg s
  have h1 : t ≤ (1 : I) := unitInterval.le_one t
  rw [← add_assoc, subpath_add p hst h1, add_comm, subpath_add p h0 (hst.trans h1),
    length_subpath p zero_le_one]
  rfl

/-- 全程长度达到速度上界时，每一段都恰好走满相应时间预算。
此处不需要局部拓扑条件。 -/
theorem constant_speed_of_le {p : Path x x} (hf : p.length ≠ ⊤) (hs : Speed p.length.toReal p)
    {s t : I} (hst : s ≤ t) :
    (p.subpath s t).length = ENNReal.ofReal (p.length.toReal * ((t : ℝ) - s)) := by
  have hK : 0 ≤ p.length.toReal := ENNReal.toReal_nonneg
  have ha : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have hb : 0 ≤ 1 - ((t : ℝ) - s) := by linarith [s.property.1, t.property.2]
  apply (hs.interval hK hst).antisymm
  by_contra! hlt
  have hcomp := hs.across_length hK s t
  have hsum := ENNReal.add_lt_add_of_lt_of_le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcomp) hlt hcomp
  rw [across_length_add p hst, ← ENNReal.ofReal_add (mul_nonneg hK ha) (mul_nonneg hK hb),
    ← mul_add, add_sub_cancel, mul_one, ENNReal.ofReal_toReal hf] at hsum
  exact lt_irrefl _ hsum

theorem constant_speed {p : Path x x} (hf : p.length ≠ ⊤) (hs : Speed p.length.toReal p)
    (s t : I) :
    (p.subpath s t).length = ENNReal.ofReal (p.length.toReal * dist s t) := by
  rcases le_total s t with hst | hts
  · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
    exact constant_speed_of_le hf hs hst
  · rw [← Path.symm_subpath p t s, Path.length_symm, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hts))]
    exact constant_speed_of_le hf hs hts

theorem Shortest.gap_of_le {p : Path x x} (hs : Shortest R p)
    (hi : Intrinsic X) (h : ShortTrivial R X r) {s t : I} (hst : s ≤ t)
    (hsmall : 2 * (p.length.toReal * circleGap s t) ≤ r) :
    dist (p s) (p t) = p.length.toReal * circleGap s t := by
  have h₁ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have h₂ : 0 ≤ 1 - ((t : ℝ) - s) := by linarith [s.property.1, t.property.2]
  have hK : 0 ≤ p.length.toReal := ENNReal.toReal_nonneg
  have ha := hs.speed.interval hK hst
  have hb := hs.speed.across_length hK s t
  have he := across_add R p s t
  rw [circleGap, abs_sub_comm, abs_of_nonneg h₁] at hsmall ⊢
  rcases le_total ((t : ℝ) - s) (1 - ((t : ℝ) - s)) with ht | ht
  · rw [min_eq_left ht, two_mul] at hsmall
    rw [min_eq_left ht]
    exact hs.shortcut hi h _ _ (mul_nonneg hK h₁) (mul_nonneg hK h₂)
      hsmall (by ring) ha hb he
  · rw [min_eq_right ht, two_mul] at hsmall
    rw [min_eq_right ht, dist_comm]
    exact hs.shortcut hi h _ _ (mul_nonneg hK h₂) (mul_nonneg hK h₁)
      hsmall (by ring) hb ha ((add_comm _ _).trans he)


theorem Shortest.gap {p : Path x x} (hs : Shortest R p)
    (hi : Intrinsic X) (h : ShortTrivial R X r) (s t : I)
    (hsmall : 2 * (p.length.toReal * circleGap s t) ≤ r) :
    dist (p s) (p t) = p.length.toReal * circleGap s t := by
  rcases le_total s t with hst | hts
  · exact hs.gap_of_le hi h hst hsmall
  · have he : circleGap s t = circleGap t s := by
      unfold circleGap
      rw [abs_sub_comm]
    rw [he] at hsmall ⊢
    rw [dist_comm]
    exact hs.gap_of_le hi h hts hsmall

theorem Shortest.localMin {p : Path x x} (hs : Shortest R p)
    (hi : Intrinsic X) (hr : 0 < r) (h : ShortTrivial R X r) (hn : loopClass R p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, circleGap s t < δ →
      dist (p s) (p t) = p.length.toReal * circleGap s t := by
  have hp := h.positive hr hn hs.finite
  refine ⟨r / (2 * p.length.toReal), by positivity, ?_⟩
  intro s t hst
  apply hs.gap hi h
  rw [← mul_assoc, mul_comm]
  exact ((lt_div_iff₀ (by positivity)).mp hst).le

/-- 使用同调极小代表构造目标文件中定义的闭测地线。 -/
def Shortest.geodesic {p : Path x x} (hs : Shortest R p)
    (hi : Intrinsic X) (hr : 0 < r) (h : ShortTrivial R X r) (hn : loopClass R p ≠ 0) :
    ClosedGeodesic X where
  base := x
  path := p
  rectifiable := hs.finite
  positive := (ENNReal.ofReal_pos.mpr hr).trans_le (h.lower hn)
  localMin := hs.localMin hi hr h hn

end BKP.Geodesic

namespace BKP

open Geodesic

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {R : Type*} [CommRing R] {x : X}

/-- 紧内蕴度量空间中，只要短闭路在 R 系数下同调为零，
每个由有限长闭路表示的非零同调类都有全局最短的闭测地线代表。
这里极小化的是同一同调类中的单条闭路，基点可以移动。 -/
theorem geodesic_minimizer (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (q : Path y y),
      q.length < ENNReal.ofReal r → loopClass R q = 0)
    (p : Path x x) (hf : p.length ≠ ⊤) (hn : loopClass R p ≠ 0) :
    ∃ γ : ClosedGeodesic X, loopClass R γ.path = loopClass R p ∧
      ∀ {y : X} (q : Path y y), loopClass R q = loopClass R p → γ.path.length ≤ q.length := by
  obtain ⟨r, hr, h⟩ := hloc
  obtain ⟨y, q, he, hs⟩ := exists_shortest hi hr (R := R) h hf hn
  refine ⟨hs.geodesic hi hr h (fun hq => hn (he.symm.trans hq)), he, ?_⟩
  exact fun u hu => hs.minimal u (hu.trans he.symm)

/-- 单条闭路的缩短定理。可直接取 R 为 F₂ 或 ℤ。 -/
theorem shorten_loop (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (q : Path y y),
      q.length < ENNReal.ofReal r → loopClass R q = 0)
    (p : Path x x) (hf : p.length ≠ ⊤) (hn : loopClass R p ≠ 0) :
    ∃ γ : ClosedGeodesic X, loopClass R γ.path = loopClass R p ∧
      γ.path.length ≤ p.length ∧ γ.len ≤ p.length.toReal := by
  obtain ⟨γ, hg, hmin⟩ := geodesic_minimizer hi hloc p hf hn
  have hl := hmin p rfl
  exact ⟨γ, hg, hl, ENNReal.toReal_mono hf hl⟩

/-- 模二情形的直接调用接口。 -/
theorem shorten_loop_modTwo (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (q : Path y y),
      q.length < ENNReal.ofReal r → loopClass F₂ q = 0)
    (p : Path x x) (hf : p.length ≠ ⊤) (hn : loopClass F₂ p ≠ 0) :
    ∃ γ : ClosedGeodesic X, loopClass F₂ γ.path = loopClass F₂ p ∧ γ.path.length ≤ p.length := by
  obtain ⟨γ, hg, hl, _⟩ := shorten_loop hi hloc p hf hn
  exact ⟨γ, hg, hl⟩


/-- 对任意一族代表整基或模二基的闭路逐条缩短。
结论沿用输入的那一个基，而且每个编号的长度都分别不增加。 -/
theorem shorten_basis [Nontrivial R] {ι : Type*} (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (q : Path y y),
      q.length < ENNReal.ofReal r → loopClass R q = 0)
    {base : ι → X} (p : ∀ i, Path (base i) (base i)) (hf : ∀ i, (p i).length ≠ ⊤)
    (B : Module.Basis ι R (H1 R X)) (hB : ∀ i, B i = loopClass R (p i)) :
    ∃ γ : ι → ClosedGeodesic X, (∀ i, B i = loopClass R (γ i).path) ∧
      (∀ i, (γ i).path.length ≤ (p i).length) ∧ ∀ i, (γ i).len ≤ (p i).length.toReal := by
  have hn : ∀ i, loopClass R (p i) ≠ 0 := fun i => by
    rw [← hB i]
    exact B.ne_zero i
  choose γ hγ hlen hreal using fun i => shorten_loop hi hloc (p i) (hf i) (hn i)
  exact ⟨γ, fun i => (hB i).trans (hγ i).symm, hlen, hreal⟩

/-- 将任意有限编号、长度乘积已有估计的闭路基传递到目标命题的闭测地线基。
乘积估计与同调基使用完全相同的编号变换。 -/
theorem hasShortBasis_of_loops {S : Type} [CommRing S] [Nontrivial S]
    {ι : Type*} [Fintype ι] {b : ℕ} {C : ℝ} (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (q : Path y y),
      q.length < ENNReal.ofReal r → loopClass S q = 0)
    (hc : Fintype.card ι = b) {base : ι → X}
    (p : ∀ i, Path (base i) (base i)) (hf : ∀ i, (p i).length ≠ ⊤)
    (B : Module.Basis ι S (H1 S X)) (hB : ∀ i, B i = loopClass S (p i))
    (hprod : (∏ i, (p i).length.toReal) ^ ((b : ℝ)⁻¹) ≤
      C * Real.sqrt (surfaceArea X / b)) :
    HasShortBasis S X b C := by
  obtain ⟨γ, hγ, _, hlen⟩ := shorten_basis hi hloc p hf B hB
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨γ ∘ e.symm, ⟨B.reindex e, ?_⟩, ?_⟩
  · intro i
    rw [Module.Basis.reindex_apply, hγ]
    rfl
  · rw [← Equiv.prod_comp e (fun i => ((γ ∘ e.symm) i).len)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    apply le_trans _ hprod
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => (γ i).len_pos.le)
      (Finset.prod_le_prod₀ (fun i _ => (γ i).len_pos.le) (fun i _ => hlen i))
      (by positivity)

/-- 闭路的几何构造一旦满足第 5 节的分块长度估计，直接得到 Target 中的目标。
hscale 对原始度量中的闭路给出与标准化长度列表的比较。
闭测地线代表在此处由紧性产生，不作为输入。 -/
theorem hasShortBasis_of_block_loops {S : Type} [CommRing S] [Nontrivial S]
    {q l k b : ℕ} (hi : Intrinsic X)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass S u = 0)
    (hb : 0 < b) (hr : q + l + 2 * k = b)
    {base : Blocks q l k → X}
    (p : ∀ i, Path (base i) (base i)) (hf : ∀ i, (p i).length ≠ ⊤)
    (B : Module.Basis (Blocks q l k) S (H1 S X)) (hB : ∀ i, B i = loopClass S (p i))
    {Y : Fin q → ℝ} {Z : Fin l → ℝ} {D G : Fin k → ℝ} {H : ℝ}
    (hy : ∀ i, 0 ≤ Y i) (hz : ∀ i, 0 ≤ Z i)
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hH : 32 * H ≤ 40 * (b : ℝ) + 17 * l)
    (hcore : ∑ i, Y i ≤ (32 * H + q) * L b + b * L b)
    (hside : ∀ i, Z i ≤ 1) (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2)
    (hscale : ∀ i, (p i).length.toReal ≤
      Real.sqrt (surfaceArea X / b) * blocks Y Z D G i) :
    HasShortBasis S X b (64 * L b) := by
  have hnorm := assembly_normalized hb hr hy hz hd hg hH hcore hside hp
  have ha : 0 ≤ surfaceArea X := by
    unfold surfaceArea
    positivity
  exact hasShortBasis_of_loops hi hloc (card_blocks hr) p hf B hB
    (restore_area hb (card_blocks hr) ha (blocks_nonneg hy hz hd hg)
      (fun _ => ENNReal.toReal_nonneg) hscale hnorm)

omit [CompactSpace X] in
/-- 使用第 4 节的归一化模二收缩条件时可取局部尺度一。 -/
theorem UnitSystole.short_trivial (hs : UnitSystole X) :
    ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (p : Path y y),
      p.length < ENNReal.ofReal r → loopClass F₂ p = 0 :=
  ⟨1, zero_lt_one, fun y p hp => hs y p (by simpa using hp)⟩

end BKP
