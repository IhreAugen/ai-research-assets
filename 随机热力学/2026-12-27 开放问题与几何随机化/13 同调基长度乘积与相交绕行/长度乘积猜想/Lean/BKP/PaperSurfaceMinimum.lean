module

public import BKP.SurfaceThick
public import BKP.DistanceGerm

/-!
# 展开稿引理 6、7、8 的完整输入

从给定的非零奇异类出发，在所有基点和所有有限长单闭路上取下确界。
半周极小及小球估计直接对任意常速极小闭路基成立，不预设输入已经是闭测地线。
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

section Loops
variable {R : Type*} [CommRing R] {X : Type*} [MetricSpace X]
  {x y : X} {r : ℝ}
open Represent Geodesic

/-- 一致接近的任意闭路。先细分到整个子弧处在小球中，不需要可求长。 -/
theorem close_loops (h : BallTrivial R X r) (hr : 0 < r) (hi : Intrinsic X)
    {p : Path x x} {q : Path y y}
    (hd : ∀ t, dist (p t) (q t) < r / 4) : loopClass R p = loopClass R q := by
  have hr4 : 0 < r / 4 := by positivity
  let C := fun (a b : X) (hab : dist a b < r / 4) => Classical.choose (hi.path_lt hab)
  let c := fun t => C (p t) (q t) (hd t)
  have hc : ∀ t, (c t).length < ENNReal.ofReal (r / 4) :=
    fun t => Classical.choose_spec (hi.path_lt (hd t))
  let P := fun s t : I =>
    edge R (p.subpath s t).toContinuousMap + edge R (c t).toContinuousMap =
      edge R (c s).toContinuousMap + edge R (q.subpath s t).toContinuousMap
  have step (s t : I) (hpt : ∀ u, dist ((p.subpath s t) u) (p s) < r/4)
      (hqt : ∀ u, dist ((q.subpath s t) u) (q s) < r/4) : P s t := by
    have hp : ∀ u, dist (((p.subpath s t).trans (c t)) u) (p s) < r := by
      intro u
      rw [Path.trans_apply]
      split
      · exact (hpt _).trans (by linarith)
      · apply (dist_triangle _ (p t) _).trans_lt
        have hv := hpt 1
        rw [Path.target] at hv
        exact (add_lt_add (in_ball_of_length_lt (hc t) _) hv).trans (by linarith)
    have hq : ∀ u, dist (((c s).trans (q.subpath s t)) u) (p s) < r := by
      intro u
      rw [Path.trans_apply]
      split
      · exact (in_ball_of_length_lt (hc s) _).trans (by linarith)
      · apply (dist_triangle _ (q s) _).trans_lt
        rw [dist_comm (q s) (p s)]
        exact (add_lt_add (hqt _) (hd s)).trans (by linarith)
    have he := h.compare hp hq
    rw [Singular.join,Singular.join] at he
    exact he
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
    filter_upwards [subpath_near p s hr4,subpath_near q s hr4] with t hp hq
    refine ⟨step s t hp hq,?_⟩
    unfold P
    rw [← Path.symm_subpath p s t, ← Path.symm_subpath q s t, Singular.reverse, Singular.reverse]
    have he := step s t hp hq
    unfold P at he
    calc
      _ = -(edge R (p.subpath s t).toContinuousMap) +
        (edge R (c s).toContinuousMap + edge R (q.subpath s t).toContinuousMap) +
        -(edge R (q.subpath s t).toContinuousMap) := by abel
      _ = _ := by rw [← he,neg_add_cancel_left]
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

/-- 将弧长重参数化的结果加强为同时保留整个像。 -/
theorem arclength_trace (R : Type*) [CommRing R] {p : Path x x}
    (hf : p.length ≠ ⊤) (hp : 0 < p.length.toReal) :
    ∃ q : Path x x, Speed p.length.toReal q ∧ loopClass R q = loopClass R p ∧
      q.length = p.length ∧ Set.range q = Set.range p := by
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
  refine ⟨q, hs, Eq.symm (free_homotopy R H ?_ ?_ ?_), hlen,?_⟩
  · intro t
    change g (Icc.convexComb (clock hf hp t) t 0) = p t
    rw [Icc.convexComb_zero, he]
  · intro t
    change g (Icc.convexComb (clock hf hp t) t 1) = g t
    rw [Icc.convexComb_one]
  · intro t
    change g (Icc.convexComb (clock hf hp 0) 0 t) = g (Icc.convexComb (clock hf hp 1) 1 t)
    rw [clock_zero, clock_one, Icc.convexComb_eq, Icc.convexComb_eq, h0, h1]
  · apply Set.Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨pick t,rfl⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨clock hf hp t,he t⟩

def lengths (a : H1 R X) : Set ℝ :=
  {l | ∃ (x : X) (p : Path x x), p.length ≠ ⊤ ∧ loopClass R p = a ∧ l = p.length.toReal}

def minimum (a : H1 R X) : ℝ := sInf (lengths a)

end Loops

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 整数和模二系数均满足假设。 -/
theorem attained {R : Type*} [CommRing R] (hR : Surjective ((↑) : ℤ → R))
    {a : H1 R M} (ha : a ≠ 0) :
    0 < minimum a ∧ ∃ γ : ClosedGeodesic M, loopClass R γ.path = a ∧
      γ.len = minimum a ∧ (∀ s, ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (Rounding.run γ.path) s) ∧
      (∀ s, ‖mfderiv 𝓘(ℝ, ℝ) J (Rounding.run γ.path) s 1‖ = minimum a) ∧
      ∀ {x : M} (p : Path x x), loopClass R p = a → γ.path.length ≤ p.length := by
  obtain ⟨γ,hγ,hmin⟩ := geodesic_of_class riemannian_intrinsic (local_null_ball R) hR ha
  have hle : IsLeast (lengths a) γ.len := by
    refine ⟨⟨γ.base,γ.path,γ.rectifiable,hγ,rfl⟩,?_⟩
    rintro _ ⟨x,p,hf,he,rfl⟩
    exact ENNReal.toReal_mono hf (hmin p he)
  have he : minimum a = γ.len := hle.csInf_eq
  exact ⟨he.symm ▸ γ.len_pos,γ,hγ,he.symm,GeodesicODE.smooth γ,
    fun s => (GeodesicODE.speed γ s).trans he.symm,hmin⟩

theorem attained_mod_two {a : H1 F₂ M} (ha : a ≠ 0) :
    0 < minimum a ∧ ∃ γ : ClosedGeodesic M, loopClass F₂ γ.path = a ∧ γ.len = minimum a := by
  obtain ⟨h,γ,he,hl,_⟩ := attained ZMod.intCast_surjective ha
  exact ⟨h,γ,he,hl⟩

theorem attained_integer {a : H1 ℤ M} (ha : a ≠ 0) :
    0 < minimum a ∧ ∃ γ : ClosedGeodesic M, loopClass ℤ γ.path = a ∧ γ.len = minimum a := by
  obtain ⟨h,γ,he,hl,_⟩ := attained (fun z => ⟨z,by simp⟩) ha
  exact ⟨h,γ,he,hl⟩

/-- 所有指标使用同一组系数，允许重复类、不同基点，不要求线性独立。 -/
theorem shorten_all {R ι : Type*} [CommRing R] (hR : Surjective ((↑) : ℤ → R))
    {x : ι → M} (p : ∀ i, Path (x i) (x i)) (hn : ∀ i, loopClass R (p i) ≠ 0) :
    ∃ γ : ι → ClosedGeodesic M, ∀ i, loopClass R (γ i).path = loopClass R (p i) ∧
      (γ i).len = minimum (loopClass R (p i)) ∧ (γ i).path.length ≤ (p i).length := by
  choose γ hγ hl _ _ hm using fun i => (attained hR (hn i)).2
  exact ⟨γ,fun i => ⟨hγ i,hl i,hm i _ rfl⟩⟩

/-- 对区间代表元，圆周短距就是在所有整数平移中达到的最小值。 -/
theorem gap_integer (s t : I) :
    IsLeast {x : ℝ | ∃ n : ℤ, x = |(s:ℝ)-t+n|} (circleGap s t) := by
  unfold circleGap
  constructor
  · rcases le_total |(s:ℝ)-t| (1-|(s:ℝ)-t|) with h | h
    · rw [min_eq_left h]
      exact ⟨0,by simp⟩
    rw [min_eq_right h]
    rcases le_total (s:ℝ) t with hs | hs
    · refine ⟨1,?_⟩
      rw [Int.cast_one,abs_of_nonpos (sub_nonpos.mpr hs),
        abs_of_nonneg (by linarith [s.property.1,t.property.2] : 0 ≤ (s:ℝ)-t+1)]
      ring
    refine ⟨-1,?_⟩
    rw [Int.cast_neg,Int.cast_one,abs_of_nonneg (sub_nonneg.mpr hs),
      abs_of_nonpos (by linarith [s.property.2,t.property.1] : (s:ℝ)-t+ -1 ≤ 0)]
    ring
  rintro _ ⟨n,rfl⟩
  by_cases hn : n = 0
  · subst n
    simpa only [Int.cast_zero,add_zero] using min_le_left |(s:ℝ)-t| (1-|(s:ℝ)-t|)
  apply (min_le_right _ _).trans
  have h₁ : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (Int.one_le_abs hn)
  have h₂ := abs_sub_le ((s:ℝ)-t+n) 0 ((s:ℝ)-t)
  rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_left] at h₂
  linarith

section Basis
variable {ι : Type*} [Fintype ι]

def best (A : Pair.Family (Pair.loops M) ι) : Prop :=
  (∀ D : Pair.Family (Pair.loops M) ι,
    (∑ i, (A.curve i).len) ≤ ∑ i, (D.curve i).len) ∨
  (∀ D : Pair.Family (Pair.loops M) ι,
    (∏ i, (A.curve i).len) ≤ ∏ i, (D.curve i).len)

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] [ChartedSpace Plane M] [CompactSpace M] [ConnectedSpace M] in
lemma protected_member (A : Pair.Family (Pair.loops M) ι) (h : best A) (i : ι) :
    Pair.Protected (A.curve i) := by
  rcases h with h | h
  · refine Pair.protected_of_strict A (fun a => ∑ i, a i) ?_ h i
    rintro a b _ hab ⟨j,hj⟩
    exact Finset.sum_lt_sum (fun k _ => hab k) ⟨j,Finset.mem_univ _,hj⟩
  refine Pair.protected_of_strict A (fun a => ∏ i, a i) ?_ h i
  rintro a b ha hab ⟨j,hj⟩
  exact Finset.prod_lt_prod₀ (fun k _ => ha k) (fun k _ => hab k) ⟨j,Finset.mem_univ _,hj⟩

omit [CompactSpace M] [ConnectedSpace M] [IsManifold J ∞ M]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)] in
/-- 这里只对所讨论的成员要求常速。其他基圈无须同参、光滑或简单。 -/
theorem halves (A : Pair.Family (Pair.loops M) ι) (h : best A) (i : ι)
    (hv : Pair.Speed (A.curve i).len (A.curve i).p) :
    Rounding.Simple (A.curve i).p ∧
      ∀ s t : I, dist ((A.curve i).p s) ((A.curve i).p t) = (A.curve i).len * circleGap s t := by
  have hp := protected_member A h i
  exact ⟨Rounding.simple_iff.mpr (hp.simple riemannian_intrinsic hv (A.cls_ne i)),
    hp.halves riemannian_intrinsic hv⟩

omit [ConnectedSpace M] in
/-- 引理 8 同时适用于和极小与乘积极小。输入圈的参数化可任意。 -/
theorem ball (A : Pair.Family (Pair.loops M) ι) (h : best A) (i : ι)
    (hs : UnitSystole M) (x : M) (hx : x ∈ Set.range (A.curve i).p)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    letI := borel M
    letI : BorelSpace M := ⟨rfl⟩
    2*r^2 ≤ (areaMeasure M).real (Metric.ball x r) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hp := protected_member A h i
  obtain ⟨q,hq,he',hl',htrace⟩ := arclength_trace F₂ (A.curve i).finite
    ((A.curve i).len_pos (A.cls_ne i))
  let v : Pair.Loop M := ⟨_,q,hl'.symm ▸ (A.curve i).finite⟩
  have he : v.cls = (A.curve i).cls := he'
  have hl : v.len = (A.curve i).len := congrArg ENNReal.toReal hl'
  have hv : Pair.Speed v.len v.p := by
    rw [hl]
    exact Pair.speed_iff.mpr hq
  have hp' : Pair.Protected v := by
    intro a b ha hb hab
    exact hp a b (ha.trans_eq hl) (hb.trans_eq hl) (hab.trans (congrArg Subtype.val he))
  have hne : v.cls ≠ 0 := he ▸ A.cls_ne i
  let γ := hp'.geodesic riemannian_intrinsic hv hne
  have hx' : x ∈ v.trace := by
    change x ∈ Set.range q
    rwa [htrace]
  obtain ⟨c,rfl⟩ := hx'
  exact Ball.area_of_diagonal (Diagonal.diagonal_C2 M) hs γ hne
    (hp'.halves riemannian_intrinsic hv) c hr hr'

end Basis

end BKP.PaperSurface
