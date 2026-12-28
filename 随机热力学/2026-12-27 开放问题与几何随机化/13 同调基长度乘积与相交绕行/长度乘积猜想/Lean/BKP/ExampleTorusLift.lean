module

public import BKP.ExampleTorusArea

/-!
# 单位方环面上的提升与长度

在平面提升上分割任意连续路径。短段的两端在同一商图中，
图的微分保持内积，所得总变差控制提升两端的欧氏距离。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Manifold Bundle BKP.Coarea BKP.Singular unitInterval
open scoped Bundle ContDiff Topology ENNReal RealInnerProductSpace Classical NNReal

namespace BKP.ExampleTorus

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000

theorem quotient_smooth : ContMDiff J J ∞ quotient := by
  intro v
  rw [contMDiffAt_iff_target]
  refine ⟨quotient_local.continuous.continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt]
  change ContDiffAt ℝ ∞ (chart (quotient v) ∘ quotient) v
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (translation _ _ (chart_source _))

theorem norm_tangent {x : T} (w : TangentSpace J x) :
    ‖w‖ = ‖(show Plane from w)‖ := by
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner (show Plane from w)]

theorem parameter_dist (p q : Point) :
    dist (parameter p) (parameter q) ≤ dist (Tube.coordinates.symm p) (Tube.coordinates.symm q) := by
  have hs : ContMDiff P J 1 parameter :=
    (quotient_smooth.comp Tube.planar_diff).of_le (by simp)
  have h := segment_bound parameter Tube.coordinates.symm.toContinuousLinearMap
    isOpen_univ hs.contMDiffOn convex_univ Subset.rfl (r := 1)
    (by
      intro z _ v
      rw [norm_tangent]
      have h' := patch_field 0 z v
      change (show Plane from mfderiv P J (patch 0).e z v) = _ at h'
      rw [patch_map] at h'
      rw [h', NNReal.coe_one, one_mul]
      exact le_rfl)
    (mem_univ p) (mem_univ q)
  rw [NNReal.coe_one, one_mul] at h
  exact h

/-- 直线段投影到商空间给出端点距离的上界。 -/
theorem quotient_dist (p q : Plane) :
    dist (quotient p) (quotient q) ≤ dist p q := by
  simpa [parameter] using parameter_dist (Tube.coordinates p) (Tube.coordinates q)

theorem chart_deriv (x : T) {y : T} (hy : y ∈ (chart x).source) (v : TangentSpace J y) :
    mfderiv J J (chart x) y v = (show Plane from v) := by
  have h : ContMDiffOn J J ∞ (chart x) (chart x).source :=
    contMDiffOn_chart («I» := J) (x := x)
  have hd := (h.contMDiffAt ((chart x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [mfderiv,ite_eq_left hd]
  let p := chart y y
  change fderivWithin ℝ (chart x ∘ (chart y).symm) (range (id : Plane → Plane)) p v = _
  rw [range_id,fderivWithin_univ,chart_inverse]
  have hp : quotient p = y := (congrFun (chart_inverse y) _).symm.trans
    ((chart y).left_inv (chart_source y))
  rw [(translation x p (by rwa [hp])).fderiv_eq]
  exact congrArg (fun f : Plane →L[ℝ] Plane ↦ f v)
    (((hasFDerivAt_id (𝕜 := ℝ) p).add_const (chart x (quotient p) - p)).fderiv)

/-- 在每个提升点附近，环境空间距离与平面距离相等。 -/
theorem local_distance (p : Plane) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧ ∀ v ∈ U, ∀ w ∈ U,
      dist (quotient v) (quotient w) = dist v w := by
  let x := quotient p
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((chart x).open_source.mem_nhds (chart_source x))
  have h : ContMDiffOn J J 1 (chart x) (chart x).source :=
    (contMDiffOn_chart («I» := J) (x := x) (n := ∞)).of_le (by simp)
  have hb := near_bound (chart x) hr (h.mono hs) (r := 1) zero_lt_one (by
    intro y hy w
    change ‖(show Plane from mfderiv J J (chart x) y w)‖ ≤ _
    rw [chart_deriv x (hs hy), NNReal.coe_one, one_mul, norm_tangent w])
  let δ := chart x (quotient p) - p
  have hu : ∀ᶠ q in 𝓝 p, quotient q ∈ Metric.ball x (r/4) ∧ chart x (quotient q) = q + δ := by
    filter_upwards [quotient_local.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (quotient p) (show 0 < r/4 by positivity)),
      translation x p (chart_source x)] with q hq hq'
    exact ⟨hq,hq'⟩
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hu
  refine ⟨U, ho, hp, ?_⟩
  intro v hv w hw
  have hv' : quotient v ∈ Metric.ball x (r/4) ∧ chart x (quotient v) = v + δ := hU hv
  have hw' : quotient w ∈ Metric.ball x (r/4) ∧ chart x (quotient w) = w + δ := hU hw
  apply le_antisymm (quotient_dist _ _)
  have hh := hb.dist_le_mul _ hv'.1 _ hw'.1
  simpa only [hv'.2,hw'.2,dist_add_right,NNReal.coe_one,one_mul] using hh

/-- 从任意指定的起点提升一条连续路径。 -/
theorem lift_path {x y : T} (p : Path x y) {a : Plane} (ha : quotient a = x) :
    ∃ u : C(I,Plane), u 0 = a ∧ ∀ t, quotient (u t) = p t := by
  have hc : IsCoveringMap wrap := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hf (f : C(T,Circle)) (b : ℝ) (hb : wrap b = f x) :
      ∃ u : C(I,ℝ), u 0 = b ∧ ∀ t, wrap (u t) = f (p t) := by
    have h₀ : (f.comp p.toContinuousMap) 0 = wrap b := by
      change f (p 0) = wrap b
      rw [p.source,hb]
    obtain ⟨u,hu,h₀'⟩ := hc.exists_path_lifts (f.comp p.toContinuousMap) b h₀
    exact ⟨u,h₀',fun t ↦ congrFun hu t⟩
  obtain ⟨u,hu,he⟩ := hf fst (Tube.coordinates a).1 (congrArg fst ha)
  obtain ⟨v,hv,hf'⟩ := hf snd (Tube.coordinates a).2 (congrArg snd ha)
  refine ⟨⟨fun t ↦ Tube.coordinates.symm (u t, v t),
    Tube.coordinates.symm.continuous.comp (u.continuous.prodMk v.continuous)⟩,?_,?_⟩
  · change Tube.coordinates.symm (u 0, v 0) = _
    rw [hu,hv,Prod.mk.eta,Tube.coordinates.symm_apply_apply]
  intro t
  change quotient (Tube.coordinates.symm (u t, v t)) = _
  simp only [quotient, Tube.coordinates.apply_symm_apply, he, hf']
  rfl

/-- 任意连续路径的长度都至少为给定提升的端点间距。 -/
theorem lift_bound {x y : T} (p : Path x y) (u : C(I,Plane))
    (hu : ∀ t, quotient (u t) = p t) : edist (u 0) (u 1) ≤ p.length := by
  choose U ho hp hb using local_distance
  have hc : univ ⊆ ⋃ z, u ⁻¹' U z := fun t _ ↦ mem_iUnion.mpr ⟨u t,hp (u t)⟩
  obtain ⟨t,ht,hm,⟨n,hn⟩,hw⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun z ↦ (ho z).preimage u.continuous) hc
  rw [Path.length_eq_eVariationOn]
  have h : edist (u 0) (u 1) ≤ ∑ i ∈ Finset.range n, edist (u (t i)) (u (t (i+1))) := by
    simpa only [ht,hn n le_rfl] using edist_le_range_sum_edist (fun i ↦ u (t i)) n
  refine h.trans (le_trans ?_ (eVariationOn.sum_le (f := p) (n := n) hm (fun _ ↦ mem_univ _)))
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨z,hz⟩ := hw i
  have e := hb z (u (t i)) (hz (left_mem_Icc.mpr (hm (Nat.le_succ i))))
    (u (t (i+1))) (hz (right_mem_Icc.mpr (hm (Nat.le_succ i))))
  rw [hu,hu] at e
  rw [edist_dist,edist_dist,dist_comm (p _), e]

/-- 距离下界只需逐一检查终点的所有提升。 -/
theorem dist_lower {a : Plane} {y : T} {r : ℝ}
    (h : ∀ b : Plane, quotient b = y → r ≤ dist a b) :
    r ≤ dist (quotient a) y := by
  by_contra! hlt
  obtain ⟨p,hp⟩ := Intrinsic.path_lt riemannian_intrinsic hlt
  obtain ⟨u,h₀,hu⟩ := lift_path p (a := a) rfl
  have hd := lt_of_le_of_lt (lift_bound p u hu) hp
  rw [h₀,edist_dist] at hd
  exact hd.not_ge (ENNReal.ofReal_le_ofReal (h _ ((hu 1).trans p.target)))

theorem lift_spacing {a b : ℝ} (h : wrap a = wrap b) (hne : a ≠ b) : 1 ≤ |a - b| := by
  let k := turns a - turns b
  have hk : (k : ℝ) = a - b := by
    rw [show (k : ℝ) = (turns a : ℝ) - turns b from Int.cast_sub _ _,
      turns_eq, turns_eq, h]
    ring
  have hn : k ≠ 0 := by
    intro hzero
    rw [hzero,Int.cast_zero] at hk
    exact hne (sub_eq_zero.mp hk.symm)
  rw [← hk,← Int.cast_abs]
  exact Int.cast_one_le_of_pos (abs_pos.mpr hn)

theorem deck_spacing {a b : Plane} (h : quotient a = quotient b) (hne : a ≠ b) : 1 ≤ dist a b := by
  rw [dist_eq_norm]
  have hm (i : Fin 2) : |a i - b i| ≤ ‖a - b‖ := by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) i
  by_cases he : a 0 = b 0
  · have hf : a 1 ≠ b 1 := fun ht ↦ hne (by ext i; fin_cases i <;> assumption)
    exact (lift_spacing (congrArg snd h) hf).trans (hm 1)
  · exact (lift_spacing (congrArg fst h) he).trans (hm 0)

/-- 端点在一个纤维内相距至少一，故半径二分之一以内恰好保距。 -/
theorem short_distance {a b : Plane} (h : dist a b ≤ 1/2) :
    dist (quotient a) (quotient b) = dist a b := by
  refine le_antisymm (quotient_dist a b) (dist_lower ?_)
  intro z hz
  by_cases he : z = b
  · rw [he]
  have hs := deck_spacing hz he
  linarith [dist_triangle_left z b a]

/-- 给定闭路如果有首尾相等的提升，就把提升线性收缩到其起点。 -/
theorem zero_of_closed_lift (R : Type*) [CommRing R] {x : T} (p : Path x x) (u : C(I,Plane))
    (hu : ∀ t, quotient (u t) = p t) (he : u 0 = u 1) : loopClass R p = 0 := by
  let H : C(I × I,T) :=
    ⟨fun z ↦ quotient ((1 - (z.1:ℝ)) • u z.2 + (z.1:ℝ) • u 0),
      quotient_local.continuous.comp (by fun_prop)⟩
  have h : loopClass R p = loopClass R (Path.refl x) := by
    apply free_homotopy R H
    · intro t
      change quotient ((1 - (0:ℝ)) • u t + (0:ℝ) • u 0) = _
      simp [hu]
    · intro t
      change quotient ((1 - (1:ℝ)) • u t + (1:ℝ) • u 0) = x
      simp [hu]
    · intro t
      change quotient ((1 - (t:ℝ)) • u 0 + (t:ℝ) • u 0) =
        quotient ((1 - (t:ℝ)) • u 1 + (t:ℝ) • u 0)
      rw [he]
  exact h.trans (Subtype.ext (constant_edge R x))

/-- 对任意基点、任意交换环，非零同调闭路的长度不小于一。 -/
theorem systolic_bound {R : Type*} [CommRing R] {x : T} (p : Path x x)
    (h : loopClass R p ≠ 0) : 1 ≤ p.length := by
  obtain ⟨a,ha⟩ := quotient_onto x
  obtain ⟨u,_,hu⟩ := lift_path p ha
  have he : quotient (u 0) = quotient (u 1) := by rw [hu,hu,p.source,p.target]
  have hn : u 0 ≠ u 1 := fun hh ↦ h (zero_of_closed_lift R p u hu hh)
  apply le_trans _ (lift_bound p u hu)
  rw [edist_dist,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (deck_spacing he hn)

end BKP.ExampleTorus
