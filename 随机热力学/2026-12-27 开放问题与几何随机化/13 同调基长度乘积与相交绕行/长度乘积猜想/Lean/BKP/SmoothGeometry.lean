module

public import BKP.CoareaMotionTree
public import BKP.LevelArcs

/-!
# 从光滑曲面到分区树的估计和厚核的短基

将相同的面积规范和同一套光滑逼近分别用于引理 4 及引理 8–9。
分区树的输出在此只描述集合、距离、嵌套关系和加权周长。对厚曲面
把单位同调收缩长度条件换回原度量，不要求全曲面有统一尺度的坐标图。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter Manifold Bundle unitInterval
open scoped ENNReal Topology NNReal ContDiff Bundle

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

variable [CompactSpace M] [SecondCountableTopology M]

section Measure
variable [MeasurableSpace M] [BorelSpace M]
open BKP.Tree

theorem Coarea.tree_of_smooth {m : ℕ} (hm : 0 < m) (p : Fin m → M)
    (hp : Function.Injective p) (F : Finset M) {w : M → ℝ}
    (hc : ContinuousOn w (F : Set M)ᶜ)
    (hw : Measurable w) (hi : Integrable w (areaMeasure M))
    (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x) (hpos : 0 < ∫ x, w x ∂areaMeasure M) :
    ∃ T : Terminals M m, T.p = p ∧
      Nonempty (Construction T ((μH[1] : Measure M).withDensity
        (fun x => ENNReal.ofReal (w x))) (∫ x, w x ∂areaMeasure M) F) := by
  apply tree_of_motion hm p hp F hw hi hn hpos
  intro f hf R hR N s _ t ht h perm a j _ i
  exact Motion.region_arcs hc hf hR (lt_of_lt_of_le zero_lt_one ht.1) h perm a j i

end Measure

section Balls
open Singular
variable [MeasurableSpace M] [BorelSpace M]

theorem Ball.area_of_diagonal (h : Pair.DiagonalC2 M) (hs : UnitSystole M)
    (γ : ClosedGeodesic M) (hn : loopClass F₂ γ.path ≠ 0)
    (hh : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (c : I) {R : ℝ} (hp : 0 < R) (hR : R ≤ 1/4) :
    2 * R^2 ≤ (areaMeasure M).real (ball (γ.path c) R) := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  exact area_lower hs hn hh (sliceable_of_regular h regular_levels γ
    (Intersection.geodesic_flat_of_halves h γ hh) hh c) hp hR

variable [Nonempty M]

theorem Ball.embedded_of_diagonal (h : Pair.DiagonalC2 M) (hs : UnitSystole M)
    (hq : 0 < modTwoRank M) :
    Nonempty (Segments.ShortCore M (ENNReal.ofReal ((32 * surfaceArea M + modTwoRank M) / 2))) := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  have hi : Intrinsic M := riemannian_intrinsic
  obtain ⟨B,γ,hγ,_,hopt⟩ := shortest_sum_basis hi (local_null_ball F₂)
  have hd := Pair.sum_basis_halves hi B γ hγ hopt
  rw [← areaMeasure_univ]
  apply Segments.embedded_core_from_balls (areaMeasure M) hi hs (Segments.surface_nonBranching h)
    hq (fun i => (γ i).base) (fun i => (γ i).path)
    (fun i => (γ i).rectifiable) B (fun i => (hγ i).symm)
  intro i c
  have hn : loopClass F₂ (γ i).path ≠ 0 := by rw [hγ]; exact B.ne_zero i
  have hc := area_of_diagonal h hs (γ i) hn (hd i) c (R := 1/8) (by norm_num) (by norm_num)
  norm_num at hc
  exact hc

end Balls

open Singular

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [SecondCountableTopology M] in
theorem Pair.DiagonalC2.scale (h : Pair.DiagonalC2 M) {k : ℝ} (hk : 0 < k) :
    Pair.DiagonalC2 (MetricScale M hk) := by
  intro x
  let y := MetricScale.down hk x
  let V := (extChartAt J y).symm
  have he : Pair.squareDistance (extChartAt J x).symm =
      fun p => k ^ 2 * Pair.squareDistance V p := by
    funext p
    change (k * dist (V p.1) (V p.2)) ^ 2 = k ^ 2 * dist (V p.1) (V p.2) ^ 2
    exact mul_pow _ _ _
  rw [he]
  exact contDiffAt_const.mul (h y)

/-- 从原曲面的同调收缩长度条件推出缩放后的单位条件。 -/
theorem normalized_systole {X : Type*} [MetricSpace X]
    (ha : 0 < surfaceArea X) {b : ℕ} (hb : 0 < b)
    (hs : ∀ (x : X) (p : Path x x), loopClass F₂ p ≠ 0 →
      ENNReal.ofReal (Real.sqrt (surfaceArea X / b)) ≤ p.length) :
    UnitSystole (Normalized X ha hb) := by
  intro x p hp
  by_contra hn
  have hn' : loopClass F₂ (MetricScale.downPath (normalization_pos ha hb) p) ≠ 0 := hn
  have hl := hs _ _ hn'
  rw [denormalized_length ha hb p] at hl
  have hp' : p.length.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hp
  have hsqrt : 0 < Real.sqrt (surfaceArea X / b) := by positivity
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp.trans ENNReal.one_lt_top).ne) hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsqrt.le] at hr
  exact (mul_lt_of_lt_one_right hsqrt hp').not_ge hr

omit [SecondCountableTopology M] in
/-- 引理 9 直接给出的厚曲面结论。下界施加在非零模二同调闭路上，
与原度量中面积和秩确定的尺度比较。 -/
theorem short_basis_thick [ConnectedSpace M] (h : Pair.DiagonalC2 M)
    (hb : 0 < modTwoRank M) (hs : ∀ (x : M) (p : Path x x), loopClass F₂ p ≠ 0 →
      ENNReal.ofReal (Real.sqrt (surfaceArea M / modTwoRank M)) ≤ p.length) :
    HasShortBasis F₂ M (modTwoRank M) (33 * L (modTwoRank M)) := by
  have ha : 0 < surfaceArea M := surfaceArea_pos
  let Y := Normalized M ha hb
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  apply (short_basis_normalized_iff F₂ ha hb _).mpr
  have hC := Ball.core_of_diagonal (M := Y) (h.scale (normalization_pos ha hb))
    (normalized_systole ha hb hs) hb
  have hh : surfaceArea Y = (modTwoRank M : ℝ) := normalized_area ha hb
  have hl := L_pos hb
  have hd : (32 * surfaceArea Y + modTwoRank Y) * L (modTwoRank Y) =
      33 * L (modTwoRank M) * modTwoRank M := by
    rw [hh]
    change (32 * (modTwoRank M : ℝ) + modTwoRank M) * L (modTwoRank M) = _
    ring
  rw [hd] at hC
  obtain ⟨B,γ,hγ,hL⟩ := hC.geodesics riemannian_intrinsic (by positivity)
  exact ⟨γ,⟨B,hγ⟩,bound_from_sum hb (fun i => (γ i).len)
    (fun i => (γ i).len_pos.le) hL⟩

section Weight
open BKP.Tree
variable [MeasurableSpace M] [BorelSpace M]

/-- 引理 4 的权可以在有限个极点附近无界。极点处赋任意有限值，
既不影响面积积分，也不改变避开极点的边界长度。 -/
theorem Coarea.tree_of_weight {m : ℕ} (hm : 0 < m) (p : Fin m → M)
    (hp : Function.Injective p) (F : Finset M) {w : M → ℝ}
    (hc : ContinuousOn w (F : Set M)ᶜ) (hpos : ∀ x ∉ F, 0 < w x)
    (hi : Integrable w (areaMeasure M)) :
    ∃ T : Terminals M m, T.p = p ∧
      Nonempty (Construction T ((μH[1] : Measure M).withDensity
        (fun x => ENNReal.ofReal (w x))) (∫ x, w x ∂areaMeasure M) F) := by
  let _ : Nonempty M := ⟨p ⟨0,hm⟩⟩
  let _ : NullSingletonClass (μH[2] : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (by norm_num : (0:ℝ) < 2)
  let _ : NullSingletonClass (areaMeasure M) := by
    constructor
    intro x
    simp [areaMeasure]
  have hw : Measurable w := measurable_of_measurable_on_compl_finite (F : Set M)
    F.finite_toSet hc.domRestrict.measurable
  have ha : ∀ᵐ x ∂areaMeasure M, x ∉ F := by
    rw [ae_iff]
    simpa using F.finite_toSet.measure_zero (areaMeasure M)
  have hn : 0 ≤ᵐ[areaMeasure M] w := ha.mono fun x hx => (hpos x hx).le
  apply tree_of_smooth hm p hp F hc hw hi hn
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  have he : Function.support w =ᵐ[areaMeasure M] (univ : Set M) := by
    filter_upwards [ha] with x hx
    exact ⟨fun _ => mem_univ x,fun _ => (hpos x hx).ne'⟩
  rw [measure_congr he]
  have hh := surfaceArea_pos (M := M)
  rw [← areaMeasure_univ,measureReal_def] at hh
  exact (ENNReal.toReal_pos_iff.mp hh).1

end Weight

end BKP
