module

public import BKP.CoareaPolarDisk
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 半球的两种面积

在单位圆盘中使用立体投影，半球物理半径为 R，赤道周长为 2πR。
极点的权重值定为零。用非负积分的极坐标换元先消去其邻域的 1/r 奇性，
然后仅需计算闭区间上连续函数的积分。
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal Topology

namespace BKP.Coarea.Polar

def factor (R r : ℝ) : ℝ := 2 * R / (1 + r ^ 2)

def weight (r : ℝ) : ℝ := (1 + r ^ 2) / (2 * r)

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]

@[simp] theorem weight_one : weight 1 = 1 := by norm_num [weight]

theorem factor_pos {R : ℝ} (hR : 0 < R) (r : ℝ) : 0 < factor R r := by
  unfold factor
  positivity

theorem continuous_factor (R : ℝ) : Continuous (factor R) := by
  unfold factor
  fun_prop (disch := intro _; positivity)

theorem weight_pos {r : ℝ} (hr : 0 < r) : 0 < weight r := by
  unfold weight
  positivity

theorem weight_ge_one {r : ℝ} (hr : 0 < r) : 1 ≤ weight r := by
  rw [weight, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (r-1)]

theorem continuousAt_weight {r : ℝ} (hr : 0 < r) : ContinuousAt weight r := by
  unfold weight
  fun_prop (disch := positivity)

theorem measurable_weight : Measurable weight := by unfold weight; fun_prop

theorem weight_factor {r : ℝ} (hr : 0 < r) (R : ℝ) : weight r * factor R r * r = R := by
  unfold weight factor
  field_simp

theorem rad_polarCoord {z : Point} (hz : z ∈ polarCoord.target) :
    rad (polarCoord.symm z) = z.1 := by
  exact congrArg Prod.fst (polarCoord.right_inv hz)

/-- 参数 t 本来以周计数。此处直接使用 Mathlib 中以弧度计数的雅可比。 -/
theorem radial_integral (r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in closedDisk r, f (rad p) ∂plane) =
      (∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal x * f x) * ENNReal.ofReal (2 * π) := by
  let A := Ioc (0 : ℝ) r ×ˢ Ioo (-π) π
  let F (p : Point) := ENNReal.ofReal p.1 * f p.1
  have hm : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioo
  have hs : A ⊆ polarCoord.target := fun _ h ↦ ⟨h.1.1,h.2⟩
  have hF : Measurable F := measurable_fst.ennreal_ofReal.mul (hf.comp measurable_fst)
  change (∫⁻ p in closedDisk r, f (rad p)) = _
  rw [← lintegral_indicator (closed_disk _).measurableSet, ← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ z in polarCoord.target, A.indicator F z := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro z hz
      have h₁ : 0 < z.1 := hz.1
      have h₂ : z.2 ∈ Ioo (-π) π := hz.2
      simp [indicator, closedDisk, A, F, rad_polarCoord hz, h₁, h₂, mul_ite, -polarCoord_symm_apply]
    _ = ∫⁻ z in A, F z ∂(volume.prod volume) := by
      rw [lintegral_indicator hm, Measure.restrict_restrict hm, inter_eq_left.mpr hs]
      rfl
    _ = _ := by
      rw [setLIntegral_prod _ hF.aemeasurable]
      simp only [F, setLIntegral_const, Real.volume_Ioo, show π - -π = 2 * π by ring]
      exact lintegral_mul_const _ (measurable_id.ennreal_ofReal.mul hf)

/-- 极坐标消奇后只在正半轴上识别被积函数即可。 -/
theorem radial_unit {f g : ℝ → ℝ} (hf : Measurable f) (hg : Continuous g)
    (hn : ∀ x > 0, 0 ≤ g x) (he : ∀ x > 0, x * f x = g x) :
    (∫⁻ p in closedDisk 1, ENNReal.ofReal (f (rad p)) ∂plane) =
      ENNReal.ofReal ((∫ x in (0 : ℝ)..1, g x) * (2 * π)) := by
  rw [radial_integral _ hf.ennreal_ofReal, ENNReal.ofReal_mul' (show 0 ≤ 2 * π by positivity)]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hn _ hx.1)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [← ENNReal.ofReal_mul hx.1.le,he x hx.1]

/-- 原半球的面积，与周长 a 的关系为 a²/(2π)。 -/
theorem hemisphere (R : ℝ) :
    (∫⁻ p in closedDisk 1, ENNReal.ofReal (factor R (rad p) ^ 2) ∂plane) =
      ENNReal.ofReal ((2 * π * R) ^ 2 / (2 * π)) := by
  let f := fun x ↦ factor R x ^ 2
  let g := fun x ↦ x * f x
  have hf : Continuous f := (continuous_factor _).pow _
  have hg : Continuous g := continuous_id.mul hf
  have he : (∫ x in (0:ℝ)..1, g x) = R ^ 2 := by
    let F := fun x : ℝ ↦ -2 * R ^ 2 / (1 + x ^ 2)
    have hd : ∀ x : ℝ, HasDerivAt F (g x) x := by
      intro x
      have ha := ((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)
      convert! (hasDerivAt_const x (-2 * R ^ 2)).div ha (by simp only [Pi.pow_apply]; positivity) using 1
      unfold g f factor
      simp only [Pi.pow_apply]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (hg.intervalIntegrable _ _)]
    unfold F
    ring
  rw [radial_unit hf.measurable hg (by intros; unfold g f; positivity) (fun _ _ ↦ rfl),he]
  congr 1
  field_simp

/-- 加权半球面积，精确为赤道周长平方的四分之一。 -/
theorem weighted_hemisphere (R : ℝ) :
    (∫⁻ p in closedDisk 1, ENNReal.ofReal (factor R (rad p) ^ 2 * weight (rad p)) ∂plane) =
      ENNReal.ofReal ((2 * π * R) ^ 2 / 4) := by
  let f := fun x ↦ factor R x ^ 2 * weight x
  let g := fun x : ℝ ↦ (2 * R ^ 2) * (1 / (1 + x ^ 2))
  have hf : Measurable f := ((continuous_factor R).measurable.pow_const _).mul measurable_weight
  have hg : Continuous g := by
    unfold g
    fun_prop (disch := intro _; positivity)
  have hconv : ∀ x > 0, x * f x = g x := by
    intro x hx
    unfold g f factor weight
    field_simp
  have he : (∫ x in (0:ℝ)..1, g x) = R ^ 2 * π / 2 := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_one_div_one_add_sq,
      Real.arctan_one, Real.arctan_zero]
    ring
  rw [radial_unit hf hg (by intros; unfold g; positivity) hconv,he]
  congr 1
  ring

end BKP.Coarea.Polar
