module

public import BKP.CoareaPolarIntegral
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# 立体投影与球面距离的点对比较

把参数点抬到三维单位球，使用两个半径的夹角。由弦长公式与 sinc 的连续性
得到局部任意精度比较，避免在重合点或对跖点求 arccos 的导数。
-/

@[expose] public noncomputable section

open Set Filter InnerProductGeometry
open scoped Real RealInnerProductSpace Topology

namespace BKP.Coarea.Polar

/-- 单位球的北半部对应闭单位圆盘。 -/
def sphere (p : Point) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * p.1 / (1 + sq p), 2 * p.2 / (1 + sq p), (1 - sq p) / (1 + sq p)]

theorem sphere_inner (p q : Point) :
    ⟪sphere p, sphere q⟫ = 1 - 2 * sq (p - q) / ((1 + sq p) * (1 + sq q)) := by
  have hp : 0 < 1 + sq p := by linarith [sq_nonneg' p]
  have hq : 0 < 1 + sq q := by linarith [sq_nonneg' q]
  simp [sphere, PiLp.inner_apply, Fin.sum_univ_succ]
  field_simp
  simp only [sq, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp] theorem norm_sphere (p : Point) : ‖sphere p‖ = 1 := by
  have hn := sphere_inner p p
  rw [real_inner_self_eq_norm_sq, sub_self, sq_zero, mul_zero, zero_div, sub_zero] at hn
  nlinarith [norm_nonneg (sphere p)]

def theta (p q : Point) : ℝ := angle (sphere p) (sphere q)

theorem theta_eq (p q : Point) :
    theta p q = Real.arccos (1 - 2 * sq (p-q) / ((1 + sq p) * (1 + sq q))) := by
  simp [theta, angle, sphere_inner]

@[simp] theorem theta_self (p : Point) : theta p p = 0 := by
  simp [theta_eq]

theorem cos_theta (p q : Point) :
    Real.cos (theta p q) = 1 - 2 * sq (p-q) / ((1 + sq p) * (1 + sq q)) := by
  simp [theta, cos_angle, sphere_inner]

theorem triangle (u p q : Point) : |theta u p - theta u q| ≤ theta p q := by
  have ha := angle_le_angle_add_angle (sphere u) (sphere p) (sphere q)
  have hb := angle_le_angle_add_angle (sphere u) (sphere q) (sphere p)
  rw [angle_comm (sphere q) (sphere p)] at hb
  unfold theta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_theta : Continuous (fun z : Point × Point ↦ theta z.1 z.2) := by
  simp only [theta_eq]
  have hh : Continuous sq := by unfold sq; fun_prop
  apply Real.continuous_arccos.comp
  apply continuous_const.sub
  apply Continuous.div
  · fun_prop
  · fun_prop
  intro z
  exact mul_ne_zero (by linarith [sq_nonneg' z.1]) (by linarith [sq_nonneg' z.2])

theorem sinc_chord (x : ℝ) :
    (x * Real.sinc (x / 2)) ^ 2 = 2 * (1 - Real.cos x) := by
  have hs : x * Real.sinc (x / 2) = 2 * Real.sin (x / 2) := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num))]
    field_simp
  have he := Real.cos_two_mul (x / 2)
  rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)] at he
  rw [hs,mul_pow,Real.sin_sq,he]
  ring

/-- 实际半径为 R 时的弦长平方。 -/
theorem chord (R : ℝ) (p q : Point) :
    (R * theta p q) ^ 2 * Real.sinc (theta p q / 2) ^ 2 =
      factor R (rad p) * factor R (rad q) * sq (p - q) := by
  rw [mul_pow, mul_assoc, ← mul_pow, sinc_chord, cos_theta]
  unfold factor
  rw [sq_rad, sq_rad]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem near_chord {R c : ℝ} (hR : 0 < R) (hc : 1 < c) (z : Point) :
    ∀ᶠ a : Point × Point in 𝓝 (z,z), (R * theta a.1 a.2) ^ 2 ≤
      (c * factor R (rad z)) ^ 2 * sq (a.1 - a.2) := by
  let d := fun p ↦ factor R (rad p)
  have hd : Continuous d := (continuous_factor R).comp continuous_rad
  have hp : 0 < d z := factor_pos hR _
  have he : ∀ᶠ a : Point × Point in 𝓝 (z,z), d a.1 * d a.2 <
      (c * d z) ^ 2 * Real.sinc (theta a.1 a.2 / 2) ^ 2 := by
    have h₁ : Continuous (fun a : Point × Point ↦ d a.1 * d a.2) :=
      (hd.comp continuous_fst).mul (hd.comp continuous_snd)
    have h₂ : Continuous (fun a : Point × Point ↦
        (c * d z) ^ 2 * Real.sinc (theta a.1 a.2 / 2) ^ 2) :=
      continuous_const.mul ((Real.continuous_sinc.comp (continuous_theta.div_const _)).pow _)
    refine h₁.continuousAt.eventually_lt h₂.continuousAt ?_
    simp only [theta_self,zero_div,Real.sinc_zero,one_pow,mul_one]
    rw [← pow_two]
    exact pow_lt_pow_left₀ (lt_mul_of_one_lt_left hp hc) hp.le (by norm_num)
  filter_upwards [he] with a ha
  have hpos : 0 < Real.sinc (theta a.1 a.2 / 2) ^ 2 := by
    have hh : 0 < d a.1 * d a.2 := mul_pos (factor_pos hR _) (factor_pos hR _)
    exact pos_of_mul_pos_right (hh.trans ha) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  rw [chord, mul_right_comm _ (sq _)]
  exact mul_le_mul_of_nonneg_right ha.le (sq_nonneg' _)

open unitInterval BKP.Tree.Paired

theorem theta_rim (u v : I) :
    theta (pol 1 u) (pol 1 v) = 2 * π * min |(u:ℝ) - v| (1 - |(u:ℝ) - v|) := by
  have h : |(u:ℝ) - v| ≤ 1 := abs_le.mpr
    ⟨by linarith [u.property.1,v.property.2], by linarith [v.property.1,u.property.2]⟩
  have hm : 0 ≤ min |(u:ℝ) - v| (1 - |(u:ℝ) - v|) := le_min (abs_nonneg _) (by linarith)
  have hlo := mul_nonneg (show 0 ≤ 2 * π by positivity) hm
  have hhi : 2 * π * min |(u:ℝ) - v| (1 - |(u:ℝ) - v|) ≤ π := by
    have he := shortArc_half (show 0 ≤ 2 * π by positivity) u v
    unfold shortArc at he
    linarith
  have hc : Real.cos (2 * π * min |(u:ℝ) - v| (1 - |(u:ℝ) - v|)) =
      Real.cos (2 * π * u - 2 * π * v) := by
    rw [← mul_sub]
    have ha : Real.cos (2 * π * |(u:ℝ)-v|) = Real.cos (2 * π * ((u:ℝ) - v)) := by
      rw [← abs_of_pos (show 0 < 2 * π by positivity), ← abs_mul, Real.cos_abs,
        abs_of_pos (show 0 < 2 * π by positivity)]
    rcases le_total |(u:ℝ)-v| (1 - |(u:ℝ)-v|) with hl | hl
    · rw [min_eq_left hl,ha]
    · rw [min_eq_right hl,mul_sub,mul_one,Real.cos_two_pi_sub,ha]
  rw [theta_eq, ← Real.arccos_cos hlo hhi, hc]
  congr 1
  rw [sq_pol, sq_pol, Real.cos_sub]
  simp only [sq,pol,Prod.fst_sub,Prod.snd_sub,one_mul]
  linear_combination -1/2 * Real.cos_sq_add_sin_sq (2 * π * (u:ℝ))
    - 1/2 * Real.cos_sq_add_sin_sq (2 * π * (v:ℝ))

/-- 两赤道端点之间的球心角乘半径正好是短弧长，包括对跖点。 -/
theorem rim_distance (R : ℝ) (u v : I) :
    R * theta (pol 1 u) (pol 1 v) = shortArc (2 * π * R) u v := by
  rw [theta_rim,shortArc]
  ring

end BKP.Coarea.Polar
