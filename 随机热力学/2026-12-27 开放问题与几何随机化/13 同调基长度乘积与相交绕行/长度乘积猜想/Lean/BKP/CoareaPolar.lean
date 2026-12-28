module

public import BKP.Coarea
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# 封帽圆盘的极坐标

t 是以周为单位的参数，θ = 2πt 才是弧度。这里把半开一周上的单射、
满射和任意角度的微分统一起来，供缝合坐标、极点试探圈和长度比较使用。
-/

@[expose] public noncomputable section

open Set Function
open scoped Real ContDiff

namespace BKP.Coarea.Polar

/-- 半径平方，使用欧氏形式而非乘积空间的上确界范数。 -/
def sq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

def pol (r t : ℝ) : Point := (r * Real.cos (2 * π * t), r * Real.sin (2 * π * t))

theorem sq_nonneg' (p : Point) : 0 ≤ sq p := by unfold sq; positivity

@[simp] theorem sq_zero : sq 0 = 0 := by simp [sq]

@[simp] theorem pol_zero (t : ℝ) : pol 0 t = 0 := by simp [pol]

@[simp] theorem sq_pol (r t : ℝ) : sq (pol r t) = r ^ 2 := by
  simp only [pol, sq, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem pol_periodic (r : ℝ) : Periodic (pol r) 1 := by
  intro t
  simp only [pol, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem eq_of_pol_eq {r t u : ℝ} (hr : 0 < r) (h : pol r t = pol r u)
    (h₁ : t - u < 1) (h₂ : u - t < 1) : t = u := by
  have hp : 0 < 2 * π := by positivity
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * u) :=
    mul_left_cancel₀ hr.ne' (congrArg Prod.fst h)
  have hsin : Real.sin (2 * π * t) = Real.sin (2 * π * u) :=
    mul_left_cancel₀ hr.ne' (congrArg Prod.snd h)
  have he : Real.cos (2 * π * t - 2 * π * u) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← pow_two, ← pow_two, Real.cos_sq_add_sin_sq]
  have hl := mul_lt_mul_of_pos_left h₂ hp
  have hu := mul_lt_mul_of_pos_left h₁ hp
  apply mul_left_cancel₀ hp.ne'
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (x := 2 * π * t - 2 * π * u) (by linarith) (by linarith)).mp he)

theorem exists_pol {r : ℝ} {p : Point} (hr : 0 < r) (he : sq p = r ^ 2) :
    ∃ t ∈ Ico (0 : ℝ) 1, pol r t = p := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz : ‖z‖ = r := by
    have ha : ‖z‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [z, sq, pow_two] using he
    nlinarith [norm_nonneg z]
  have hne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hr)
  have hp : 0 < 2 * π := by positivity
  let t := z.arg / (2 * π)
  have ht : pol r t = p := by
    unfold pol t
    rw [mul_div_cancel₀ _ hp.ne', Complex.cos_arg hne, Complex.sin_arg, hz,
      mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
  by_cases hn : t < 0
  · have lo : -1 < t := (lt_div_iff₀ hp).mpr (by linarith [Complex.neg_pi_lt_arg z])
    exact ⟨t + 1, ⟨by linarith, by linarith⟩, (pol_periodic r t).trans ht⟩
  · have hi : t < 1 := (div_lt_iff₀ hp).mpr (by linarith [Complex.arg_le_pi z])
    exact ⟨t, ⟨le_of_not_gt hn, hi⟩, ht⟩

theorem contDiff_pol : ContDiff ℝ ∞ (fun z : Point => pol z.1 z.2) := by
  unfold pol
  fun_prop

/-- 微分中径向与切向正交。保留完整的周长因子，供后续投影比较。 -/
theorem sq_deriv_pol (r t : ℝ) (v : Point) :
    sq (fderiv ℝ (fun z : Point => pol z.1 z.2) (r, t) v) =
      v.1 ^ 2 + (r * (2 * π) * v.2) ^ 2 := by
  have ha := (hasFDerivAt_snd (𝕜 := ℝ) (p := (r, t))).const_mul (2 * π)
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (p := (r, t))
  have hd := (hr.mul ha.cos).prodMk (hr.mul ha.sin)
  rw [show fderiv ℝ (fun z : Point => pol z.1 z.2) (r, t) = _ from hd.fderiv]
  simp [sq]
  linear_combination (v.1 ^ 2 + (r * (2 * π) * v.2) ^ 2) *
    Real.cos_sq_add_sin_sq (2 * π * t)

/-- 仅极点退化。 -/
theorem injective_deriv_pol {r t : ℝ} (hr : 0 < r) :
    Injective (fderiv ℝ (fun z : Point => pol z.1 z.2) (r, t)) := by
  intro v u hu
  have he := sq_deriv_pol r t (v - u)
  rw [map_sub, hu, sub_self, sq_zero] at he
  have hz : r * (2 * π) * (v - u).2 = 0 := by
    nlinarith [sq_nonneg ((v - u).1)]
  have hx : (v - u).1 = 0 := by rw [hz] at he; nlinarith
  have hy := (mul_eq_zero.mp hz).resolve_left (by positivity)
  exact sub_eq_zero.mp (Prod.ext hx hy)

end BKP.Coarea.Polar
