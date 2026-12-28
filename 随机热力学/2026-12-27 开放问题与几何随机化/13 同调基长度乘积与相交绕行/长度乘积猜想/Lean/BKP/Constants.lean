module

public import BKP.Start
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# 原稿 §§1、4、5 中的常数

这里的 b 是模二第一 Betti 数。L 和原稿完全相同。面积已按 A = b 归一化。
几何输入是封帽面积上界、权重积分上界和缝的数量。它们不在本文件中假定为已证的几何定理。
-/
@[expose] public section

namespace BKP

noncomputable def L (b : ℕ) : ℝ := Real.log (2 * (b : ℝ)) / Real.log 2

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem L_eq {b : ℕ} (hb : 0 < b) :
    L b = 1 + Real.log (b : ℝ) / Real.log 2 := by
  have h : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [L, Real.log_mul (by norm_num) h.ne', add_div, div_self log_two_pos.ne']

theorem one_le_L {b : ℕ} (hb : 0 < b) : 1 ≤ L b := by
  rw [L_eq hb]
  exact le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hb)) log_two_pos.le)

theorem L_pos {b : ℕ} (hb : 0 < b) : 0 < L b :=
  lt_of_lt_of_le zero_lt_one (one_le_L hb)

theorem L_mono {n b : ℕ} (hn : 0 < n) (h : n ≤ b) : L n ≤ L b := by
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  apply Real.log_le_log (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

theorem harmonic_le_L {m b : ℕ} (hb : 0 < b) (hm : m ≤ b) :
    (harmonic m : ℝ) ≤ L b := by
  rcases Nat.eq_zero_or_pos m with hm0 | hpos
  · subst m
    simpa using (L_pos hb).le
  refine (harmonic_le_one_add_log m).trans ?_
  rw [L_eq hb]
  apply add_le_add_right
  have hlog : 0 ≤ Real.log (b : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hb)
  have h : Real.log (m : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  exact h.trans (le_div_iff₀ log_two_pos |>.2
    (mul_le_of_le_one_right hlog (by linarith [Real.log_two_lt_d9])))

theorem log_conversion {b : ℕ} (hb : 2 ≤ b) :
    64 * L b < 185 * Real.log (b : ℝ) := by
  have h : Real.log 2 ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hp := log_two_pos.trans_le h
  have hconst : (128 : ℝ) < 185 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [L_eq (by omega : 0 < b)]
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hconst hp]

/-- 式 (8) 的第二个界。2k + 4l 包含单侧缝的二重覆盖。 -/
theorem cap_area {b k l B : ℝ} (hl : 0 ≤ l) (hk : 0 ≤ k) (hr : 2*k+l ≤ b)
    (hB : B ≤ (21 / 20) * (b + (2*k+4*l)/(2*Real.pi))) :
    32 * B ≤ 40 * b + 17 * l := by
  have hat : (2*k+4*l)/(2*Real.pi) ≤ (2*k+4*l)/6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

/-- 式 (9)。W 包含所有极点附近的投影伸长。 -/
theorem cap_weight {b k l W : ℝ} (hk : 0 ≤ k) (hr : 2*k+l ≤ b)
    (hW : W ≤ (21 / 20) * (b + (2*k+4*l)/4)) :
    W ≤ (21 / 10) * b := by
  linarith

/-- 式 (11)。tree 和 chords 表示两组边各自的 ∑ dₑ cₑ。 -/
theorem graph_budget {b k : ℕ} {tree chords W : ℝ}
    (hb : 0 < b) (hr : 2*k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21/10 * (b : ℝ))
    (ht : tree ≤ 26 * (harmonic (2*k) : ℝ) * W)
    (hc : chords ≤ k) :
    tree + chords ≤ 56 * (b : ℝ) * L b := by
  have hb' : 0 ≤ (b : ℝ) := by positivity
  have hk : 2 * (k : ℝ) ≤ b := by exact_mod_cast hr
  have hL := one_le_L hb
  have hp := L_pos hb
  have ht' : tree ≤ 26 * L b * (21/10 * b) :=
    ht.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (harmonic_le_L hb hr) (by norm_num : (0:ℝ) ≤ 26)) hw).trans
      (mul_le_mul_of_nonneg_left hw' (by positivity)))
  have hbl : (b : ℝ) ≤ b * L b := le_mul_of_one_le_right hb' hL
  nlinarith

end BKP
