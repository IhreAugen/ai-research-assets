module

public import BKP.Assembly

/-!
# 逐行核算第 5 节的连接误差、成对平方根和最终余量

同一计算允许某一块为空。所有算术界限只要求非负长度。
-/

@[expose] public noncomputable section

open Finset

namespace BKP.PaperAssembly

variable {q l k b : ℕ}

/-- 整条闭路的连接预算。 -/
def allowance (b : ℕ) (C : Fin k → ℝ) : ℝ :=
  16 * (b : ℝ) * L b ^ 2 / (1 + ∑ i, C i)

theorem allowance_pos (hb : 0 < b) {C : Fin k → ℝ} (hc : ∀ i, 0 ≤ C i) :
    0 < allowance b C ∧ allowance b C * (∑ i, C i) ≤ 16 * (b : ℝ) * L b ^ 2 := by
  have hC : 0 ≤ ∑ i, C i := sum_nonneg fun i _ ↦ hc i
  have hL := L_pos hb
  have ha : 0 < allowance b C := by unfold allowance; positivity
  refine ⟨ha, ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    ha.le).trans (div_mul_cancel₀ _ (show 1 + ∑ i, C i ≠ 0 by positivity)).le

/-- 从配对乘积和过渡到替换后长度和，不除以 k。 -/
theorem pair_steps (hb : 0 < b) (hr : 2 * k + l ≤ b)
    {D G : Fin k → ℝ} (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2) :
    2 * (∑ i, pairMean D G i) ≤ 2 * Real.sqrt (k * ∑ i, pairMean D G i ^ 2) ∧
    2 * Real.sqrt (k * ∑ i, pairMean D G i ^ 2) ≤
      2 * Real.sqrt (128 * (k : ℝ) * b) * L b ∧
    2 * Real.sqrt (128 * (k : ℝ) * b) * L b ≤ 16 * Real.sqrt (b * ((b : ℝ) - l)) * L b ∧
    16 * Real.sqrt (b * ((b : ℝ) - l)) * L b ≤ (20 * (b : ℝ) - 16 * l) * L b := by
  have hL := L_pos hb
  have hl : (l : ℝ) ≤ b := by exact_mod_cast (show l ≤ b by omega)
  have hk : 2 * (k : ℝ) ≤ (b : ℝ) - l := le_sub_iff_add_le.mpr (by exact_mod_cast hr)
  have hs : ∀ i, pairMean D G i ^ 2 = D i * G i :=
    fun i ↦ Real.sq_sqrt (mul_nonneg (hd i) (hg i))
  have hm : 0 ≤ ∑ i, D i * G i := sum_nonneg fun i _ ↦ mul_nonneg (hd i) (hg i)
  simp_rw [hs]
  refine ⟨?_, ?_, ?_, mul_le_mul_of_nonneg_right (pair_envelope (Nat.cast_nonneg l) hl) hL.le⟩
  · exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pair_mean_sq hd hg)) (by norm_num)
  · rw [mul_assoc 2]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k)]
  · apply mul_le_mul_of_nonneg_right _ hL.le
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt
      (mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hl))]
    nlinarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg b)]

/-- 各块的合计先给出系数 61 b + 2 l + q，再给出 63 b，最终还有严格余量。 -/
theorem sum_steps (hb : 0 < b) (hr : q + l + 2 * k = b)
    {X : Fin q → ℝ} {Z : Fin l → ℝ} {D G : Fin k → ℝ} {B : ℝ}
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hB : 32 * B ≤ 40 * (b : ℝ) + 17 * l)
    (hcore : ∑ i, X i ≤ (32 * B + q) * L b + b * L b)
    (hside : ∀ i, Z i ≤ 1)
    (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2) :
    (∑ i, blocks X Z (pairMean D G) (pairMean D G) i) ≤
      (61 * (b : ℝ) + 2 * l + q) * L b ∧
    (61 * (b : ℝ) + 2 * l + q) * L b ≤ 63 * b * L b ∧
    63 * (b : ℝ) * L b < 64 * b * L b := by
  have hL := L_pos hb
  have hZ : ∑ i, Z i ≤ (l : ℝ) * L b := by
    calc
      _ ≤ ∑ _i : Fin l, L b := sum_le_sum fun i _ ↦ (hside i).trans (one_le_L hb)
      _ = _ := by simp
  have hP := pair_sum_bound hb (pair_count hr) hd hg hp
  have hcount : 2 * (l : ℝ) + q ≤ 2 * (b : ℝ) := by exact_mod_cast remaining_count hr
  rw [sum_blocks]
  refine ⟨?_, mul_le_mul_of_nonneg_right ?_ hL.le, mul_lt_mul_of_pos_right ?_ hL⟩
  · nlinarith only [hcore, hZ, hP, mul_le_mul_of_nonneg_right hB hL.le]
  · linarith
  · linarith [(show 0 < (b : ℝ) by positivity)]

/-- 归一化面积下保留 63 的算术结论。 -/
theorem normalized_63
    (hb : 0 < b) (hr : q + l + 2*k = b)
    {X : Fin q → ℝ} {Z : Fin l → ℝ} {D G : Fin k → ℝ} {B : ℝ}
    (hx : ∀ i, 0 ≤ X i) (hz : ∀ i, 0 ≤ Z i)
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hB : 32 * B ≤ 40 * (b : ℝ) + 17 * l)
    (hcore : ∑ i, X i ≤ (32 * B + q) * L b + b * L b)
    (hside : ∀ i, Z i ≤ 1)
    (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2) :
    (∏ i, blocks X Z D G i) ^ ((b : ℝ)⁻¹) ≤ 63 * L b := by
  have hb' : 0 < (b : ℝ) := by positivity
  let Y := blocks X Z (pairMean D G) (pairMean D G)
  have hY : ∀ i, 0 ≤ Y i := blocks_nonneg hx hz (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _)
  have hsum : ∑ i, Y i ≤ 63 * L b * b := by
    obtain ⟨h₁,h₂,_⟩ := sum_steps hb hr hd hg hB hcore hside hp
    exact (h₁.trans h₂).trans_eq (by ring)
  have hcard : ∑ _ : Blocks q l k, (1 : ℝ) = b := by
    simp only [sum_const, card_univ, card_blocks hr, nsmul_eq_mul, mul_one]
  have ham := Real.geom_mean_le_arith_mean univ (fun _ => 1) Y (fun _ _ => zero_le_one)
    (by rw [hcard]; exact hb') (fun i _ => hY i)
  rw [preserve_product X Z hd hg]
  apply le_trans _ ((div_le_iff₀ hb').mpr hsum)
  simpa only [Real.rpow_one, one_mul, hcard] using ham

end BKP.PaperAssembly
