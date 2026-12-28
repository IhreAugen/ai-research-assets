module

public import BKP.Constants
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalities

/-!
# 第 5 节最后一段，保持每一对的乘积

按式 (13) 排列指标。X、Z、D、G 分别是厚核、单侧缝、所选边界分支和横穿圈的长度。
前两个集合或配对集合都可以为空。这里从实际长度的估计推出式 (1) 的数值界。
输入仍需由曲面几何和基的构造来给出。
-/

@[expose] public section

namespace BKP
open Finset

/-- 式 (13) 的指标顺序，右边两个副本按同一 i 配成对。 -/
abbrev Blocks (q l k : ℕ) := Fin q ⊕ Fin l ⊕ Fin k ⊕ Fin k

variable {q l k b : ℕ}

theorem card_blocks (h : q + l + 2*k = b) : Fintype.card (Blocks q l k) = b := by
  simp only [Blocks, Fintype.card_sum, Fintype.card_fin]
  omega

def blocks (X : Fin q → ℝ) (Z : Fin l → ℝ) (D G : Fin k → ℝ) :
    Blocks q l k → ℝ :=
  Sum.elim X (Sum.elim Z (Sum.elim D G))

noncomputable def pairMean (D G : Fin k → ℝ) (i : Fin k) := Real.sqrt (D i * G i)

theorem blocks_nonneg {X : Fin q → ℝ} {Z : Fin l → ℝ} {D G : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hz : ∀ i, 0 ≤ Z i)
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i) :
    ∀ i, 0 ≤ blocks X Z D G i := by
  rintro (i|i|i|i)
  · exact hx i
  · exact hz i
  · exact hd i
  · exact hg i

theorem sum_blocks (X : Fin q → ℝ) (Z : Fin l → ℝ) (D G : Fin k → ℝ) :
    ∑ i, blocks X Z D G i =
      (∑ i, X i) + ((∑ i, Z i) + ((∑ i, D i) + ∑ i, G i)) := by
  simp [blocks, Blocks, Fintype.sum_sum_type]

theorem prod_blocks (X : Fin q → ℝ) (Z : Fin l → ℝ) (D G : Fin k → ℝ) :
    ∏ i, blocks X Z D G i =
      (∏ i, X i) * ((∏ i, Z i) * ∏ i, D i * G i) := by
  simp [blocks, Blocks, Fintype.prod_sum_type, prod_mul_distrib]

/-- 只在做数值估计时替换两个长度。没有替换已经选出的同调基。 -/
theorem preserve_product (X : Fin q → ℝ) (Z : Fin l → ℝ) {D G : Fin k → ℝ}
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i) :
    (∏ i, blocks X Z D G i) = ∏ i, blocks X Z (pairMean D G) (pairMean D G) i := by
  rw [prod_blocks, prod_blocks]
  have hi : ∀ i, pairMean D G i * pairMean D G i = D i * G i :=
    fun i => Real.mul_self_sqrt (mul_nonneg (hd i) (hg i))
  simp_rw [hi]

/-- 式 (14) 右端由 112 放宽到 128 之前的显式误差。 -/
theorem pay_connectors {P C D G : Fin k → ℝ} {b : ℕ} {ε : ℝ}
    (hg : ∀ i, 0 ≤ G i) (hc : ∀ i, 0 ≤ C i)
    (hdc : ∀ i, D i ≤ C i) (hgp : ∀ i, G i ≤ P i + ε)
    (hgraph : ∑ i, P i * C i ≤ 112 * (b : ℝ) * L b ^ 2)
    (heps : ε * (∑ i, C i) ≤ 16 * (b : ℝ) * L b ^ 2) :
    ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2 := by
  calc
    _ ≤ ∑ i, (P i + ε) * C i := by
      apply sum_le_sum
      intro i _
      rw [mul_comm (D i)]
      exact (mul_le_mul_of_nonneg_left (hdc i) (hg i)).trans
        (mul_le_mul_of_nonneg_right (hgp i) (hc i))
    _ = (∑ i, P i * C i) + ε * (∑ i, C i) := by
      simp_rw [add_mul, sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith

/-- 选定有限图后，给出同时适用于全部连接弧的严格正误差。 -/
theorem connector_tolerance (hb : 0 < b) {C : Fin k → ℝ}
    (hc : ∀ i, 0 ≤ C i) :
    ∃ ε : ℝ, 0 < ε ∧ ε * (∑ i, C i) ≤ 16 * (b : ℝ) * L b ^ 2 := by
  have hC : 0 ≤ ∑ i, C i := sum_nonneg fun i _ => hc i
  have hL := L_pos hb
  let t : ℝ := 16 * (b : ℝ) * L b ^ 2
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < 1 + ∑ i, C i := by positivity
  refine ⟨t / (1 + ∑ i, C i), div_pos ht hp, ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (div_pos ht hp).le).trans (div_mul_cancel₀ t hp.ne').le

/-- Cauchy--Schwarz。特意不除以 k，保证 k=0 也适用。 -/
theorem pair_mean_sq {D G : Fin k → ℝ} (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i) :
    (∑ i, pairMean D G i) ^ 2 ≤ (k : ℝ) * ∑ i, D i * G i := by
  have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := pairMean D G)
  have hi : ∀ i, (pairMean D G i)^2 = D i * G i :=
    fun i => Real.sq_sqrt (mul_nonneg (hd i) (hg i))
  simpa only [hi, card_univ, Fintype.card_fin] using hs

/-- 原稿用到的平方非负性。l 靠近 b 时要保留 l 项。 -/
theorem pair_envelope {B Z : ℝ} (hz : 0 ≤ Z) (hle : Z ≤ B) :
    16 * Real.sqrt (B * (B - Z)) ≤ 20 * B - 16 * Z := by
  have hb : 0 ≤ B := hz.trans hle
  have h := sq_nonneg (Real.sqrt (B-Z) - Real.sqrt B / 2)
  rw [Real.sqrt_mul hb]
  nlinarith [Real.sq_sqrt hb, Real.sq_sqrt (sub_nonneg.mpr hle)]

theorem pair_sum_bound (hb : 0 < b) (hr : 2*k + l ≤ b)
    {D G : Fin k → ℝ} (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2) :
    2 * (∑ i, pairMean D G i) ≤ (20 * (b : ℝ) - 16 * l) * L b := by
  have hL := L_pos hb
  have hl : (l : ℝ) ≤ b := by exact_mod_cast (show l ≤ b by omega)
  have hk : 2 * (k : ℝ) ≤ (b : ℝ) - l := le_sub_iff_add_le.mpr (by exact_mod_cast hr)
  have hsq := (pair_mean_sq hd hg).trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k))
  have hS : 0 ≤ ∑ i, pairMean D G i := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_envelope (Nat.cast_nonneg l) hl) hL.le)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow _ (L b), mul_pow 16, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg b)
    (sub_nonneg.mpr hl))]
  have hq := mul_le_mul_of_nonneg_right hk (show 0 ≤ (b : ℝ) * L b ^ 2 by positivity)
  nlinarith only [hsq, hq]

/-- 由实际各块长度合成几何平均上界，式 (13)--(14)。
厚核允许的额外长度 bL_b 大于任意小的提升误差。
没有关于这些长度来自哪一种曲面的隐含条件。 -/
theorem assembly_normalized
    (hb : 0 < b) (hr : q + l + 2*k = b)
    {X : Fin q → ℝ} {Z : Fin l → ℝ} {D G : Fin k → ℝ} {B : ℝ}
    (hx : ∀ i, 0 ≤ X i) (hz : ∀ i, 0 ≤ Z i)
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hB : 32 * B ≤ 40 * (b : ℝ) + 17 * l)
    (hcore : ∑ i, X i ≤ (32 * B + q) * L b + b * L b)
    (hside : ∀ i, Z i ≤ 1)
    (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2) :
    (∏ i, blocks X Z D G i) ^ ((b : ℝ)⁻¹) ≤ 64 * L b := by
  have hL := L_pos hb
  have hb' : 0 < (b : ℝ) := by positivity
  have hZ : ∑ i, Z i ≤ (l : ℝ) * L b := by
    calc
      _ ≤ ∑ _i : Fin l, L b := sum_le_sum fun i _ => (hside i).trans (one_le_L hb)
      _ = _ := by simp
  have hP := pair_sum_bound hb (pair_count hr) hd hg hp
  have hcount : 2 * (l : ℝ) + q ≤ 2 * (b : ℝ) := by exact_mod_cast remaining_count hr
  let Y := blocks X Z (pairMean D G) (pairMean D G)
  have hY : ∀ i, 0 ≤ Y i := blocks_nonneg hx hz (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _)
  have hsum : ∑ i, Y i ≤ 64 * L b * b := by
    unfold Y
    rw [sum_blocks]
    nlinarith only [hcore, hZ, hP, mul_le_mul_of_nonneg_right hB hL.le,
      mul_le_mul_of_nonneg_right hcount hL.le, mul_nonneg hb'.le hL.le]
  have hcard : ∑ _ : Blocks q l k, (1 : ℝ) = b := by
    simp only [sum_const, card_univ, card_blocks hr, nsmul_eq_mul, mul_one]
  have ham := Real.geom_mean_le_arith_mean univ (fun _ => 1) Y (fun _ _ => zero_le_one)
    (by rw [hcard]; exact hb') (fun i _ => hY i)
  rw [preserve_product X Z hd hg]
  apply le_trans _ ((div_le_iff₀ hb').mpr hsum)
  simpa only [Real.rpow_one, one_mul, hcard] using ham

/-- 从 A=b 恢复到面积 A，并容许每条曲线再换为同一自由同伦类中的长度极小者。 -/
theorem restore_area {ι : Type*} [Fintype ι] (hb : 0 < b) (hc : Fintype.card ι = b)
    {A : ℝ} (_ha : 0 ≤ A) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hscale : ∀ i, v i ≤ Real.sqrt (A / b) * u i)
    (hn : (∏ i, u i) ^ ((b : ℝ)⁻¹) ≤ 64 * L b) :
    (∏ i, v i) ^ ((b : ℝ)⁻¹) ≤ 64 * L b * Real.sqrt (A / b) := by
  have hp := prod_le_prod₀ (s := univ) (fun i _ => hv i) (fun i _ => hscale i)
  rw [prod_mul_distrib, prod_const, card_univ, hc] at hp
  apply le_trans (Real.rpow_le_rpow (prod_nonneg fun i _ => hv i) hp (by positivity))
  rw [Real.mul_rpow (by positivity) (prod_nonneg fun i _ => hu i),
    Real.pow_rpow_inv_natCast (by positivity) hb.ne', mul_comm]
  exact mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)

end BKP
