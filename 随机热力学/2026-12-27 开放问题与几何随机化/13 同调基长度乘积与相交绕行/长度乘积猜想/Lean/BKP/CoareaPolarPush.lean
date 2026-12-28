module

public import BKP.CoareaPolarIntegral

/-!
# 跨越赤道的径向投影

圆盘内的非零点映到同一射线的单位向量，盘外保持原点不动。
统一的点对估计同时处理同侧和异侧的两点，不切割接触赤道的参数集。
-/

@[expose] public noncomputable section

open Set Filter
open scoped Real Topology

namespace BKP.Coarea.Polar

def scale (r : ℝ) := max 1 r / r

def push (p : Point) : Point := scale (rad p) • p

theorem scale_pos {r : ℝ} (hr : 0 < r) : 0 < scale r := by unfold scale; positivity

theorem scale_mul {r : ℝ} (hr : 0 < r) : scale r * r = max 1 r :=
  div_mul_cancel₀ _ hr.ne'

theorem scale_anti {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : scale s ≤ scale r := by
  rw [scale,scale,div_le_div_iff₀ (hr.trans_le h) hr,max_mul_of_nonneg _ _ hr.le,
    max_mul_of_nonneg _ _ (hr.le.trans h),one_mul,one_mul,mul_comm s]
  exact max_le_max h le_rfl

theorem scale_inc {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    scale r * r ^ 2 ≤ scale s * s ^ 2 := by
  rw [pow_two,pow_two,← mul_assoc,← mul_assoc,scale_mul hr,scale_mul (hr.trans_le h)]
  exact mul_le_mul (max_le_max le_rfl h) h hr.le (by positivity)

theorem continuousAt_scale {r : ℝ} (hr : 0 < r) : ContinuousAt scale r := by
  unfold scale
  fun_prop (disch := positivity)

theorem continuousAt_push {p : Point} (hp : 0 < rad p) : ContinuousAt push p :=
  ((continuousAt_scale hp).comp continuous_rad.continuousAt).smul continuousAt_id

theorem push_outer {p : Point} (hp : 1 ≤ rad p) : push p = p := by
  have hn : rad p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [push,scale,max_eq_right hp,div_self hn,one_smul]

theorem push_pol {r : ℝ} (hr : 0 < r) (t : ℝ) : push (pol r t) = pol (max 1 r) t := by
  rw [push,rad_pol hr.le]
  ext <;> simp only [pol,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_assoc,scale_mul hr]

theorem rad_push {p : Point} (hp : 0 < rad p) : rad (push p) = max 1 (rad p) := by
  obtain ⟨t,_,he⟩ := exists_pol hp (sq_rad p).symm
  conv_lhs => rw [← he,push_pol hp]
  exact rad_pol (by positivity) t

theorem weight_scale {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (R : ℝ) :
    weight r * factor R r = R * scale r := by
  apply mul_right_cancel₀ hr.ne'
  rw [weight_factor hr, mul_assoc, scale_mul hr, max_eq_left hu, mul_one]

/-- 拉伸平方受两个端点径向倍数的乘积控制。 -/
theorem push_sq {p q : Point} (hp : 0 < rad p) (hq : 0 < rad q) :
    sq (push p - push q) ≤ scale (rad p) * scale (rad q) * sq (p-q) := by
  have hs : (scale (rad p) - scale (rad q)) *
      (scale (rad p) * rad p ^ 2 - scale (rad q) * rad q ^ 2) ≤ 0 := by
    rcases le_total (rad p) (rad q) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (scale_anti hp h))
        (sub_nonpos.mpr (scale_inc hp h))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (scale_anti hq h))
      (sub_nonneg.mpr (scale_inc hq h))
  rw [sq_rad,sq_rad] at hs
  simp only [push,sq,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hs ⊢
  linear_combination hs

theorem push_near {c : ℝ} (hc : 1 < c) {p : Point} (hp : 0 < rad p) :
    ∀ᶠ z : Point × Point in 𝓝 (p,p), sq (push z.1 - push z.2) ≤
      (c * scale (rad p)) ^ 2 * sq (z.1 - z.2) := by
  have he := (continuousAt_scale hp).comp (continuous_rad.continuousAt (x := p))
  have hl := he.eventually (gt_mem_nhds (lt_mul_of_one_lt_left (scale_pos hp) hc))
  have hn := continuous_rad.continuousAt.eventually (lt_mem_nhds hp)
  have ht := Filter.Eventually.and hn hl
  filter_upwards [prod_mem_nhds ht ht] with z hz
  apply (push_sq hz.1.1 hz.2.1).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg' _)
  rw [pow_two]
  exact mul_le_mul (le_of_lt hz.1.2) (le_of_lt hz.2.2) (scale_pos hz.2.1).le
    (mul_pos (zero_lt_one.trans hc) (scale_pos hp)).le

end BKP.Coarea.Polar
