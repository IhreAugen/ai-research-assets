module

public import BKP.CoareaGradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# 光滑距离逼近的局部工具

把给定子集上的实值 Lipschitz 函数按原常数延拓到整个欧氏平面。
采用非负积分为一的光滑核卷积。平移保持两点距离，卷积的差商
是原函数相应差商的平均，因而同一 Lipschitz 常数仍然适用。
-/

@[expose] public noncomputable section

open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal ENNReal Convolution Classical

namespace BKP.Coarea.Smoothing

variable {v : Plane → ℝ} {K : ℝ≥0}

/-- 平面上与单位质量非负磨光核的卷积不扩大 Lipschitz 常数。 -/
theorem convolution_lipschitz (hv : LipschitzWith K v) (φ : ContDiffBump (0 : Plane)) :
    LipschitzWith K (φ.normed volume ⋆[lsmul ℝ ℝ, volume] v : Plane → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let F (z t : Plane) := φ.normed volume t * v (z-t)
  have hi (z : Plane) : Integrable (F z) volume := by
    have hc : Continuous (fun t : Plane ↦ v (z-t)) := hv.continuous.comp
      (continuous_const.sub continuous_id)
    exact (φ.continuous_normed.mul hc).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  let D := (K : ℝ) * dist x y
  change dist (∫ t, F x t) (∫ t, F y t) ≤ D
  rw [dist_eq_norm, ← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, φ.normed volume t * D := by
      apply integral_mono (hi x |>.sub (hi y) |>.norm) (φ.integrable_normed.mul_const D)
      intro t
      change ‖F x t - F y t‖ ≤ _
      unfold F
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t),
        ← dist_eq_norm]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa [D] using hv.dist_le_mul (x-t) (y-t)
    _ = D := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- 容许误差与 Lipschitz 常数独立选择。 -/
theorem plane_smooth (hv : LipschitzWith K v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      ∀ z, |g z - v z| ≤ δ := by
  let a := δ / ((K : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  let φ : ContDiffBump (0 : Plane) := ⟨a/2, a, half_pos ha, half_lt_self ha⟩
  refine ⟨_, ?_, convolution_lipschitz hv φ, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hv.continuous.locallyIntegrable
  · intro z
    rw [← Real.dist_eq]
    apply φ.dist_normed_convolution_le hv.continuous.aestronglyMeasurable
    intro x hx
    have ht : dist x z < a := hx
    have he : ((K : ℝ) + 1) * a = δ := mul_div_cancel₀ _ (by positivity)
    refine (hv.dist_le_mul x z).trans ?_
    nlinarith [K.coe_nonneg]

variable {X : Type*} {s : Set X} {u : X → ℝ} {A : X → Plane}

/-- 只要在 s 上 u 的变化可以用平面坐标 A 的距离控制，就能在该坐标下
任意逼近 u。延拓只在卷积时使用，最终只需要 s 上的值。 -/
theorem smooth_in_coords (h : ∀ x ∈ s, ∀ y ∈ s, dist (u x) (u y) ≤
    (K : ℝ) * dist (A x) (A y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      ∀ x ∈ s, |g (A x) - u x| ≤ δ := by
  let w := fun y : Plane ↦ if hy : y ∈ A '' s then u (Classical.choose hy) else 0
  have hw : ∀ x ∈ s, w (A x) = u x := by
    intro x hx
    have ha : A x ∈ A '' s := ⟨x,hx,rfl⟩
    simp only [w, dite_eq_left ha]
    have he := h _ (Classical.choose_spec ha).1 _ hx
    rw [(Classical.choose_spec ha).2, dist_self, mul_zero] at he
    exact dist_le_zero.mp he
  have hl : LipschitzOnWith K w (A '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hw x hx, hw y hy]
    exact h x hx y hy
  obtain ⟨v,hv,he⟩ := hl.extend_real
  obtain ⟨g,hg,hk,hi⟩ := plane_smooth hv hδ
  refine ⟨g,hg,hk,?_⟩
  intro x hx
  have hq : v (A x) = u x := (he (show A x ∈ A '' s from ⟨x,hx,rfl⟩)).symm.trans (hw x hx)
  rw [← hq]
  exact hi _

end BKP.Coarea.Smoothing
