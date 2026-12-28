module
public import BKP.Rounding
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 路径空间内的光滑性

连续速度构成 Banach 空间。先证逐点作用的光滑性，再构造从初速度积分出
位置的有界线性算子。这样端点问题可直接用 Banach 空间逆函数定理处理。
-/

@[expose] public noncomputable section

open scoped Topology ContDiff
open Set Filter unitInterval MeasureTheory
namespace BKP.Velocity
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- 把一个向量当作常路径。 -/
def constL : E →L[ℝ] C(I,E) where
  toFun := ContinuousMap.const I
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := by fun_prop

@[simp] lemma constL_apply (v : E) (t : I) : constL v t = v := rfl

/-- 随时间变化的线性算子逐点作用在速度上，得到有界双线性映射。 -/
def appL : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let B : C(I,E →L[ℝ] F) →ₗ[ℝ] C(I,E) →ₗ[ℝ] C(I,F) :=
    { toFun := fun G =>
        { toFun := fun v => ⟨fun t => (G t) (v t),by fun_prop⟩
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(I,E →L[ℝ] F)) (F := C(I,E)) (G := C(I,F)) B 1 ?_
  intro G v
  rw [one_mul,ContinuousMap.norm_le_of_nonempty]
  intro t
  exact ((G t).le_opNorm (v t)).trans (mul_le_mul (G.norm_coe_le_norm t)
    (v.norm_coe_le_norm t) (norm_nonneg (v t)) (norm_nonneg G))

@[simp] lemma appL_apply (G : C(I,E →L[ℝ] F)) (v : C(I,E)) (t : I) :
    appL G v t = G t (v t) := rfl

/-- 先用导数映射在一致范数下的连续性获得与时间无关的半径，
    再逐点使用中值不等式。 -/
theorem super_deriv (f : C(E,F)) (hf : ContDiff ℝ ∞ f) (v : C(I,E)) :
    HasFDerivAt (fun w : C(I,E) => f.comp w)
      (appL ((⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩ : C(E,E →L[ℝ] F)).comp v)) v := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩
  let A (x : E) := D.comp (v + constL x)
  have hA : Continuous A := D.continuous_postcomp.comp (continuous_const.add constL.continuous)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hout⟩ := (Metric.continuousAt_iff (f := A) (a := 0)).mp (hA.continuousAt (x := 0)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0:C(I,E)) hδ] with w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  rw [ContinuousMap.norm_le_of_nonempty]
  intro t
  have hb (y : E) (hy : y ∈ Metric.ball (v t) δ) : ‖fderiv ℝ f y - D (v t)‖ ≤ ε := by
    rw [Metric.mem_ball,dist_eq_norm] at hy
    have h := hout (show dist (y-v t) 0 < δ from by rwa [dist_zero_right])
    erw [dist_eq_norm (A (y-v t)) (A 0)] at h
    have ht := ((A (y-v t) - A 0).norm_coe_le_norm t).trans h.le
    simp only [A,sub_apply,ContinuousMap.comp_apply,add_apply,
      constL_apply,add_sub_cancel,add_zero] at ht
    exact ht
  have h := (convex_ball (v t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => ((hf.differentiable (by simp) z).hasFDerivAt).hasFDerivWithinAt) hb
    (Metric.mem_ball_self hδ)
    (show v t + w t ∈ Metric.ball (v t) δ by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact (w.norm_coe_le_norm t).trans_lt hw)
  rw [add_sub_cancel_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) hε.le)

/-- 逐点作用的光滑性。只要求有限次微分时分别对阶数归纳。 -/
theorem super_smooth (f : C(E,F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : C(I,E) => f.comp w) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact f.continuous_postcomp
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun v => (super_deriv f hf v).differentiableAt,by simp,?_⟩
    have hd := (contDiff_infty_iff_fderiv.mp hf).2
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hd.continuous⟩
    have eq : fderiv ℝ (fun w : C(I,E) => f.comp w) =
        (fun w : C(I,E) => appL (D.comp w)) :=
      funext fun w => (super_deriv f hf w).fderiv
    rw [eq]
    have hb : ContDiff ℝ (n:ℕ∞ω) (appL (E := E) (F := F)) := by fun_prop
    exact hb.comp (ih D hd)

/-! ## 对连续速度积分 -/

section Extend
omit [NormedSpace ℝ E]

/-- 在区间外用两端的值延拓，便于同时检查端点处的单侧导数。 -/
def extend (v : C(I,E)) : ℝ → E := IccExtend zero_le_one v

lemma extend_continuous (v : C(I,E)) : Continuous (extend v) :=
  continuous_IccExtend_iff.mpr v.continuous

@[simp] lemma extend_coe (v : C(I,E)) (t : I) : extend v t = v t :=
  IccExtend_of_mem zero_le_one v t.property

lemma extend_mem (v : C(I,E)) {t : ℝ} (ht : t ∈ I) : extend v t = v ⟨t,ht⟩ :=
  IccExtend_of_mem zero_le_one v ht

@[simp] lemma extend_zero (v : C(I,E)) : extend v 0 = v 0 := extend_coe v 0
@[simp] lemma extend_one (v : C(I,E)) : extend v 1 = v 1 := extend_coe v 1

end Extend

def integral (v : C(I,E)) (t : ℝ) := ∫ s in (0:ℝ)..t, extend v s

lemma integral_continuous (v : C(I,E)) : Continuous (integral v) :=
  intervalIntegral.continuous_primitive (extend_continuous v).intervalIntegrable 0

lemma integral_bound (v : C(I,E)) (t : I) : ‖integral v t‖ ≤ ‖v‖ := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖v‖)
    (fun s _ => v.norm_coe_le_norm (projIcc 0 1 zero_le_one s))).trans
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg v) t.property.2

/-- Volterra 算子 v ↦ ∫₀ᵗ v。 -/
def vol : C(I,E) →L[ℝ] C(I,E) := by
  let L : C(I,E) →ₗ[ℝ] C(I,E) :=
    { toFun := fun v => ⟨fun t => integral v t,
        (integral_continuous v).comp continuous_subtypeVal⟩
      map_add' := by
        intro v w
        apply ContinuousMap.ext
        intro t
        exact intervalIntegral.integral_add ((extend_continuous v).intervalIntegrable _ _)
          ((extend_continuous w).intervalIntegrable _ _)
      map_smul' := by
        intro c v
        apply ContinuousMap.ext
        intro t
        exact intervalIntegral.integral_smul c (extend v) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(I,E)) (F := C(I,E)) L 1 ?_
  intro v
  rw [one_mul,ContinuousMap.norm_le_of_nonempty]
  exact integral_bound v

lemma vol_apply (v : C(I,E)) (t : I) : vol v t = integral v t := rfl

@[simp] lemma vol_zero (v : C(I,E)) : vol v 0 = 0 := by
  simp [vol_apply,integral]

/-- 时间平均。 -/
def avg : C(I,E) →L[ℝ] E := (ContinuousMap.evalCLM ℝ 1).comp vol

lemma avg_eq (v : C(I,E)) : avg v = integral v 1 := rfl

variable [CompleteSpace E]

@[simp] lemma avg_const (x : E) : avg (constL x) = x := by
  change (∫ _ in (0:ℝ)..1, x) = x
  simp

lemma integral_deriv (v : C(I,E)) (t : ℝ) : HasDerivAt (integral v) (extend v t) t :=
  intervalIntegral.integral_hasDerivAt_right ((extend_continuous v).intervalIntegrable _ _)
    ((extend_continuous v).stronglyMeasurableAtFilter _ _) (extend_continuous v).continuousAt

lemma vol_deriv (v : C(I,E)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (extend (vol v)) (extend v t) I t := by
  apply (integral_deriv v t).hasDerivWithinAt.congr
  · exact fun s hs => extend_mem _ hs
  exact extend_mem _ ht

section Application
omit [CompleteSpace E]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Z → C(I,E →L[ℝ] F)} {v : Z → C(I,E)} {z : Z}

theorem smooth_app (hg : ContDiff ℝ ∞ G) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z => appL (G z) (v z)) := by
  have hb : ContDiff ℝ ∞ (appL (E := E) (F := F)) := by fun_prop
  exact (hb.comp hg).clm_apply hv

/-- 两因子在一点同时为零，则乘积的一阶导数为零。 -/
theorem app_zero_deriv (hg : ContDiff ℝ ∞ G) (hv : ContDiff ℝ ∞ v)
    (hG : G z = 0) (hV : v z = 0) :
    HasFDerivAt (fun z => appL (G z) (v z)) (0 : Z →L[ℝ] C(I,F)) z := by
  have hb : ContDiff ℝ ∞ (appL (E := E) (F := F)) := by fun_prop
  have dh := (((hb.comp hg).differentiable (by simp) z).hasFDerivAt).clm_apply
    ((hv.differentiable (by simp) z).hasFDerivAt)
  simpa only [Function.comp_apply,hG,hV,map_zero,ContinuousLinearMap.zero_comp,add_zero] using dh

end Application

end BKP.Velocity
