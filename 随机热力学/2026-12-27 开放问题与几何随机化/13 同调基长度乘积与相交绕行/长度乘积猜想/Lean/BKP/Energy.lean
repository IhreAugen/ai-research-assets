module
public import BKP.Endpoint

/-!
# 积分测地线的能量和第一变分

由积分形式的欧拉方程恢复动量导数，从而得到等速性。端点的扰动通过
速度空间的微分转化为整条曲线的变分，体积分再由一维微积分基本定理化为边界项。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff
open Set Filter unitInterval BKP.Velocity
namespace BKP.Endpoint
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E × E} {z : E × C(I,E)} {t : ℝ}

lemma pos_time [CompleteSpace E] (z : E × C(I,E)) (ht : t ∈ I) :
    HasDerivWithinAt (extend (pos z)) (extend z.2 t) I t :=
  (vol_deriv z.2 ht).const_add z.1

lemma pos_contDiffOn [CompleteSpace E] (z : E × C(I,E)) :
    ContDiffOn ℝ 1 (extend (pos z)) I := by
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one)
  rw [contDiffOn_one_iff_derivWithin hu]
  exact ⟨fun t ht => (pos_time z ht).differentiableWithinAt,
    (extend_continuous z.2).continuousOn.congr
      (fun t ht => (pos_time z ht).derivWithin (hu t ht))⟩

namespace Tensor
variable (m : Tensor E)

def kinetic (z : E × C(I,E)) : C(I,ℝ) := appL (m.momentum z) z.2

def energy (z : E × C(I,E)) : ℝ := avg (m.kinetic z)

lemma smooth_kinetic : ContDiff ℝ ∞ m.kinetic := smooth_app m.smooth_momentum contDiff_snd

lemma smooth_energy : ContDiff ℝ ∞ m.energy := by
  have h : ContDiff ℝ ∞ (avg (E := ℝ)) := by fun_prop
  exact h.comp m.smooth_kinetic

lemma kinetic_apply (z : E × C(I,E)) (t : I) :
    m.kinetic z t = m.g (pos z t) (z.2 t) (z.2 t) := rfl

local instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (Form E) := inferInstance
local instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (Form E) := inferInstance

/-- 沿路径的局部非退化和对称性。 -/
structure Regular (z : E × C(I,E)) : Prop where
  inv : ∀ t : I, (m.g (pos z t)).IsInvertible
  symm : ∀ t : I, ∀ u v : E, m.g (pos z t) u v = m.g (pos z t) v u

variable {m : Tensor E} [CompleteSpace E]

omit [CompleteSpace E] in
lemma Solves.momentum_time (h : m.Solves p z) (ht : t ∈ I) :
    HasDerivWithinAt (extend (m.momentum z)) (extend (m.force z) t) I t := by
  have eq : extend (m.momentum z) = (fun s => m.momentum z 0 + extend (vol (m.force z)) s) :=
    funext fun s => h.action (projIcc 0 1 zero_le_one s)
  rw [eq]
  exact (vol_deriv (m.force z) ht).const_add _

lemma Solves.velocity_time (h : m.Solves p z) (hr : m.Regular z) (ht : t ∈ I) :
    ∃ w : E, HasDerivWithinAt (extend z.2) w I t := by
  let q := extend (pos z)
  let A := m.g ∘ q
  have hq := pos_time z ht
  have hi (u : ℝ) : (A u).IsInvertible := hr.inv (projIcc 0 1 zero_le_one u)
  have hA : DifferentiableWithinAt ℝ A I t :=
    (m.smooth.differentiable (by simp) _).comp_differentiableWithinAt t hq.differentiableWithinAt
  have hB : DifferentiableWithinAt ℝ (ContinuousLinearMap.inverse ∘ A) I t :=
    ((hi t).contDiffAt_map_inverse (n := 1) |>.differentiableAt one_ne_zero).comp_differentiableWithinAt t hA
  have he : extend z.2 = fun u => (A u).inverse (extend (m.momentum z) u) :=
    funext fun u => ((hi u).inverse_apply_eq.mpr rfl).symm
  rw [he]
  exact ⟨_,hB.hasDerivWithinAt.clm_apply (h.momentum_time ht)⟩

/-- 时间平移对称性的直接计算。力等于度量变分的一半，
    所以用动量的导数展开速度平方时恰好抵消。 -/
lemma Solves.kinetic_time (h : m.Solves p z) (hr : m.Regular z) (ht : t ∈ I) :
    HasDerivWithinAt (extend (m.kinetic z)) 0 I t := by
  let s : I := ⟨t,ht⟩
  let x := pos z s
  let v := z.2 s
  let b := m.force z s
  obtain ⟨w,hw⟩ := h.velocity_time hr ht
  have hq := pos_time z ht
  have hp := h.momentum_time ht
  have hd := ((m.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t hq).clm_apply hw
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) _ ht
  have hh := (hp.derivWithin hu).symm.trans (hd.derivWithin hu)
  simp only [Function.comp_apply,extend_mem _ ht] at hh
  have he : b v = fderiv ℝ m.g x v v v + m.g x w v := congrArg (fun L : Dual E => L v) hh
  have hb : b v = (1/2:ℝ) * fderiv ℝ m.g x v v v := m.force_apply z s v
  have hn : extend (m.force z) t (extend z.2 t) + extend (m.momentum z) t w = 0 := by
    rw [extend_mem _ ht,extend_mem _ ht,extend_mem _ ht]
    change b v + m.g x v w = 0
    rw [show m.g x v w = m.g x w v from hr.symm s v w]
    linarith
  have hk := hp.clm_apply hw
  rw [hn] at hk
  exact hk

theorem Solves.energy_eq (h : m.Solves p z) (hr : m.Regular z) (s : I) :
    m.energy z = m.g (pos z s) (z.2 s) (z.2 s) := by
  have he : m.kinetic z = constL (m.kinetic z s) := by
    apply ContinuousMap.ext
    intro u
    have hconst (t : ℝ) (ht : t ∈ I) := h.kinetic_time hr ht
    have hd : DifferentiableOn ℝ (extend (m.kinetic z)) I :=
      fun t ht => (hconst t ht).differentiableWithinAt
    have hz (t : ℝ) (ht : t ∈ I) : fderivWithin ℝ (extend (m.kinetic z)) I t = 0 := by
      rw [← toSpanSingleton_derivWithin, (hconst t ht).derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ ht)]
      simp
    have h' := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero hd hz
      u.property s.property
    simpa only [extend_coe,constL_apply] using h'
  unfold energy
  rw [he,avg_const]
  rfl

section Variation
omit [CompleteSpace E]

/-- 位置和速度在固定时刻的取值都是初始位置与速度函数的连续线性函数。 -/
def posAt (s : I) : E × C(I,E) →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ s).comp ((constL.comp (ContinuousLinearMap.fst ℝ E C(I,E))) +
    vol.comp (ContinuousLinearMap.snd ℝ E C(I,E)))

def velAt (s : I) : E × C(I,E) →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ s).comp (ContinuousLinearMap.snd ℝ E C(I,E))

lemma posAt_apply (s : I) (z : E × C(I,E)) : posAt s z = pos z s := rfl

lemma velAt_apply (s : I) (z : E × C(I,E)) : velAt s z = z.2 s := rfl

lemma kinetic_variation (hr : m.Regular z) (w : E × C(I,E)) (s : I) :
    fderiv ℝ m.kinetic z w s =
      2 * (m.force z s (pos w s) + m.momentum z s (w.2 s)) := by
  let L := posAt (E := E) s
  let P := velAt (E := E) s
  have hl : HasFDerivAt L L z := ContinuousLinearMap.hasFDerivAt _
  have hv : HasFDerivAt P P z := ContinuousLinearMap.hasFDerivAt _
  have hq := (m.smooth.differentiable (by simp) _).hasFDerivAt.comp z hl
  have h₁ := (hq.clm_apply hv).clm_apply hv
  let ev : C(I,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s
  have hev : HasFDerivAt ev ev (m.kinetic z) := ContinuousLinearMap.hasFDerivAt _
  have h₂ := hev.comp z ((m.smooth_kinetic.differentiable (by simp) z).hasFDerivAt)
  have hh := congrArg (fun f : E × C(I,E) →L[ℝ] ℝ => f w) (h₂.unique h₁)
  change fderiv ℝ m.kinetic z w s = m.g (pos z s) (z.2 s) (w.2 s) +
    (m.g (pos z s) (w.2 s) (z.2 s) + fderiv ℝ m.g (pos z s) (pos w s) (z.2 s) (z.2 s)) at hh
  rw [hh,m.force_apply,m.momentum_apply,hr.symm s (w.2 s) (z.2 s)]
  ring

lemma energy_variation (m : Tensor E) (z w : E × C(I,E)) :
    fderiv ℝ m.energy z w = avg (fderiv ℝ m.kinetic z w) := by
  have h : HasFDerivAt (avg (E := ℝ)) avg (m.kinetic z) := ContinuousLinearMap.hasFDerivAt _
  have he := (h.comp z ((m.smooth_kinetic.differentiable (by simp) z).hasFDerivAt)).fderiv
  exact congrArg (fun L : E × C(I,E) →L[ℝ] ℝ => L w) he

end Variation

/-- 第一变分。欧拉方程使积分项恰为时间全导数，故端点项是唯一贡献。 -/
theorem Solves.first_variation (h : m.Solves p z) (hr : m.Regular z) (w : E × C(I,E)) :
    fderiv ℝ m.energy z w =
      2 * (m.momentum z 1 (pos w 1) - m.momentum z 0 (pos w 0)) := by
  let f (u : ℝ) := (2:ℝ) * extend (m.momentum z) u (extend (pos w) u)
  let d := fderiv ℝ m.kinetic z w
  have hf : Continuous f :=
    continuous_const.mul ((extend_continuous _).clm_apply (extend_continuous _))
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt f (extend d u) u := by
    have hi : u ∈ I := Ioo_subset_Icc_self hu
    have h' := ((h.momentum_time hi).clm_apply (pos_time w hi)).const_mul (2:ℝ)
    have hs : I ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have hk : extend d u = 2 * (extend (m.force z) u (extend (pos w) u) +
        extend (m.momentum z) u (extend w.2 u)) := by
      simp only [extend_mem _ hi]
      exact kinetic_variation hr w ⟨u,hi⟩
    rw [hk]
    exact h'.hasDerivAt hs
  rw [energy_variation,avg_eq]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hf.continuousOn hd ((extend_continuous d).intervalIntegrable _ _)
  change Velocity.integral d 1 = f 1 - f 0 at he
  rw [he]
  simp only [f,extend_one,extend_zero,mul_sub]

/-- 扰动终点时，速度路径的全部变化只通过两端的动量进入能量微分。 -/
theorem endpoint_derivative {f : E × E → E × C(I,E)} (hs : ∀ᶠ u in 𝓝 p, m.Solves u (f u))
    (hr : m.Regular (f p)) (hd : DifferentiableAt ℝ f p) (w : E × E) :
    fderiv ℝ (m.energy ∘ f) p w =
      2 * (m.momentum (f p) 1 w.2 - m.momentum (f p) 0 w.1) := by
  have hleft : posAt 0 ∘ f =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [hs] with u hu
    rw [Function.comp_apply,posAt_apply,pos_zero,hu.left]
  have hright : posAt 1 ∘ f =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [hs] with u hu
    rw [Function.comp_apply,posAt_apply,hu.right]
  have hl (s : I) : HasFDerivAt (posAt s ∘ f) ((posAt s).comp (fderiv ℝ f p)) p :=
    (ContinuousLinearMap.hasFDerivAt _).comp p hd.hasFDerivAt
  have h₀ := ((hl 0).congr_of_eventuallyEq hleft.symm).fderiv
  have h₁ := ((hl 1).congr_of_eventuallyEq hright.symm).fderiv
  rw [fderiv_fst] at h₀
  rw [fderiv_snd] at h₁
  have he₀ : pos (fderiv ℝ f p w) 0 = w.1 :=
    congrArg (fun L : E × E →L[ℝ] E => L w) h₀.symm
  have he₁ : pos (fderiv ℝ f p w) 1 = w.2 :=
    congrArg (fun L : E × E →L[ℝ] E => L w) h₁.symm
  rw [fderiv_comp p (m.smooth_energy.differentiable (by simp) _) hd,
    ContinuousLinearMap.comp_apply,hs.self_of_nhds.first_variation hr,he₀,he₁]

/-- 增强端点解。对角线上所有充分靠近中心的点取恒值路径。
    这需要逆函数定理给出的局部左逆。 -/
theorem solve_diagonal (m : Tensor E) {a : E} {A : E ≃L[ℝ] Dual E}
    (hA : (A : E →L[ℝ] Dual E) = m.g a) :
    ∃ f : E × E → E × C(I,E), (∀ᶠ x in 𝓝 a, f (x,x) = (x,0)) ∧
      ∀ᶠ p in 𝓝 (a,a), ContDiffAt ℝ ∞ f p ∧ m.Solves p (f p) := by
  let F := m.equation a A
  have hF := m.equation_deriv a A
  let G := hF.localInverse F (ContinuousLinearEquiv.refl ℝ _) (a,0)
  have hi := Rounding.inverse_regular hF
    (Eventually.of_forall fun z => (m.smooth_equation a A).contDiffAt)
  have he (x : E) : target (x,x) = F (x,0) := by simp [target,F,equation,defect,force]
  have ht : Tendsto target (𝓝 (a,a)) (𝓝 (F (a,0))) := by
    rw [← he]
    exact smooth_target.continuous.continuousAt
  refine ⟨G ∘ target,?_,?_⟩
  · have hc : Tendsto (fun x : E => (x,(0:C(I,E)))) (𝓝 a) (𝓝 (a,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hc.eventually hF.eventually_left_inverse] with x hx
    rw [Function.comp_apply,he]
    exact hx
  filter_upwards [ht.eventually hi,ht.eventually hF.eventually_right_inverse] with u hu hq
  exact ⟨hu.1.comp u smooth_target.contDiffAt,m.equation_solves hA u _ hq⟩

/-- 两点充分接近中心时，整条短弧都留在指定的坐标邻域。
    W 是该弧的能量，在每个时刻都等于速度平方。
    它对第二个端点的微分等于两倍终点动量。 -/
theorem local_energy (m : Tensor E) {a : E} {U : Set E}
    (hu : U ∈ 𝓝 a)
    (hr : ∀ᶠ x in 𝓝 a, (m.g x).IsInvertible ∧ ∀ u v, m.g x u v = m.g x v u) :
    ∃ W : E × E → ℝ, (∀ᶠ x in 𝓝 a, W (x,x) = 0) ∧
      ∀ᶠ p in 𝓝 (a,a), ContDiffAt ℝ ∞ W p ∧
        ∃ z : E × C(I,E), z.1 = p.1 ∧ pos z 1 = p.2 ∧
          (∀ t : I, pos z t ∈ U ∧ W p = m.g (pos z t) (z.2 t) (z.2 t)) ∧
          ∀ w : E, fderiv ℝ W p (0,w) = 2 * m.g p.2 (z.2 1) w := by
  obtain ⟨A,hA⟩ := hr.self_of_nhds.1
  obtain ⟨f,hdiag,hsol⟩ := m.solve_diagonal hA
  obtain ⟨r,hr',hb⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 a, x ∈ U from hu).and hr)
  have hpos : Tendsto (pos ∘ f) (𝓝 (a,a)) (𝓝 (constL a)) := by
    have hc := (smooth_pos.continuous.continuousAt.comp hsol.self_of_nhds.1.continuousAt).tendsto
    rw [Function.comp_apply,hdiag.self_of_nhds,pos_rest] at hc
    exact hc
  refine ⟨m.energy ∘ f,?_,?_⟩
  · filter_upwards [hdiag] with x hx
    simp [hx,energy,kinetic]
  filter_upwards [eventually_eventually_nhds.mpr hsol,
    hpos.eventually (Metric.ball_mem_nhds _ hr')] with p hs hdist
  have hm (t : I) : dist (pos (f p) t) a < r :=
    (ContinuousMap.dist_apply_le_dist (f := pos (f p)) (g := constL a) t).trans_lt hdist
  have hreg : m.Regular (f p) :=
    ⟨fun t => (hb (hm t)).2.1,fun t => (hb (hm t)).2.2⟩
  obtain ⟨hsm,h⟩ := hs.self_of_nhds
  refine ⟨m.smooth_energy.contDiffAt.comp p hsm,f p,h.left,h.right,
    fun t => ⟨(hb (hm t)).1,h.energy_eq hreg t⟩,?_⟩
  intro w
  have hnear := hs.mono (fun _ hx => hx.2)
  rw [endpoint_derivative hnear hreg (hsm.differentiableAt (by simp)),m.momentum_apply,h.right]
  simp

end Tensor
end BKP.Endpoint
