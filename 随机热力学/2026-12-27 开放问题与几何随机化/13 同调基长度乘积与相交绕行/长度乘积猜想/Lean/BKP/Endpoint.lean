module
public import BKP.Velocity

/-!
# 端点固定的局部测地线

以连续速度为未知量，在 Banach 空间中求解 Euler–Lagrange 方程的积分形式。
残差减去自身的时间平均后，不影响终点。线性化中固定度量的项恰好抵消，
所得映射的微分为恒等。用逆函数定理得到一条随两个端点光滑变化的路径。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff
open Set Filter unitInterval BKP.Velocity
namespace BKP.Endpoint
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Dual E

/-- 只需在给定中心附近是正定对称度量。光滑延拓在远处可以退化。 -/
structure Tensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E → Form E
  smooth : ContDiff ℝ ∞ g

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 给出初始位置和连续速度即确定整条曲线。 -/
def pos (z : E × C(I,E)) : C(I,E) := constL z.1 + vol z.2

lemma smooth_pos : ContDiff ℝ ∞ (pos (E := E)) := by
  unfold pos
  fun_prop

@[simp] lemma pos_zero (z : E × C(I,E)) : pos z 0 = z.1 := by
  simp [pos]

@[simp] lemma pos_end (z : E × C(I,E)) : pos z 1 = z.1 + avg z.2 := rfl

@[simp] lemma pos_rest (a : E) : pos (a,(0:C(I,E))) = constL a := by
  simp [pos]

namespace Tensor
variable (m : Tensor E)

local instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (Form E) := inferInstance
local instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (Form E) := inferInstance

/-- 交换两个自变量使 (z,u,v) ↦ Dg(z)(·)(u,v) 成为取值于余切空间的双线性算子。
    将因子 1/2 放在这里，即取拉格朗日量为速度平方的一半。 -/
def turn : (E →L[ℝ] Form E) →L[ℝ] E →L[ℝ] E →L[ℝ] Dual E :=
  let A := (ContinuousLinearMap.flipₗᵢ ℝ E E (Dual E)).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (1/2 : ℝ) • ((ContinuousLinearMap.compL ℝ E (Form E) (Form E) B).comp A)

lemma turn_apply (L : E →L[ℝ] Form E) (u v w : E) :
    turn L u v w = (1/2:ℝ) * L w u v := rfl

def field : C(E,Form E) := ⟨m.g,m.smooth.continuous⟩

lemma smooth_field : ContDiff ℝ ∞ (fun w : C(I,E) => m.field.comp w) :=
  super_smooth m.field m.smooth

def variation : C(E,E →L[ℝ] E →L[ℝ] Dual E) :=
  ⟨fun x => turn (fderiv ℝ m.g x),turn.continuous.comp (m.smooth.continuous_fderiv (by simp))⟩

lemma smooth_variation : ContDiff ℝ ∞ m.variation := by
  have h : ContDiff ℝ ∞ (turn (E := E)) := by fun_prop
  exact h.comp (contDiff_infty_iff_fderiv.mp m.smooth).2

lemma smooth_var : ContDiff ℝ ∞ (fun w : C(I,E) => m.variation.comp w) :=
  super_smooth m.variation m.smooth_variation

/-- 曲线上的动量和力。 -/
def momentum (z : E × C(I,E)) : C(I,Dual E) := appL (m.field.comp (pos z)) z.2

def force (z : E × C(I,E)) : C(I,Dual E) :=
  appL (appL (m.variation.comp (pos z)) z.2) z.2

lemma momentum_apply (z : E × C(I,E)) (t : I) :
    m.momentum z t = m.g (pos z t) (z.2 t) := rfl

lemma force_apply (z : E × C(I,E)) (t : I) (w : E) :
    m.force z t w = (1/2:ℝ) * fderiv ℝ m.g (pos z t) w (z.2 t) (z.2 t) := rfl

lemma smooth_momentum : ContDiff ℝ ∞ m.momentum :=
  smooth_app (m.smooth_field.comp smooth_pos) contDiff_snd

lemma smooth_force : ContDiff ℝ ∞ m.force :=
  smooth_app (smooth_app (m.smooth_var.comp smooth_pos)
    contDiff_snd) contDiff_snd

lemma force_deriv_rest (a : E) :
    HasFDerivAt m.force (0 : (E × C(I,E)) →L[ℝ] C(I,Dual E)) (a,0) := by
  apply app_zero_deriv
    (smooth_app (m.smooth_var.comp smooth_pos)
      contDiff_snd) contDiff_snd _ rfl
  exact map_zero _

/-- 将中心处恒定系数的主部单独提取。 -/
def defect (a : E) (z : E × C(I,E)) : C(I,Dual E) :=
  appL (m.field.comp (pos z) - constL (m.g a)) z.2 - vol (m.force z)

lemma defect_apply (a : E) (z : E × C(I,E)) (t : I) :
    m.defect a z t = m.momentum z t - m.g a (z.2 t) - vol (m.force z) t := rfl

lemma smooth_defect (a : E) : ContDiff ℝ ∞ (m.defect a) := by
  apply ContDiff.sub
  · exact smooth_app ((m.smooth_field.comp smooth_pos).sub
      contDiff_const) contDiff_snd
  have h : ContDiff ℝ ∞ (vol (E := Dual E)) := by fun_prop
  exact h.comp m.smooth_force

lemma defect_deriv_rest (a : E) :
    HasFDerivAt (m.defect a) (0 : (E × C(I,E)) →L[ℝ] C(I,Dual E)) (a,0) := by
  have h₁ := app_zero_deriv (z := (a,(0:C(I,E))))
    ((m.smooth_field.comp smooth_pos).sub
      (contDiff_const (c := constL (m.g a)))) contDiff_snd
    (by simp only [Function.comp_apply,pos_rest]; exact sub_self _) rfl
  have hv : HasFDerivAt (vol (E := Dual E)) vol (m.force (a,0)) :=
    ContinuousLinearMap.hasFDerivAt _
  have h₂ := hv.comp (a,(0:C(I,E))) (m.force_deriv_rest a)
  have h := h₁.sub h₂
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  ext t w
  change (0:ℝ) = 0 - vol (0 : C(I,Dual E)) t w
  simp

/-- 通过中心度量的逆把余切变量换成速度，对速度改变量减去时间平均。
    这一操作恰好保持平均速度。 -/
def adjust (A : E ≃L[ℝ] Dual E) : C(I,Dual E) →L[ℝ] E × C(I,E) :=
  let B := A.symm.toContinuousLinearMap.compLeftContinuous ℝ I
  (0 : C(I,Dual E) →L[ℝ] E).prod (B - constL.comp (avg.comp B))

def equation (a : E) (A : E ≃L[ℝ] Dual E) (z : E × C(I,E)) :=
  z + adjust A (m.defect a z)

lemma smooth_equation (a : E) (A : E ≃L[ℝ] Dual E) :
    ContDiff ℝ ∞ (m.equation a A) := by
  have h : ContDiff ℝ ∞ (adjust A) := by fun_prop
  exact contDiff_id.add (h.comp (m.smooth_defect a))

lemma equation_rest (a : E) (A : E ≃L[ℝ] Dual E) :
    m.equation a A (a,0) = (a,0) := by
  simp [equation,defect,force]

lemma equation_deriv (a : E) (A : E ≃L[ℝ] Dual E) :
    HasStrictFDerivAt (m.equation a A)
      ((ContinuousLinearEquiv.refl ℝ (E × C(I,E))) : _ →L[ℝ] _) (a,0) := by
  apply (m.smooth_equation a A).contDiffAt.hasStrictFDerivAt _ (by simp)
  have hL : HasFDerivAt (adjust A) (adjust A) (m.defect a (a,0)) :=
    ContinuousLinearMap.hasFDerivAt _
  have h := (hasFDerivAt_id (𝕜 := ℝ) (a,(0:C(I,E)))).add
    (hL.comp _ (m.defect_deriv_rest a))
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · change z.1 = z.1 + (adjust A 0).1
    simp
  apply ContinuousMap.ext
  intro t
  change z.2 t = z.2 t + ((adjust A 0).2 t)
  simp

/-- 端点约束与积分形式的 Euler–Lagrange 方程。 -/
structure Solves (p : E × E) (z : E × C(I,E)) : Prop where
  left : z.1 = p.1
  right : pos z 1 = p.2
  action : ∀ t : I, m.momentum z t = m.momentum z 0 + vol (m.force z) t

variable [CompleteSpace E]

lemma equation_solves {a : E} {A : E ≃L[ℝ] Dual E}
    (hA : (A : E →L[ℝ] Dual E) = m.g a) (p : E × E) (z : E × C(I,E))
    (he : m.equation a A z = (p.1, constL (p.2-p.1))) : m.Solves p z := by
  let D := A.symm.toContinuousLinearMap.compLeftContinuous ℝ I (m.defect a z)
  have hx : z.1 + 0 = p.1 := congrArg Prod.fst he
  rw [add_zero] at hx
  have hv : z.2 + (D - constL (avg D)) = constL (p.2-p.1) := congrArg Prod.snd he
  have hmean := congrArg (fun v : C(I,E) => avg v) hv
  simp only [map_add,map_sub,avg_const,sub_self,add_zero] at hmean
  have hm (t : I) : m.momentum z t - vol (m.force z) t = A ((p.2-p.1)+avg D) := by
    have ht : z.2 t + (D t - avg D) = p.2-p.1 := congrArg (fun v : C(I,E) => v t) hv
    have hD : A (D t) = m.defect a z t := A.apply_symm_apply _
    rw [← ht,add_assoc,sub_add_cancel,map_add,hD,m.defect_apply]
    have hA' : A (z.2 t) = m.g a (z.2 t) := congrArg (fun L : Form E => L (z.2 t)) hA
    rw [hA']
    abel
  refine ⟨hx,by rw [pos_end,hx,hmean,add_sub_cancel],?_⟩
  intro t
  have hh := (hm t).trans (hm 0).symm
  rw [vol_zero,sub_zero] at hh
  exact sub_eq_iff_eq_add.mp hh

def target (p : E × E) : E × C(I,E) := (p.1,constL (p.2 - p.1))

omit [CompleteSpace E] in
lemma smooth_target : ContDiff ℝ ∞ (target (E := E)) := by
  unfold target
  fun_prop

/-- 局部端点问题的光滑解。除了中心处度量非退化，完全不需要预设测地线或指数映射。 -/
theorem solve {a : E} {A : E ≃L[ℝ] Dual E} (hA : (A : E →L[ℝ] Dual E) = m.g a) :
    ∃ f : E × E → E × C(I,E), f (a,a) = (a,0) ∧
      ∀ᶠ p in 𝓝 (a,a), ContDiffAt ℝ ∞ f p ∧ m.Solves p (f p) := by
  let F := m.equation a A
  have hF := m.equation_deriv a A
  let G := hF.localInverse F (ContinuousLinearEquiv.refl ℝ _) (a,0)
  have hi := Rounding.inverse_regular hF
    (Eventually.of_forall fun z => (m.smooth_equation a A).contDiffAt)
  have he : target (a,a) = F (a,0) := by simp [target,F,equation_rest]
  have ht : Tendsto target (𝓝 (a,a)) (𝓝 (F (a,0))) := by
    rw [← he]
    exact smooth_target.continuous.continuousAt
  refine ⟨G ∘ target,by rw [Function.comp_apply,he]; exact hF.localInverse_apply_image,?_⟩
  filter_upwards [ht.eventually hi,ht.eventually hF.eventually_right_inverse] with p hp hq
  exact ⟨hp.1.comp p smooth_target.contDiffAt,m.equation_solves hA p _ hq⟩

end Tensor
end BKP.Endpoint
