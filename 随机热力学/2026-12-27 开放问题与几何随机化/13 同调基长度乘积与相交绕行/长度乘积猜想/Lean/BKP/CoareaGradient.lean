module

public import BKP.CoareaPullback

/-!
# 第一坐标微分的范数

第一坐标在切向量上的作用为投影到第一分量。
从算子范数的上界和最小性导出梯度的坐标方程及其长度。
对给定正则坐标，不用另设梯度方程、拉回矩阵或测度变换公式。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal Classical
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea

/-- g 是协向量 (1,0) 的对偶范数，利用正定矩阵直接求其对偶向量。 -/
theorem Form.grad_of_dual {G : Form} (hG : G.positive) {g : ℝ} (hg : 0 ≤ g)
    (hu : ∀ K : ℝ, 0 ≤ K → (∀ a b : ℝ, a ^ 2 ≤ K ^ 2 * G.square a b) → g ≤ K)
    (hl : ∀ a b : ℝ, a ^ 2 ≤ g ^ 2 * G.square a b) : G.grad g := by
  have hd := Form.det_pos hG
  have hz := Form.zz_pos hG
  let u := G.zz / G.det
  let v := -G.az / G.det
  have hp : 0 < u := div_pos hz hd
  have h₁ : G.aa * u + G.az * v = 1 := by
    unfold u v
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd.ne']
    unfold Form.det
    ring
  have h₂ : G.az * u + G.zz * v = 0 := by
    unfold u v
    ring
  have hs : G.square u v = u := by
    rw [show G.square u v =
        u * (G.aa * u + G.az * v) + v * (G.az * u + G.zz * v) by unfold Form.square; ring,
      h₁, h₂, mul_one, mul_zero, add_zero]
  refine ⟨hg, u, v, h₁, h₂, ?_⟩
  rw [hs]
  apply le_antisymm
  · apply (Real.le_sqrt hg hp.le).mp
    refine hu _ (Real.sqrt_nonneg _) ?_
    intro a b
    rw [Real.sq_sqrt hp.le, show u = G.zz / G.det from rfl, div_mul_eq_mul_div,
      le_div_iff₀ hd]
    unfold Form.det Form.square
    nlinarith [sq_nonneg (G.az * a + G.zz * b)]
  · have hc := hl u v
    rw [hs, pow_two] at hc
    exact (mul_le_mul_iff_left₀ hp).mp hc

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {f : M → ℝ}

namespace Patch

variable (C : Patch M)

/-- 子浸没坐标中的第一坐标是原函数本身，不需在值域另外作变换。 -/
def Adapted (f : M → ℝ) : Prop := ∀ p ∈ C.e.source, f (C.e p) = p.1

set_option backward.isDefEq.respectTransparency false in
theorem scalar_deriv (ha : C.Adapted f) {x : M} (hx : x ∈ C.e.target)
    (w : TangentSpace J x) :
    mfderiv J L₁ f x w = (mfderiv J P C.e.symm x w : Point).1 := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  have he : f =ᶠ[𝓝 x] (A ∘ C.e.symm) := by
    filter_upwards [C.e.open_target.mem_nhds hx] with y hy
    have hi := ha _ (C.e.map_target hy)
    rw [C.e.right_inv hy] at hi
    exact hi
  have hd : MDifferentiableAt P L₁ A (C.e.symm x) :=
    (A.contMDiff (n := 1) _).mdifferentiableAt one_ne_zero
  have hm := he.mfderiv_eq (I := J) (I' := L₁)
  rw [mfderiv_comp x hd (C.diff_inv hx), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hm
  exact congr($hm w)

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
/-- 微分的算子范数与黎曼梯度长度满足相同的矩阵方程。 -/
theorem gradient (ha : C.Adapted f) {p : Point} (hp : p ∈ C.e.source) :
    (C.form p).grad ‖mfderiv J L₁ f (C.e p)‖ := by
  have hx := C.e.map_source hp
  refine Form.grad_of_dual (C.positive hp) (norm_nonneg (mfderiv J L₁ f (C.e p))) ?_ ?_
  · intro K hK hk
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro v
    let w : Point := mfderiv J P C.e.symm (C.e p) v
    have hw : ‖mfderiv P J C.e p w‖ = ‖v‖ := by
      have hi := C.right_deriv hx v
      have he := C.e.left_inv hp
      have hcast : ∀ y : M, C.e p = y → ‖tangentSpaceCast J (C.e p) y v‖ = ‖v‖ := by
        rintro _ rfl
        rfl
      have hi' : ‖mfderiv P J C.e (C.e.symm (C.e p)) w‖ = ‖v‖ := by
        exact (congrArg norm hi).trans (hcast _ (C.e.right_inv hx).symm)
      rwa [he] at hi'
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    rw [C.scalar_deriv ha hx, mul_pow]
    change ‖w.1‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs, ← hw, C.square hp]
    exact hk _ _
  · intro a b
    have hb := (mfderiv J L₁ f (C.e p)).le_opNorm (mfderiv P J C.e p (a,b))
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
    rw [C.scalar_deriv ha hx, C.left_deriv hp, mul_pow, C.square hp] at hs
    exact (show a ^ 2 = ‖(a : ℝ)‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]).le.trans hs

end Patch

set_option backward.isDefEq.respectTransparency false in
/-- 标量函数的梯度长度用微分的算子范数表示。 -/
def slope [RiemannianBundle (fun x : M ↦ TangentSpace J x)] (f : M → ℝ) (x : M) : ℝ :=
  ‖mfderiv J L₁ f x‖

namespace Patch

variable (C : Patch M)

/-- 坐标映射在源域之外的值仅为便于表达推前测度而指定。 -/
def extend : Point → M := C.e.source.piecewise C.e (fun _ ↦ C.e 0)

theorem extend_eq {p : Point} (hp : p ∈ C.e.source) : C.extend p = C.e p := by
  rw [extend, Set.piecewise_eq_of_mem _ _ _ hp]

variable [MeasurableSpace M] [BorelSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 参数化已足以构造全部局部输入。 -/
def toCoordinates (ha : C.Adapted f) : Coordinates f (slope f) C.e.target where
  T := C.tensor
  ψ := C.extend
  measurable := C.e.continuousOn.measurable_piecewise continuousOn_const
    C.e.open_source.measurableSet
  image := by
    have h : EqOn C.extend C.e C.e.source := fun _ hp ↦ C.extend_eq hp
    exact h.image_eq.trans C.e.image_source_eq_target
  injective := by
    intro p hp q hq he
    rw [C.extend_eq hp, C.extend_eq hq] at he
    exact C.e.injOn hp hq he
  adapted := by
    intro p hp
    rw [C.extend_eq hp]
    exact ha p hp
  gradient := by
    intro p hp
    rw [C.extend_eq hp]
    exact C.gradient ha hp
  det_cont := C.pullback.regular.det
  zz_cont := C.pullback.regular.zz
  freeze := by
    intro p hp r hr
    obtain ⟨W, ho, hw, hs, hb⟩ := C.pullback.freezing p hp r hr
    refine ⟨W, ho, hw, hs, ?_⟩
    intro u hu v hv
    rw [C.extend_eq (hs hu), C.extend_eq (hs hv)]
    exact hb _ hu _ hv

end Patch

end BKP.Coarea
