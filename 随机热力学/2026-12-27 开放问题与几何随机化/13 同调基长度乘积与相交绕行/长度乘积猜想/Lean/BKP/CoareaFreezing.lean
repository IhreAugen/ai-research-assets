module

public import BKP.CoareaPath

/-!
# 黎曼曲面上 C¹ 坐标中的局部距离

从坐标图及其逆的 C¹ 性、度量的拉回矩阵出发。
用链式法则消去正反坐标变换，先比较切向量，再比较点对距离。
推论给出面积及全部水平弧长的坐标公式，并接入全局共面积。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- e 从开参数域映到曲面，e.symm 给出曲面上的坐标函数。 -/
structure Patch (M : Type*) [MetricSpace M] [ChartedSpace Plane M] where
  e : OpenPartialHomeomorph Point M
  forward : ContMDiffOn P J 1 e e.source
  backward : ContMDiffOn J P 1 e.symm e.target

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

namespace Patch

variable (C : Patch M)

theorem diff {p : Point} (hp : p ∈ C.e.source) : MDifferentiableAt P J C.e p :=
  (C.forward.contMDiffAt (C.e.open_source.mem_nhds hp)).mdifferentiableAt one_ne_zero

theorem diff_inv {x : M} (hx : x ∈ C.e.target) : MDifferentiableAt J P C.e.symm x :=
  (C.backward.contMDiffAt (C.e.open_target.mem_nhds hx)).mdifferentiableAt one_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- 先按参数化、再按坐标映射求导，得到坐标域上的恒等算子。 -/
theorem left_deriv {p : Point} (hp : p ∈ C.e.source) (v : Point) :
    mfderiv J P C.e.symm (C.e p) (mfderiv P J C.e p v) = v := by
  have h : C.e.symm ∘ C.e =ᶠ[𝓝 p] id := by
    filter_upwards [C.e.open_source.mem_nhds hp] with z hz
    exact C.e.left_inv hz
  have hm := h.mfderiv_eq (I := P) (I' := P)
  rw [mfderiv_comp _ (C.diff_inv (C.e.map_source hp)) (C.diff hp), mfderiv_id] at hm
  exact congr($hm v)

set_option backward.isDefEq.respectTransparency false in
/-- 曲面方向的恒等式记录切空间基点，随后用基点相等消去换型。 -/
theorem right_deriv {x : M} (hx : x ∈ C.e.target) (v : TangentSpace J x) :
    mfderiv P J C.e (C.e.symm x) (mfderiv J P C.e.symm x v) =
      tangentSpaceCast J x (C.e (C.e.symm x)) v := by
  have h : C.e ∘ C.e.symm =ᶠ[𝓝 x] id := by
    filter_upwards [C.e.open_target.mem_nhds hx] with y hy
    exact C.e.right_inv hy
  have hm := h.mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp _ (C.diff (C.e.map_target hx)) (C.diff_inv hx), mfderiv_id] at hm
  exact congr($hm v)

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

/-- 仅声明坐标中的矩阵是切向量的拉回度量。 -/
structure Pullback (C : Patch M) (T : Tensor) : Prop where
  domain : T.V = C.e.source
  regular : T.Regular
  length : ∀ p ∈ T.V, ∀ w : Point, ‖mfderiv P J C.e p w‖ ^ 2 = (T.G p).square w.1 w.2

namespace Pullback

variable {C : Patch M} {T : Tensor} (h : C.Pullback T)

include h

theorem speed {p : Point} (hp : p ∈ T.V) (w : Point) :
    ‖mfderiv P J C.e p w‖ = ‖(T.G p).frameLinear w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h.length p hp w, Form.norm_frame_sq (T.pos p hp)]

theorem speed_inv {x : M} (hx : x ∈ C.e.target) (v : TangentSpace J x) :
    ‖(T.G (C.e.symm x)).frameLinear (mfderiv J P C.e.symm x v)‖ = ‖v‖ := by
  have hp : C.e.symm x ∈ T.V := h.domain.symm ▸ C.e.map_target hx
  refine (h.speed hp (mfderiv J P C.e.symm x v)).symm.trans ?_
  rw [C.right_deriv hx v]
  have he : ∀ y : M, x = y → ‖tangentSpaceCast J x y v‖ = ‖v‖ := by
    rintro _ rfl
    rfl
  exact he _ (C.e.right_inv hx).symm

set_option backward.isDefEq.respectTransparency false in
theorem forward_speed {p q : Point} (hq : q ∈ T.V) {r : ℝ}
    (hb : ∀ v : Point, ‖(T.G q).frameLinear v‖ ≤ r * ‖(T.G p).frameLinear v‖)
    (w : Point) :
    ‖mfderiv P J C.e q w‖ ≤ r * ‖(T.G p).frameLinear w‖ := by
  rw [h.speed hq]
  exact hb _

set_option backward.isDefEq.respectTransparency false in
theorem inverse_speed {p : Point} {x : M} (hx : x ∈ C.e.target) {r : ℝ}
    (hb : ∀ v : Point, ‖(T.G p).frameLinear v‖ ≤ r * ‖(T.G (C.e.symm x)).frameLinear v‖)
    (w : TangentSpace J x) :
    ‖mfderiv J J ((T.G p).frameLinear ∘ C.e.symm) x w‖ ≤ r * ‖w‖ := by
  have hd : MDifferentiableAt P J (T.G p).frameLinear (C.e.symm x) :=
    ((T.G p).frameLinear.contMDiff (n := 1) _).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp _ hd (C.diff_inv hx), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  have hi := hb (mfderiv J P C.e.symm x w)
  rw [h.speed_inv hx] at hi
  exact hi

variable [IsRiemannianManifold J M]

/-- 一阶张量比较对开参数域内足够接近 p 的所有点对同时成立。 -/
theorem freezing : Freezing T C.e := by
  intro p hp r hr
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hp' : p ∈ C.e.source := h.domain ▸ hp
  have hx := C.e.map_source hp'
  let A := (T.G p).frameLinear
  let F := A ∘ C.e.symm
  have hf : ContMDiffOn J J 1 F C.e.target :=
    A.contMDiff.comp_contMDiffOn C.backward
  have hb := h.regular.compare hp hr'
  have hi := (C.diff_inv hx).continuousAt
  have he : C.e.symm (C.e p) = p := C.e.left_inv hp'
  rw [ContinuousAt, he] at hi
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (C.e.open_target.mem_nhds hx) (hi.eventually hb))
  have hF : LipschitzOnWith r F (ball (C.e p) (R/4)) := by
    refine near_bound F hR (hf.mono (fun _ hy ↦ (hsub hy).1)) (zero_lt_one.trans hr) ?_
    intro y hy w
    exact h.inverse_speed (hsub hy).1 (fun v ↦ ((hsub hy).2 v).2) w
  have hpre := (C.diff hp').continuousAt.preimage_mem_nhds
    (ball_mem_nhds (C.e p) (by positivity : 0 < R/4))
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (h.regular.opened.mem_nhds hp) (inter_mem hb hpre))
  have hv : ball p ρ ⊆ T.V := fun _ hy ↦ (hsmall hy).1
  refine ⟨ball p ρ, isOpen_ball, mem_ball_self hρ, hv, ?_⟩
  intro u hu v hv'
  rw [← Form.frame_dist (T.pos p hp)]
  constructor
  · refine segment_bound C.e A C.e.open_source C.forward (convex_ball p ρ)
      (h.domain ▸ hv) ?_ hu hv'
    intro q hq w
    exact h.forward_speed (hv hq) (fun z ↦ ((hsmall hq).2.1 z).1) w
  · have hdist := hF.dist_le_mul _ (show C.e u ∈ ball (C.e p) (R/4) from (hsmall hu).2.2)
      _ (show C.e v ∈ ball (C.e p) (R/4) from (hsmall hv').2.2)
    change dist (A (C.e.symm (C.e u))) (A (C.e.symm (C.e v))) ≤ _ at hdist
    rw [C.e.left_inv (h.domain ▸ hv hu), C.e.left_inv (h.domain ▸ hv hv')] at hdist
    exact hdist

end Pullback
end Patch

end BKP.Coarea
