module

public import BKP.CoareaFreezing
public import BKP.Area
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# 直接从光滑图构造拉回度量

度量矩阵的三个系数取自两个坐标向量经微分推前后的内积。
切丛上的连续性给出系数连续，坐标逆映射的微分给出正定性。
参数域外以零延拓系数，参数化本身以一个固定像点延拓。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal RealInnerProductSpace Classical
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Patch

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

variable (C : Patch M)

def field (u : Point) (p : Point) : TangentSpace J (C.e p) := mfderiv P J C.e p u

def coeff (u v : Point) : Point → ℝ :=
  C.e.source.piecewise (fun p ↦ ⟪C.field u p, C.field v p⟫) (fun _ ↦ 0)

theorem coeff_source {p : Point} (hp : p ∈ C.e.source) (u v : Point) :
    C.coeff u v p = ⟪C.field u p, C.field v p⟫ := by
  rw [coeff, piecewise_eq_of_mem _ _ _ hp]

def form (p : Point) : Form where
  aa := C.coeff (1,0) (1,0) p
  az := C.coeff (1,0) (0,1) p
  zz := C.coeff (0,1) (0,1) p

set_option backward.isDefEq.respectTransparency false in
theorem square {p : Point} (hp : p ∈ C.e.source) (w : Point) :
    ‖mfderiv P J C.e p w‖ ^ 2 = (C.form p).square w.1 w.2 := by
  have he : mfderiv P J C.e p w =
      w.1 • C.field (1,0) p + w.2 • C.field (0,1) p := by
    have hw : w = w.1 • ((1,0) : Point) + w.2 • ((0,1) : Point) := by
      ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [he, ← real_inner_self_eq_norm_sq]
  simp only [Form.square, form, coeff_source C hp, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (C.field (0,1) p) (C.field (1,0) p)]
  ring

theorem positive {p : Point} (hp : p ∈ C.e.source) : (C.form p).positive := by
  intro u v huv
  have hne : mfderiv P J C.e p (u,v) ≠ 0 := by
    intro he
    have h := C.left_deriv hp (u,v)
    rw [he, map_zero] at h
    rcases huv with h₁|h₂
    · exact h₁ (congrArg Prod.fst h.symm)
    · exact h₂ (congrArg Prod.snd h.symm)
  rw [← C.square hp (u,v)]
  exact pow_pos (norm_pos_iff.mpr hne) _

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
omit [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)] in
theorem field_cont (u : Point) :
    ContinuousOn (fun p ↦ (C.field u p : TangentBundle J M)) C.e.source := by
  intro p hp
  let i : Point → TangentBundle P Point := fun z ↦ ⟨z,u⟩
  have hi : Continuous i :=
    (tangentBundleModelSpaceHomeomorph P).symm.continuous.comp
      (show Continuous (fun z : Point ↦ (z,u)) from continuous_id.prodMk continuous_const)
  have hf : ContMDiffAt P J 1 C.e (i p).proj :=
    C.forward.contMDiffAt (C.e.open_source.mem_nhds hp)
  exact ((hf.continuousAt_tangentMap (x₀ := i p) le_rfl).comp
    (hi.continuousAt (x := p))).continuousWithinAt

theorem inner_cont (u v : Point) :
    ContinuousOn (fun p ↦ ⟪C.field u p, C.field v p⟫) C.e.source := by
  let _ := continuous_tensor (M := M)
  exact (C.field_cont u).inner_bundle (C.field_cont v)

theorem coeff_meas (u v : Point) : Measurable (C.coeff u v) :=
  (C.inner_cont u v).measurable_piecewise continuousOn_const C.e.open_source.measurableSet

theorem coeff_cont (u v : Point) : ContinuousOn (C.coeff u v) C.e.source :=
  (C.inner_cont u v).congr (fun _ hp ↦ C.coeff_source hp u v)

def tensor : Tensor where
  V := C.e.source
  domain := C.e.open_source.measurableSet
  G := C.form
  det_meas := ((C.coeff_meas (1,0) (1,0)).mul (C.coeff_meas (0,1) (0,1))).sub
    ((C.coeff_meas (1,0) (0,1)).pow_const 2)
  zz_meas := C.coeff_meas (0,1) (0,1)
  pos := fun _ hp ↦ C.positive hp

theorem pullback : C.Pullback C.tensor where
  domain := rfl
  regular := ⟨C.e.open_source, C.coeff_cont _ _, C.coeff_cont _ _, C.coeff_cont _ _⟩
  length := fun _ hp ↦ C.square hp

end BKP.Coarea.Patch
