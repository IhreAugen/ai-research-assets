module
public import BKP.Target
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# 李括号在实函数上的作用

在点 x 的一张固定坐标图中同时表达两个切向量场。先在整个坐标邻域内
核对一阶方向导数，才可在图心对它再求导。欧氏空间中二阶对称项抵消，
余下的两项就是向量场的李括号。本文件不需要黎曼度量、联络或全局光滑场。
-/

@[expose] public noncomputable section
namespace BKP.ScalarBracket
open Manifold Set Filter VectorField
open scoped Topology ContDiff Bundle
local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 460000

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] {x : M} {X Y : ∀ z : M, TangentSpace J z} {φ : M → ℝ}

/-- 逆坐标图拉回的向量场。 -/
def localField (x : M) (X : ∀ z : M, TangentSpace J z) : Plane → Plane :=
  mpullbackWithin J J (extChartAt J x).symm X (range J)

theorem localField_diff (hX : MDifferentiableAt J (ModelWithCorners.prod J J)
    (fun z => (X z : TangentBundle J M)) x) :
    DifferentiableAt ℝ (localField x X) (extChartAt J x x) := by
  have h := (hX.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  simpa only [localField,preimage_univ,univ_inter,modelWithCornersSelf_coe,range_id,
    differentiableWithinAt_univ] using! h

theorem localField_center (x : M) (X : ∀ z : M, TangentSpace J z) :
    localField x X (extChartAt J x x) = X x := by
  unfold localField
  rw [mpullbackWithin_apply,extChartAt_to_inv]
  exact mfderivWithin_extChartAt_symm_inverse_apply _

theorem bracket_center (x : M) (X Y : ∀ z : M, TangentSpace J z) :
    mlieBracket J X Y x =
      lieBracket ℝ (localField x X) (localField x Y) (extChartAt J x x) := by
  rw [← mlieBracketWithin_univ,mlieBracketWithin_apply,mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id]
  simp only [localField,preimage_univ,univ_inter,modelWithCornersSelf_coe,range_id,
    lieBracketWithin_univ]
  rfl

/-- 在图心直接按坐标计算实函数的导数。
两种导数在不可微时按各自的定义都取零。 -/
theorem chart_center (x : M) (f : M → ℝ) (v : TangentSpace J x) :
    mvfderiv J f x v =
      fderiv ℝ (f ∘ (extChartAt J x).symm) (extChartAt J x x) v := by
  by_cases h : MDifferentiableAt J L f x
  · rw [h.mvfderiv]
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  · have hf : ¬ DifferentiableAt ℝ (f ∘ (extChartAt J x).symm) (extChartAt J x x) := by
      rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source Plane x),
        modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ,
        mdifferentiableAt_iff_differentiableAt] at h
      exact h
    rw [fderiv_zero_of_not_differentiableAt hf]
    simp only [mvfderiv,mfderiv,h,ite_false,ContinuousLinearMap.comp_zero]
    rfl

/-- 一阶等式要在邻域内而非只在图心成立。 -/
theorem chart_point (X : ∀ z : M, TangentSpace J z) {y : Plane}
    (hy : y ∈ (extChartAt J x).target)
    (hφ : MDifferentiableAt J L φ ((extChartAt J x).symm y)) :
    mvfderiv J φ ((extChartAt J x).symm y) (X ((extChartAt J x).symm y)) =
      fderiv ℝ (φ ∘ (extChartAt J x).symm) y (localField x X y) := by
  have hc := mvfderiv_comp_mfderivWithin y hφ
    (mdifferentiableWithinAt_extChartAt_symm hy)
    (ModelWithCorners.uniqueMDiffOn J _ (mem_range_self y))
  have he := DFunLike.congr_fun hc (localField x X y)
  have hi := isInvertible_mfderivWithin_extChartAt_symm hy
  have hh : X ((extChartAt J x).symm y) =
      mfderivWithin J J (extChartAt J x).symm (range J) y (localField x X y) :=
    hi.inverse_apply_eq.mp rfl
  rw [mvfderivWithin_eq_fderivWithin] at he
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at he hh
  exact (congrArg (mvfderiv J φ ((extChartAt J x).symm y)) hh).trans he.symm

theorem chart_near (X : ∀ z : M, TangentSpace J z) (hφ : ContMDiffAt J L 2 φ x) :
    ((fun z => mvfderiv J φ z (X z)) ∘ (extChartAt J x).symm) =ᶠ[𝓝 (extChartAt J x x)]
      (fun y => fderiv ℝ (φ ∘ (extChartAt J x).symm) y (localField x X y)) := by
  have h : ∀ᶠ z in 𝓝 x, ContMDiffAt J L 2 φ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφ
  have ht : Tendsto (extChartAt J x).symm (𝓝 (extChartAt J x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := J) x).tendsto
  have hu : (extChartAt J x).target ∈ 𝓝 (extChartAt J x x) := by
    simpa only [modelWithCornersSelf_coe,range_id,nhdsWithin_univ] using
      (extChartAt_target_mem_nhdsWithin (I := J) x)
  filter_upwards [hu,ht.eventually h] with y hy hφy
  exact chart_point X hy (hφy.mdifferentiableAt (by simp))

theorem chart_twice (X : ∀ z : M, TangentSpace J z) (hφ : ContMDiffAt J L 2 φ x)
    (v : TangentSpace J x) :
    mvfderiv J (fun z => mvfderiv J φ z (X z)) x v =
      fderiv ℝ (fun y => fderiv ℝ (φ ∘ (extChartAt J x).symm) y (localField x X y))
        (extChartAt J x x) v := by
  rw [chart_center]
  exact DFunLike.congr_fun (chart_near X hφ).fderiv_eq v

omit [IsManifold J ∞ M] in
theorem chart_c2 (hφ : ContMDiffAt J L 2 φ x) :
    ContDiffAt ℝ 2 (φ ∘ (extChartAt J x).symm) (extChartAt J x x) := by
  simpa only [modelWithCornersSelf_coe,range_id,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] using (contMDiffAt_iff_source.mp hφ)

/-- 复合的一阶方向导数确实在 x 可微，外层导数无须使用不可微时的约定。 -/
theorem direction_differentiable
    (hX : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (X z : TangentBundle J M)) x)
    (hφ : ContMDiffAt J L 2 φ x) :
    MDifferentiableAt J L (fun z => mvfderiv J φ z (X z)) x := by
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source Plane x),
    modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ,
    mdifferentiableAt_iff_differentiableAt]
  have hd : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (extChartAt J x).symm)) (extChartAt J x x) :=
    ((chart_c2 hφ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (hd.clm_apply (localField_diff hX)).congr_of_eventuallyEq (chart_near X hφ)

/-- 两个向量场仅需在 x 处可微。实函数在 x 处二阶连续可微已足够。 -/
theorem apply_c2
    (hX : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (X z : TangentBundle J M)) x)
    (hY : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (Y z : TangentBundle J M)) x)
    (hφ : ContMDiffAt J L 2 φ x) :
    mvfderiv J φ x (mlieBracket J X Y x) =
      mvfderiv J (fun z => mvfderiv J φ z (Y z)) x (X x) -
        mvfderiv J (fun z => mvfderiv J φ z (X z)) x (Y x) := by
  have he := fderiv_apply_lieBracket (chart_c2 hφ) (by simp) (localField_diff hX) (localField_diff hY)
  rw [localField_center,localField_center] at he
  rw [chart_twice Y hφ,chart_twice X hφ,chart_center,bracket_center]
  exact he

/-- 与科苏公式中 d% 的记法一致。 -/
theorem mvfderiv_mlieBracket
    (hX : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (X z : TangentBundle J M)) x)
    (hY : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (Y z : TangentBundle J M)) x)
    (hφ : ContMDiffAt J L ∞ φ x) :
    mvfderiv J φ x (mlieBracket J X Y x) =
      mvfderiv J (fun z => mvfderiv J φ z (Y z)) x (X x) -
        mvfderiv J (fun z => mvfderiv J φ z (X z)) x (Y x) :=
  apply_c2 hX hY (hφ.of_le (by simp))

/-- 逐点的 [X,Y]φ = X(Yφ) − Y(Xφ)，直接使用 Mathlib 的流形导数与李括号。
用实数减法将两个不同基点处的实直线切向量按其标准坐标相减。 -/
theorem mfderiv_mlieBracket
    (hX : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (X z : TangentBundle J M)) x)
    (hY : MDifferentiableAt J (ModelWithCorners.prod J J)
      (fun z => (Y z : TangentBundle J M)) x)
    (hφ : ContMDiffAt J L ∞ φ x) :
    mfderiv J L φ x (mlieBracket J X Y x) = @Sub.sub ℝ _
      (mfderiv J L (fun z => mfderiv J L φ z (Y z)) x (X x))
      (mfderiv J L (fun z => mfderiv J L φ z (X z)) x (Y x)) :=
  mvfderiv_mlieBracket hX hY hφ

end BKP.ScalarBracket
