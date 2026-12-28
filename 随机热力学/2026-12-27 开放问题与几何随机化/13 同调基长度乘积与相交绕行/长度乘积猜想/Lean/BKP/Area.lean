module

public import BKP.Intrinsic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# 紧黎曼曲面的二维 Hausdorff 测度

先证明坐标逆映射在足够小的凸球上具有一个共同的 Lipschitz 常数。
对任意两点在坐标中连接线段，沿整条线段估计速度。
这比固定中心的单点估计更强，因而可以直接控制像集的 Hausdorff 测度。

线段求导沿用 Mathlib.Geometry.Manifold.Riemannian.Basic 中
`eventually_riemannianEDist_le_edist_extChartAt` 的方法。
-/

@[expose] public noncomputable section
namespace BKP
open scoped Bundle ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

local notation "J" => 𝓘(ℝ, Plane)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [smooth : IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

omit [IsRiemannianManifold J M] in
/-- 光滑的度量张量当然也连续。此处给出实例的具体来源，避免重复要求。 -/
theorem continuous_tensor :
    IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J x) := by
  obtain ⟨g, hg, hg'⟩ := smooth.exists_contMDiff
  exact ⟨g, hg.continuous, hg'⟩

set_option backward.isDefEq.respectTransparency false in
omit smooth in
/-- 在同一凸域上同时控制所有端点对。 -/
theorem chart_lipschitz_of_derivative (x : M) {D : Set Plane} (hD : Convex ℝ D)
    (ht : D ⊆ (extChartAt J x).target) {K : ℝ≥0}
    (hK : ∀ z ∈ D, ‖mfderivWithin J J (extChartAt J x).symm (range J) z‖ₑ ≤ K) :
    LipschitzOnWith K (extChartAt J x).symm D := by
  intro u hu v hv
  let a := ContinuousAffineMap.lineMap (R := ℝ) u v
  let f := (extChartAt J x).symm
  let p := f ∘ a
  have segment_in : MapsTo a (Icc 0 1) D := by
    rw [mapsTo_iff_image_subset]
    simpa only [a, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      using hD.segment_subset hu hv
  have target_in : MapsTo a (Icc 0 1) (extChartAt J x).target :=
    fun _ ht' => ht (segment_in ht')
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) J 1 a (Icc 0 1) :=
    (contMDiff_iff_contDiff.mpr a.contDiff).contMDiffOn
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) J 1 p (Icc 0 1) := (contMDiffOn_extChartAt_symm x).comp hs target_in
  rw [IsRiemannianManifold.out («I» := J)]
  refine (riemannianEDist_le_pathELength hp ?_ ?_ zero_le_one).trans ?_
  · simp [p, f, a, ContinuousAffineMap.coe_lineMap_eq]
  · simp [p, f, a, ContinuousAffineMap.coe_lineMap_eq]
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_fderiv_lineMap_eq_edist,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc ?_
  intro t h
  have hd : mfderivWithin 𝓘(ℝ, ℝ) J p (Icc 0 1) t =
      (mfderivWithin J J f (range J) (a t)) ∘L (mfderivWithin 𝓘(ℝ, ℝ) J a (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (target_in h)
    · exact hs.mdifferentiableOn one_ne_zero _ h
    · exact fun _ hz => extChartAt_target_subset_range x (target_in hz)
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ h
  have he : mfderivWithin 𝓘(ℝ, ℝ) J p (Icc 0 1) t 1 =
      mfderivWithin J J f (range J) (a t) (mfderivWithin 𝓘(ℝ, ℝ) J a (Icc 0 1) t 1) :=
    congr($hd 1)
  rw [he]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  apply mul_le_mul (hK _ (segment_in h)) _ zero_le zero_le
  simp only [mfderivWithin_eq_fderivWithin]
  exact le_rfl

/-- 每个点有一个被有限半径的坐标球覆盖的邻域，且坐标逆函数在此球上 Lipschitz。 -/
theorem chart_patch (x : M) :
    ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧
      LipschitzOnWith K (extChartAt J x).symm (ball (extChartAt J x x) r) ∧
      (extChartAt J x).symm '' ball (extChartAt J x x) r ∈ 𝓝 x := by
  let := continuous_tensor (M := M)
  obtain ⟨K, _, hK⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt J x
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := J) x) hK)
  have incl : ball (extChartAt J x x) r ⊆ ball (extChartAt J x x) r ∩ range J :=
    fun z hz => ⟨hz, z, rfl⟩
  refine ⟨r, K, hr, chart_lipschitz_of_derivative x (convex_ball _ _)
    (fun _ hz => (h (incl hz)).1) (fun _ hz => (h (incl hz)).2.le), ?_⟩
  have hpre : (extChartAt J x) ⁻¹' ball (extChartAt J x x) r ∈ 𝓝 x :=
    extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
      (nhdsWithin_le_nhds (ball_mem_nhds _ hr))
  filter_upwards [hpre, chart_source_mem_nhds Plane x] with y hy hs
  exact ⟨_, hy, (extChartAt J x).left_inv (by simpa using hs)⟩

/-- 欧氏面积测度对有界球有限。这里不需要先确定归一化常数。 -/
theorem plane_ball_finite (x : Plane) (r : ℝ) : μH[2] (ball x r) < ⊤ := by
  have hdim : (2:ℝ) = (Module.finrank ℝ Plane : ℝ) := by simp [Plane]
  rw [hdim]
  exact measure_ball_lt_top

variable [MeasurableSpace M] [BorelSpace M]

theorem locally_finite_area : IsLocallyFiniteMeasure (μH[2] : Measure M) := by
  constructor
  intro x
  obtain ⟨r, K, _, hK, hnb⟩ := chart_patch x
  refine ⟨_, hnb, (hK.hausdorffMeasure_image_le (d := 2) (by norm_num)).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
    (plane_ball_finite _ _)

/-- 只要求主定理本身的流形条件。取实数前可以排除无穷大。 -/
theorem finite_area [CompactSpace M] : μH[2] (univ : Set M) < ⊤ := by
  let := locally_finite_area (M := M)
  exact isCompact_univ.measure_lt_top

end BKP
