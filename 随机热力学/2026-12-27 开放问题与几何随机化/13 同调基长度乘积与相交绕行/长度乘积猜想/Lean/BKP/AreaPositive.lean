module

public import BKP.Area
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# 非空开集的面积与度量缩放

先在较小的度量球上一致估计坐标映射的 Lipschitz 常数。
两点间取几乎最短的光滑路径，由路径全长控制它离开起点的程度，
从而始终在有共同导数界的坐标邻域中。
再用二维 Hausdorff 测度在 Lipschitz 映射下的估计得到面积正性。
-/

@[expose] public noncomputable section

namespace BKP

open scoped Bundle ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

section Positive

local notation "J" => 𝓘(ℝ, Plane)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [smooth : IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

set_option backward.isDefEq.respectTransparency false in
omit smooth [IsRiemannianManifold J M] in
/-- 坐标中的端点距离由原曲线的速度积分控制。
导数的链式法则与 Mathlib 的黎曼距离局部拓扑比较一致。 -/
theorem chart_distance_along (x : M) (γ : ℝ → M)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ (Icc 0 1))
    (hc : MapsTo γ (Icc 0 1) (chartAt Plane x).source)
    {K : ℝ≥0} (hk : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv J J (extChartAt J x) (γ t)‖ₑ ≤ K) :
    edist (extChartAt J x (γ 0)) (extChartAt J x (γ 1)) ≤ K * pathELength J γ 0 1 := by
  let f := extChartAt J x ∘ γ
  have hf : ContMDiffOn 𝓘(ℝ, ℝ) J 1 f (Icc 0 1) :=
    contMDiffOn_extChartAt.comp (I' := J) (t := (chartAt Plane x).source) hγ hc
  rw [edist_comm, eDist_eq_eNorm_sub]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin f (Icc 0 1) t‖ₑ := by
      exact eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
        (contMDiffOn_iff_contDiffOn.mp hf) zero_le_one
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) J f (Icc 0 1) t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, K * ‖mfderivWithin 𝓘(ℝ, ℝ) J γ (Icc 0 1) t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hd : mfderivWithin 𝓘(ℝ, ℝ) J f (Icc 0 1) t =
          (mfderiv J J (extChartAt J x) (γ t)) ∘L
          (mfderivWithin 𝓘(ℝ, ℝ) J γ (Icc 0 1) t) := by
        apply mfderiv_comp_mfderivWithin
        · exact mdifferentiableAt_extChartAt (hc ht)
        · exact hγ.mdifferentiableOn one_ne_zero _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      have he : mfderivWithin 𝓘(ℝ, ℝ) J f (Icc 0 1) t 1 =
          mfderiv J J (extChartAt J x) (γ t) (mfderivWithin 𝓘(ℝ, ℝ) J γ (Icc 0 1) t 1) :=
        congr($hd 1)
      rw [he]
      exact (ContinuousLinearMap.le_opENorm _ _).trans
        (mul_le_mul (hk _ ht) le_rfl zero_le zero_le)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]

set_option backward.isDefEq.respectTransparency false in
omit smooth in
/-- 令大球半径为 R。小球中任意两点相距不到 R/2，可把近极小路径的
长度限制在 3R/4 以内，故每个中间点都在导数有界的大球中。 -/
theorem forward_chart_lipschitz (x : M) {R : ℝ} (hr : 0 < R)
    (hc : ball x R ⊆ (chartAt Plane x).source) {K : ℝ≥0} (hK : 0 < K)
    (hk : ∀ y ∈ ball x R, ‖mfderiv J J (extChartAt J x) y‖ₑ ≤ K) :
    LipschitzOnWith K (extChartAt J x) (ball x (R / 4)) := by
  intro u hu v hv
  rw [mem_ball] at hu hv
  have huv : edist u v < ENNReal.ofReal (3 * R / 4) := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [dist_triangle_right u v x]
  rw [mul_comm, ← ENNReal.div_le_iff (by simpa using hK.ne') ENNReal.coe_ne_top]
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  have hlt := lt_min hs huv
  rw [IsRiemannianManifold.out («I» := J)] at hlt
  obtain ⟨γ, hu', hv', hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt
  have hstay : MapsTo γ (Icc 0 1) (ball x R) := by
    intro t ht
    have he : edist u (γ t) ≤ pathELength J γ 0 1 := by
      rw [IsRiemannianManifold.out («I» := J)]
      apply le_trans _ (pathELength_mono (le_refl 0) ht.2)
      exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hu' rfl ht.1
    have hd := he.trans_lt ((lt_min_iff.mp hlen).2)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd
    rw [mem_ball]
    linarith [dist_triangle_left (γ t) x u]
  have hbound := chart_distance_along x γ hγ (fun _ ht => hc (hstay ht))
    (fun _ ht => hk _ (hstay ht))
  rw [hu', hv'] at hbound
  rw [ENNReal.div_le_iff (by simpa using hK.ne') ENNReal.coe_ne_top, mul_comm]
  exact hbound.trans (mul_le_mul le_rfl (lt_min_iff.mp hlen).1.le zero_le zero_le)

/-- 正向坐标映射在某个邻域上对任意一对点都具有同一个 Lipschitz 上界。 -/
theorem forward_chart_patch (x : M) :
    ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ 0 < K ∧
      LipschitzOnWith K (extChartAt J x) (ball x r) := by
  let := continuous_tensor (M := M)
  obtain ⟨K, hK, hk⟩ := eventually_eNorm_mfderiv_extChartAt_lt J x
  obtain ⟨R, hr, hu⟩ := Metric.mem_nhds_iff.mp (inter_mem (chart_source_mem_nhds Plane x) hk)
  exact ⟨R / 4, K, by positivity, hK, forward_chart_lipschitz x hr
    (fun _ hy => (hu hy).1) hK (fun _ hy => (hu hy).2.le)⟩

theorem plane_ball_pos (x : Plane) {r : ℝ} (hr : 0 < r) : 0 < μH[2] (ball x r) := by
  have hdim : (2 : ℝ) = (Module.finrank ℝ Plane : ℝ) := by simp [Plane]
  rw [hdim]
  exact Metric.measure_ball_pos _ x hr

/-- 任一邻域的二维 Hausdorff 测度均为正。坐标像包含一个欧氏开球。 -/
theorem hausdorff_area_pos_of_mem_nhds [MeasurableSpace M] [BorelSpace M]
    {x : M} {U : Set M} (hU : U ∈ 𝓝 x) : 0 < μH[2] U := by
  obtain ⟨r, K, hr, _, hlip⟩ := forward_chart_patch x
  let V := U ∩ ball x r
  have hV : V ∈ 𝓝 x := inter_mem hU (ball_mem_nhds _ hr)
  have him : extChartAt J x '' V ∈ 𝓝 (extChartAt J x x) :=
    extChartAt_image_nhds_mem_nhds_of_boundaryless hV
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp him
  have hsmall := (hlip.mono (show V ⊆ ball x r from inter_subset_right)).hausdorffMeasure_image_le
    (d := 2) (by norm_num)
  have hpos := ((plane_ball_pos _ hs).trans_le (measure_mono hsub)).trans_le hsmall
  exact (ENNReal.mul_pos_iff.mp hpos).2.trans_le (measure_mono inter_subset_left)

theorem open_area_pos [MeasurableSpace M] [BorelSpace M] {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < μH[2] U := by
  obtain ⟨x, hx⟩ := hne
  exact hausdorff_area_pos_of_mem_nhds (hU.mem_nhds hx)

theorem area_open_pos_measure [MeasurableSpace M] [BorelSpace M] :
    Measure.IsOpenPosMeasure (μH[2] : Measure M) :=
  ⟨fun _ ho hn => (open_area_pos ho hn).ne'⟩

/-- 归一化前的实数面积严格为正。紧性用来排除无穷大，非空性排除空流形。 -/
theorem surfaceArea_pos [CompactSpace M] [Nonempty M] : 0 < surfaceArea M := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  change 0 < Real.pi / 4 * (μH[2] (univ : Set M)).toReal
  exact mul_pos (by positivity) (ENNReal.toReal_pos
    (open_area_pos isOpen_univ Set.univ_nonempty).ne' finite_area.ne)

end Positive

/-! ## 常数缩放，拓扑和奇异链保持不变

参数 h 是缩放因子 k 为正的证明。类型副本让 Lean 可以同时使用缩放前后的距离。
用 ofDistTopology 保留原拓扑，所以路径、连续单形、边界和一维同调模直接相同。
-/

/-- 距离乘以正常数，保持原拓扑。 -/
@[instance_reducible] def scaledMetric (X : Type*) [MetricSpace X] {k : ℝ} (h : 0 < k) : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y : X => k * dist x y)
    (fun x => by rw [dist_self, mul_zero])
    (fun x y => by rw [dist_comm])
    (fun x y z => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle x y z) h.le)
    (fun U => by
      rw [Metric.isOpen_iff]
      constructor
      · intro ho x hx
        obtain ⟨r, hr, hball⟩ := ho x hx
        refine ⟨k * r, mul_pos h hr, ?_⟩
        intro y hy
        exact hball (mem_ball.mpr (by rw [dist_comm]; exact lt_of_mul_lt_mul_left hy h.le))
      · intro ho x hx
        obtain ⟨r, hr, hball⟩ := ho x hx
        refine ⟨r / k, div_pos hr h, ?_⟩
        intro y hy
        rw [mem_ball, dist_comm, lt_div_iff₀ h, mul_comm] at hy
        exact hball y hy)
    (fun _ _ hz => eq_of_dist_eq_zero ((mul_eq_zero.mp hz).resolve_left h.ne'))

/-- 同一空间的度量副本。 -/
def MetricScale (X : Type*) {k : ℝ} (_ : 0 < k) := X

namespace MetricScale

variable {X : Type*} [MetricSpace X] {k : ℝ} (h : 0 < k)

instance : MetricSpace (MetricScale X h) := scaledMetric X h

/-- 同一点在新度量下的表示。 -/
def up (x : X) : MetricScale X h := x

/-- 同一点在原度量下的表示。 -/
def down (y : MetricScale X h) : X := y

omit [MetricSpace X] in
@[simp] theorem down_up (x : X) : down h (up h x) = x := rfl

omit [MetricSpace X] in
@[simp] theorem up_down (y : MetricScale X h) : up h (down h y) = y := rfl

theorem dist_up (x y : X) : dist (up h x) (up h y) = k * dist x y := rfl

theorem dist_down (x y : MetricScale X h) : dist (down h x) (down h y) = k⁻¹ * dist x y := by
  rw [← up_down h x, ← up_down h y, dist_up, down_up, down_up, inv_mul_cancel_left₀ h.ne']

theorem edist_up (x y : X) :
    edist (up h x) (up h y) = ENNReal.ofReal k * edist x y := by
  rw [edist_dist, dist_up, ENNReal.ofReal_mul h.le, edist_dist]

theorem edist_down (x y : MetricScale X h) :
    edist (down h x) (down h y) = ENNReal.ofReal k⁻¹ * edist x y := by
  rw [edist_dist, dist_down, ENNReal.ofReal_mul (inv_nonneg.mpr h.le), edist_dist]

theorem lipschitz_up : LipschitzWith ⟨k, h.le⟩ (up h (X := X)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => (dist_up h x y).le

theorem lipschitz_down :
    LipschitzWith ⟨k⁻¹, inv_nonneg.mpr h.le⟩ (down h (X := X)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => (dist_down h x y).le

def homeomorph : X ≃ₜ MetricScale X h where
  toFun := up h
  invFun := down h
  left_inv := down_up h
  right_inv := up_down h
  continuous_toFun := (lipschitz_up h).continuous
  continuous_invFun := (lipschitz_down h).continuous

instance [CompactSpace X] : CompactSpace (MetricScale X h) :=
  (homeomorph h (X := X)).compactSpace

instance [ConnectedSpace X] : ConnectedSpace (MetricScale X h) :=
  inferInstanceAs (ConnectedSpace X)

variable {x y : X}

/-- 缩放前后的路径在定义上相同，重用相同的参数。 -/
def upPath (p : Path x y) : Path (up h x) (up h y) := p

def downPath {u v : MetricScale X h} (p : Path u v) : Path (down h u) (down h v) := p

@[simp] theorem down_upPath (p : Path x y) : downPath h (upPath h p) = p := rfl

@[simp] theorem up_downPath {u v : MetricScale X h} (p : Path u v) :
    upPath h (downPath h p) = p := rfl

/-- 每一个分割的距离和乘以 k，任意路径的长度也如此，允许长度无穷。 -/
theorem length_up (p : Path x y) :
    (upPath h p).length = ENNReal.ofReal k * p.length := by
  rw [Path.length_eq_eVariationOn, Path.length_eq_eVariationOn, eVariationOn, eVariationOn,
    ENNReal.mul_iSup]
  apply iSup_congr
  intro u
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => edist_up h (p (u.2.val (i + 1))) (p (u.2.val i)))

theorem length_down {u v : MetricScale X h} (p : Path u v) :
    (downPath h p).length = ENNReal.ofReal k⁻¹ * p.length := by
  rw [Path.length_eq_eVariationOn, Path.length_eq_eVariationOn, eVariationOn, eVariationOn,
    ENNReal.mul_iSup]
  apply iSup_congr
  intro w
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => edist_down h (p (w.2.val (i + 1))) (p (w.2.val i)))

theorem length_up_real (p : Path x y) :
    (upPath h p).length.toReal = k * p.length.toReal := by
  rw [length_up, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.le]

theorem length_down_real {u v : MetricScale X h} (p : Path u v) :
    (downPath h p).length.toReal = k⁻¹ * p.length.toReal := by
  rw [length_down, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr h.le)]

/-- 对任意集合，二维 Hausdorff 测度严格按距离倍数的平方缩放。
使用双向 Lipschitz 界，因而无需有限测度或可测集条件。 -/
theorem hausdorff_area [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (MetricScale X h)] [BorelSpace (MetricScale X h)] (U : Set X) :
    μH[2] (up h '' U) = (ENNReal.ofReal k)^2 * μH[2] U := by
  have h₁ := (lipschitz_up h (X := X)).hausdorffMeasure_image_le (d := 2) (by norm_num) U
  have h₂ := (lipschitz_down h (X := X)).hausdorffMeasure_image_le
    (d := 2) (by norm_num) (up h '' U)
  rw [ENNReal.rpow_two] at h₁ h₂
  erw [← ENNReal.ofReal_coe_nnreal] at h₁ h₂
  have he : down h '' (up h '' U) = U := by
    rw [Set.image_image]
    exact Set.image_id _
  rw [he] at h₂
  change μH[2] U ≤ (ENNReal.ofReal k⁻¹)^2 * μH[2] (up h '' U) at h₂
  refine le_antisymm h₁ ?_
  calc
    _ ≤ (ENNReal.ofReal k)^2 * ((ENNReal.ofReal k⁻¹)^2 * μH[2] (up h '' U)) :=
      mul_le_mul le_rfl h₂ zero_le zero_le
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul h.le, mul_inv_cancel₀ h.ne',
        ENNReal.ofReal_one, one_pow, one_mul]

theorem surfaceArea_scale : surfaceArea (MetricScale X h) = k^2 * surfaceArea X := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace (MetricScale X h) := borel (MetricScale X h)
  let : BorelSpace (MetricScale X h) := ⟨rfl⟩
  have he := hausdorff_area h (Set.univ : Set X)
  have hsurj : Function.Surjective (up h (X := X)) := (homeomorph h).surjective
  rw [Set.image_univ, hsurj.range_eq] at he
  change Real.pi / 4 * (μH[2] (Set.univ : Set (MetricScale X h))).toReal =
    k^2 * (Real.pi / 4 * (μH[2] (Set.univ : Set X)).toReal)
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h.le]
  ring

/-- 缩放后度量仍然内蕴。 -/
theorem intrinsic (hi : Intrinsic X) : Intrinsic (MetricScale X h) := by
  intro u v s hs
  have hk : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr h).ne'
  have he : edist u v = ENNReal.ofReal k * edist (down h u) (down h v) := by
    simpa only [up_down] using edist_up h (down h u) (down h v)
  rw [he, mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hk) (Or.inl ENNReal.ofReal_ne_top)] at hs
  obtain ⟨p, hp⟩ := hi _ _ _ hs
  have hl : (upPath h p).length < s := by
    rw [length_up, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hk) (Or.inl ENNReal.ofReal_ne_top)).mp hp
  rw [← up_down h u, ← up_down h v]
  exact ⟨upPath (X := X) h p, hl⟩

/-! ## 同调与闭测地线 -/

open Singular

/-- 缩放使用相同的拓扑和奇异单形，恒等映射给出同调模的线性等价。 -/
def homology (R : Type*) [CommRing R] : H1 R X ≃ₗ[R] H1 R (MetricScale X h) :=
  LinearEquiv.refl R (H1 R X)

theorem loopClass_up (R : Type*) [CommRing R] (p : Path x x) :
    homology h R (loopClass R p) = loopClass R (upPath h p) := rfl

theorem loopClass_down (R : Type*) [CommRing R] {u : MetricScale X h} (p : Path u u) :
    (homology h R).symm (loopClass R p) = loopClass R (downPath h p) := rfl

theorem rank_eq : modTwoRank (MetricScale X h) = modTwoRank X := rfl

/-- 常数缩放下保留参数圆和局部极小的参数半径。 -/
def upGeodesic (γ : ClosedGeodesic X) : ClosedGeodesic (MetricScale X h) where
  base := up h γ.base
  path := upPath h γ.path
  rectifiable := by
    rw [length_up]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top γ.rectifiable.lt_top).ne
  positive := by
    rw [length_up]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h).ne' γ.positive.ne'
  localMin := by
    obtain ⟨δ, hδ, hl⟩ := γ.localMin
    refine ⟨δ, hδ, ?_⟩
    intro s t hst
    change dist (up h (γ.path s)) (up h (γ.path t)) = _
    rw [dist_up, length_up_real, hl s t hst, mul_assoc]

def downGeodesic (γ : ClosedGeodesic (MetricScale X h)) : ClosedGeodesic X where
  base := down h γ.base
  path := downPath h γ.path
  rectifiable := by
    rw [length_down]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top γ.rectifiable.lt_top).ne
  positive := by
    rw [length_down]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr h)).ne' γ.positive.ne'
  localMin := by
    obtain ⟨δ, hδ, hl⟩ := γ.localMin
    refine ⟨δ, hδ, ?_⟩
    intro s t hst
    change dist (down h (γ.path s)) (down h (γ.path t)) = _
    rw [dist_down, length_down_real, hl s t hst, mul_assoc]

def geodesics : ClosedGeodesic X ≃ ClosedGeodesic (MetricScale X h) where
  toFun := upGeodesic h
  invFun := downGeodesic h
  left_inv _ := rfl
  right_inv _ := rfl

theorem len_up (γ : ClosedGeodesic X) : (upGeodesic h γ).len = k * γ.len :=
  length_up_real h γ.path

theorem len_down (γ : ClosedGeodesic (MetricScale X h)) :
    (downGeodesic h γ).len = k⁻¹ * γ.len :=
  length_down_real h γ.path

/-- 同一组带参数的闭路在缩放前后给出基的条件等价。
系数环不限为域，特别包括模二系数和整数系数。 -/
theorem loop_basis_iff {ι : Type*} (R : Type*) [CommRing R] {b : ι → X}
    (p : ∀ i, Path (b i) (b i)) :
    (∃ B : Module.Basis ι R (H1 R (MetricScale X h)),
      ∀ i, B i = loopClass R (upPath h (p i))) ↔
    ∃ B : Module.Basis ι R (H1 R X), ∀ i, B i = loopClass R (p i) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.map (homology h R).symm, fun i => ?_⟩
    rw [Module.Basis.map_apply, hB, ← loopClass_up, LinearEquiv.symm_apply_apply]
  · rintro ⟨B, hB⟩
    refine ⟨B.map (homology h R), fun i => ?_⟩
    rw [Module.Basis.map_apply, hB, loopClass_up]

private theorem mean_mul {b : ℕ} (hb : 0 < b) {a : ℝ} (ha : 0 < a)
    (f : Fin b → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, a * f i) ^ ((b : ℝ)⁻¹) = a * (∏ i, f i) ^ ((b : ℝ)⁻¹) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.mul_rpow (pow_nonneg ha.le _) (Finset.prod_nonneg (fun i _ => hf i)),
    Real.pow_rpow_inv_natCast ha.le hb.ne']

theorem area_factor (b : ℕ) :
    Real.sqrt (surfaceArea (MetricScale X h) / b) = k * Real.sqrt (surfaceArea X / b) := by
  rw [surfaceArea_scale, mul_div_assoc, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq h.le]

/-- 短基目标在任意正常数缩放前后等价。
基、每条闭测地线及其长度都在同一个变换下传回。 -/
theorem short_basis_iff (R : Type) [CommRing R] {b : ℕ} (hb : 0 < b) (C : ℝ) :
    HasShortBasis R (MetricScale X h) b C ↔ HasShortBasis R X b C := by
  constructor
  · rintro ⟨γ, ⟨B, hB⟩, hlen⟩
    refine ⟨fun i => downGeodesic h (γ i), ⟨B.map (homology h R).symm, ?_⟩, ?_⟩
    · intro i
      rw [Module.Basis.map_apply, hB, loopClass_down]
      rfl
    · simp only [len_down]
      rw [mean_mul hb (inv_pos.mpr h) (fun i => (γ i).len) (fun i => (γ i).len_pos.le)]
      rw [area_factor] at hlen
      apply (mul_le_mul_of_nonneg_left hlen (inv_nonneg.mpr h.le)).trans
      rw [mul_left_comm C k, inv_mul_cancel_left₀ h.ne']
  · rintro ⟨γ, ⟨B, hB⟩, hlen⟩
    refine ⟨fun i => upGeodesic h (γ i), ⟨B.map (homology h R), ?_⟩, ?_⟩
    · intro i
      rw [Module.Basis.map_apply, hB, loopClass_up]
      rfl
    · simp only [len_up]
      rw [mean_mul hb h (fun i => (γ i).len) (fun i => (γ i).len_pos.le), area_factor,
        mul_left_comm C k]
      exact mul_le_mul_of_nonneg_left hlen h.le

end MetricScale

/-! ## 缩放后的黎曼张量和距离

图册保持不变，切空间内积乘以 k²。先验证新张量仍然光滑，再对所有 C¹
路径的速度积分取下确界，识别其诱导距离。这样可以在缩放后继续调用
原曲面上的光滑流形结论。
-/

namespace MetricScale

section Manifold

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] {k : ℝ} (h : 0 < k)
  [ChartedSpace Plane M]

instance instCharts : ChartedSpace Plane (MetricScale M h) := inferInstanceAs (ChartedSpace Plane M)
instance instManifold [IsManifold J ∞ M] : IsManifold J ∞ (MetricScale M h) :=
  inferInstanceAs (IsManifold J ∞ M)

variable [g : RiemannianBundle (fun x : M => TangentSpace J x)]

/-- 在原切丛上构造 k²g。新单位球包含在原范数半径 1/k 的球中。 -/
def tensor : RiemannianMetric (fun x : M => TangentSpace J x) where
  inner x := k^2 • g.g.inner x
  symm x v w := by
    change k^2 * g.g.inner x v w = k^2 * g.g.inner x w v
    rw [g.g.symm x v w]
  pos x v hv := mul_pos (pow_pos h _) (g.g.pos x v hv)
  continuousAt x := continuousAt_const.mul (g.g.continuousAt x)
  isVonNBounded x := by
    apply (NormedSpace.isVonNBounded_ball ℝ (TangentSpace J x) k⁻¹).subset
    intro v hv
    change k^2 * g.g.inner x v v < 1 at hv
    have he : g.g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [he, ← mul_pow] at hv
    rw [mem_ball, dist_zero_right, ← one_div, lt_div_iff₀ h, mul_comm]
    nlinarith

instance instTensor : RiemannianBundle (fun x : MetricScale M h => TangentSpace J x) :=
  ⟨tensor (M := M) h⟩

theorem inner_up (x : M) (v w : TangentSpace J x) :
    inner ℝ (show TangentSpace J (up h x) from v)
      (show TangentSpace J (up h x) from w) = k^2 * inner ℝ v w := rfl

theorem norm_up (x : M) (v : TangentSpace J x) :
    ‖(show TangentSpace J (up h x) from v)‖ = k * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_up,
    real_inner_self_eq_norm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le,
    Real.sqrt_sq (norm_nonneg _)]

theorem enorm_up (x : M) (v : TangentSpace J x) :
    ‖(show TangentSpace J (up h x) from v)‖ₑ = ENNReal.ofReal k * ‖v‖ₑ := by
  rw [← ofReal_norm, norm_up, ENNReal.ofReal_mul h.le, ofReal_norm]

section TensorSmooth

variable {B : Type*} [TopologicalSpace B] [ChartedSpace Plane B] {E : B → Type*}
    [TopologicalSpace (TotalSpace Plane E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsTopologicalAddGroup (E b)]
    [∀ b, ContinuousConstSMul ℝ (E b)] [FiberBundle Plane E] [VectorBundle ℝ Plane E]

/-- 用丛截面表达光滑性，避免在同一条等式里同时选取新旧两个范数。 -/
private def SmoothForm (q : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ) : Prop :=
  ContMDiff J ((J).prod 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
    (fun b ↦ TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) b (q b))

private theorem smooth_old [g : RiemannianBundle E]
    [smooth : IsContMDiffRiemannianBundle J ∞ Plane E] : SmoothForm g.g.inner := by
  obtain ⟨q, hs, he⟩ := smooth.exists_contMDiff
  have heq : g.g.inner = q := by
    funext x
    ext v w
    exact he x v w
  rw [heq]
  exact hs

private theorem smooth_new [g : RiemannianBundle E]
    (hs : SmoothForm g.g.inner) : IsContMDiffRiemannianBundle J ∞ Plane E :=
  ⟨g.g.inner, hs, fun _ _ _ => rfl⟩

omit [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)] in
private theorem smooth_mul {q : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ} (a : ℝ)
    (hs : SmoothForm q) : SmoothForm (a • q) := by
  unfold SmoothForm at hs ⊢
  exact hs.const_smul_section

end TensorSmooth

instance instSmoothTensor [IsManifold J ∞ M]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)] :
    IsContMDiffRiemannianBundle J ∞ Plane (fun x : MetricScale M h => TangentSpace J x) :=
  smooth_new (smooth_mul (k^2) (smooth_old (E := fun x : M => TangentSpace J x)))

/-- 缩放后的光滑路径速度积分按同一比例变化。 -/
theorem pathELength_up (γ : ℝ → M) (a b : ℝ) :
    pathELength J (up h ∘ γ) a b = ENNReal.ofReal k * pathELength J γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  exact enorm_up h (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t 1)

/-- 新范数的速度积分取下确界后等于 k 倍原黎曼距离，允许两点不连通。 -/
theorem riemannianEDist_up (x y : M) :
    riemannianEDist J (up h x) (up h y) = ENNReal.ofReal k * riemannianEDist J x y := by
  have hk : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr h).ne'
  rw [riemannianEDist_def, riemannianEDist_def,
    ENNReal.mul_iInf_of_ne hk ENNReal.ofReal_ne_top]
  apply iInf_congr
  intro p
  rw [ENNReal.mul_iInf_of_ne hk ENNReal.ofReal_ne_top]
  apply iInf_congr
  intro _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  exact enorm_up (M := M) h (down h (p t)) (mfderiv (𝓡∂ 1) J (downPath h p) t 1)

instance instRiemannian [r : IsRiemannianManifold J M] :
    IsRiemannianManifold J (MetricScale M h) where
  out x y := by
    rw [← up_down h x, ← up_down h y, edist_up, riemannianEDist_up, r.out]

end Manifold
end MetricScale

/-! ## 将原面积 B 调至秩 b，再把证书送回原曲面 -/

section Normalization

open Singular

variable {X : Type*} [MetricSpace X] {b : ℕ}

theorem normalization_pos (ha : 0 < surfaceArea X) (hb : 0 < b) :
    0 < Real.sqrt ((b : ℝ) / surfaceArea X) := by positivity

/-- 距离乘以 √(b/B)，面积变为 b。 -/
abbrev Normalized (X : Type*) [MetricSpace X] {b : ℕ} (ha : 0 < surfaceArea X)
    (hb : 0 < b) := MetricScale X (normalization_pos ha hb)

theorem normalized_area (ha : 0 < surfaceArea X) (hb : 0 < b) :
    surfaceArea (Normalized X ha hb) = (b : ℝ) := by
  rw [MetricScale.surfaceArea_scale, Real.sq_sqrt (by positivity),
    div_mul_cancel₀ _ ha.ne']

theorem normalized_length (ha : 0 < surfaceArea X) (hb : 0 < b)
    {x y : X} (p : Path x y) :
    (MetricScale.upPath (normalization_pos ha hb) p).length =
      ENNReal.ofReal (Real.sqrt ((b : ℝ) / surfaceArea X)) * p.length :=
  MetricScale.length_up _ _

theorem denormalized_length (ha : 0 < surfaceArea X) (hb : 0 < b)
    {u v : Normalized X ha hb} (p : Path u v) :
    (MetricScale.downPath (normalization_pos ha hb) p).length =
      ENNReal.ofReal (Real.sqrt (surfaceArea X / b)) * p.length := by
  rw [MetricScale.length_down, ← Real.sqrt_inv, inv_div]

theorem denormalized_len (ha : 0 < surfaceArea X) (hb : 0 < b)
    (γ : ClosedGeodesic (Normalized X ha hb)) :
    (MetricScale.downGeodesic (normalization_pos ha hb) γ).len =
      Real.sqrt (surfaceArea X / b) * γ.len := by
  rw [MetricScale.len_down, ← Real.sqrt_inv, inv_div]

/-- 因归一化后的面积恰好等于 b，归一化一侧的几何平均上界只剩 C。
此等价直接作用于同一组闭测地线的基与长度证明。 -/
theorem short_basis_normalized_iff (R : Type) [CommRing R] (ha : 0 < surfaceArea X)
    (hb : 0 < b) (C : ℝ) :
    HasShortBasis R X b C ↔
      ∃ γ : Fin b → ClosedGeodesic (Normalized X ha hb),
        (∃ B : Module.Basis (Fin b) R (H1 R (Normalized X ha hb)),
          ∀ i, B i = loopClass R (γ i).path) ∧
        (∏ i, (γ i).len) ^ ((b : ℝ)⁻¹) ≤ C := by
  rw [← MetricScale.short_basis_iff (X := X) (normalization_pos ha hb) R hb C]
  unfold HasShortBasis
  have hb' : (b : ℝ) ≠ 0 := by positivity
  rw [normalized_area ha hb, div_self hb', Real.sqrt_one, mul_one]

end Normalization

open Singular in
/-- 原命题与面积恰等于第一模二 Betti 数的版本等价。
归一化时用光滑张量 k²g，由其速度积分计算的距离正好是 k 倍原距离。 -/
theorem surfaceClaim_iff_normalized :
    SurfaceClaim ↔
    ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
        (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
      [IsRiemannianManifold 𝓘(ℝ, Plane) M],
      0 < modTwoRank M → surfaceArea M = (modTwoRank M : ℝ) →
      ∃ γ : Fin (modTwoRank M) → ClosedGeodesic M,
        (∃ B : Module.Basis (Fin (modTwoRank M)) F₂ (H1 F₂ M),
          ∀ i, B i = loopClass F₂ (γ i).path) ∧
        (∏ i, (γ i).len) ^ ((modTwoRank M : ℝ)⁻¹) ≤ 64 * L (modTwoRank M) := by
  constructor
  · intro hc M _ _ _ _ _ _ _ _ hb ha
    obtain ⟨γ, hB, hl⟩ := hc M hb
    have hn : (modTwoRank M : ℝ) ≠ 0 := by positivity
    rw [ha, div_self hn, Real.sqrt_one, mul_one] at hl
    exact ⟨γ, hB, hl⟩
  · intro hn M _ _ _ _ _ _ _ _ hb
    have ha : 0 < surfaceArea M := surfaceArea_pos
    apply (short_basis_normalized_iff F₂ ha hb _).mpr
    exact hn (Normalized M ha hb) hb (normalized_area ha hb)

end BKP
