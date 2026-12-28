module

public import BKP.Thick

/-!
# 从归一尺度的坐标条件得到原猜想的一个特例

这里不预设任何圈基、切开数据、相交形式或共面积分解。每一点都有一个
覆盖半径 1/2 球的凸坐标图。只在更小的半径 1/8 球上控制双向伸缩。
在这个附加假设下，用小方块代替正文引理 8 的切片证明，引理 9 以后的
图论、同调和同类缩短步骤与正文一致。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter unitInterval Singular Module Manifold Bundle
open scoped ENNReal Topology Bundle ContDiff NNReal
variable {X : Type*} [MetricSpace X]

/-- 坐标原点对应给定的点。只需正向控制小球、反向控制坐标圆盘。
大球只要求包含在这张目标凸的图中。 -/
structure ControlledChart (x : X) where
  e : OpenPartialHomeomorph X Plane
  center : e x = 0
  includeBall : ball x (1/2) ⊆ e.source
  convex : Convex ℝ e.target
  includeDisk : ball (0 : Plane) (1/8) ⊆ e.target
  forward : LipschitzOnWith (21/20) e (ball x (1/8))
  backward : LipschitzOnWith (21/20) e.symm (ball (0 : Plane) (1/8))

namespace ControlledChart
variable {x : X}

theorem systole (charts : ∀ x : X, Nonempty (ControlledChart x)) :
    UnitSystole X := by
  intro a p hp
  obtain ⟨c⟩ := charts a
  apply vanish_in_chart F₂ c.e c.convex (Subset.refl _) p
  intro t
  have hf : p.length ≠ ⊤ := (hp.trans ENNReal.one_lt_top).ne
  have ht := twice_dist_loop p hf t 0
  rw [p.source] at ht
  have hlt := (ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top).mpr hp
  rw [ENNReal.toReal_one] at hlt
  have h := c.includeBall (show p t ∈ ball a (1/2) from mem_ball.mpr (by linarith))
  exact ⟨h, c.e.map_source h⟩

/-- 内接小方块用坐标的最大范数度量。二维直径平方 Hausdorff 测度在这个
空间恰是两个实坐标的乘积测度。 -/
def square : Set (Fin 2 → ℝ) :=
  Set.Icc (fun _ => -(1/12)) (fun _ => 1/12)

theorem square_area : (μH[2] square).toReal = 1/36 := by
  have hp : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin 2))
  have h : (fun _ : Fin 2 => -(1/12 : ℝ)) ≤ fun _ => 1/12 := by
    intro i
    norm_num
  rw [hp, square, Real.volume_Icc_pi_toReal h]
  norm_num

lemma square_norm {v : Fin 2 → ℝ} (hv : v ∈ square) :
    ‖(WithLp.toLp 2 v : Plane)‖ < 5/42 := by
  have hx (i : Fin 2) : (v i)^2 ≤ (1/12:ℝ)^2 := by
    have hm : -(1/12 : ℝ) ≤ v i := hv.1 i
    have hp : v i ≤ 1/12 := hv.2 i
    nlinarith
  have hs : ‖(WithLp.toLp 2 v : Plane)‖^2 ≤ 1/72 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hx 0, hx 1]
  nlinarith

def coords (c : ControlledChart x) : X → (Fin 2 → ℝ) := fun y => (c.e y).ofLp

theorem lip (c : ControlledChart x) :
    LipschitzOnWith (21/20) c.coords (ball x (1/8)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  exact (PiLp.dist_apply_le (c.e y) (c.e z) i).trans (c.forward.dist_le_mul y hy z hz)

theorem covers (c : ControlledChart x) :
    square ⊆ c.coords '' ball x (1/8) := by
  intro v hv
  let z : Plane := WithLp.toLp 2 v
  have hn : ‖z‖ < 5/42 := square_norm hv
  have hz : z ∈ ball (0:Plane) (1/8) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hzero : c.e.symm 0 = x := by
    rw [← c.center]
    exact c.e.left_inv (c.includeBall (mem_ball_self (by norm_num)))
  refine ⟨c.e.symm z, ?_, ?_⟩
  · have h0 := c.backward.dist_le_mul z hz 0 (mem_ball_self (by norm_num))
    rw [hzero, dist_zero_right] at h0
    norm_num at h0
    exact mem_ball.mpr (by linarith)
  · unfold coords
    rw [c.e.right_inv (c.includeDisk hz)]

variable [MeasurableSpace X] [BorelSpace X]

/-- 最大范数小方块给出 1/36。再除以 (21/20)²，乘 π/4，可取 1/53。 -/
theorem area (c : ControlledChart x) (hfin : (μH[2] (univ : Set X)) < ⊤) :
    1/53 ≤ (areaMeasure X).real (ball x (1/8)) := by
  have h := (measure_mono (μ := μH[2]) c.covers).trans
    (c.lip.hausdorffMeasure_image_le (d := 2) (by norm_num))
  have h0 : (μH[2] (ball x (1/8))) < ⊤ :=
    (measure_mono (subset_univ _)).trans_lt hfin
  have hf : (↑(21/20 : ℝ≥0) : ℝ≥0∞) ^ (2:ℝ) < ⊤ := by
    finiteness
  have hr := ENNReal.toReal_mono (ENNReal.mul_lt_top hf h0).ne h
  rw [square_area, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at hr
  norm_num at hr
  rw [areaMeasure_real]
  nlinarith [Real.pi_gt_three, ENNReal.toReal_nonneg (a := μH[2] (ball x (1/8)))]

end ControlledChart

section Application

variable [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]
  [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
    (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

theorem normalized_chart_sum (hb : 0 < modTwoRank X)
    (ha : surfaceArea X = (modTwoRank X : ℝ))
    (charts : ∀ x : X, Nonempty (ControlledChart x)) :
    LoopBasisWithin X (modTwoRank X)
      (54 * L (modTwoRank X) * modTwoRank X) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have : IsFiniteMeasure (areaMeasure X) := areaMeasure_finite
  have h := thick_from_balls (areaMeasure X) riemannian_intrinsic
    (ControlledChart.systole charts) hb (d := 53) (by norm_num)
    (fun x => (charts x).some.area finite_area)
  rw [areaMeasure_univ, ha] at h
  convert h using 1
  ring

/-- 原曲面结论，以归一化尺度上的定量坐标条件为附加假设。
在这一类曲面上，结论中的常数可以取 54。 -/
theorem short_basis_of_charts (hb : 0 < modTwoRank X)
    (charts : ∀ x : Normalized X surfaceArea_pos hb, Nonempty (ControlledChart x)) :
    HasShortBasis F₂ X (modTwoRank X) (54 * L (modTwoRank X)) := by
  have ha : 0 < surfaceArea X := surfaceArea_pos
  apply (short_basis_normalized_iff F₂ ha hb _).mpr
  have h := normalized_chart_sum (X := Normalized X ha hb) hb (normalized_area ha hb) charts
  have hl := L_pos hb
  obtain ⟨B,γ,hγ,hs⟩ := h.geodesics riemannian_intrinsic (by
    change 0 ≤ 54 * L (modTwoRank X) * modTwoRank X
    positivity)
  exact ⟨γ, ⟨B,hγ⟩, bound_from_sum hb (fun i => (γ i).len)
    (fun i => (γ i).len_pos.le) hs⟩

end Application

end BKP
