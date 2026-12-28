module

public import BKP.CoareaIso
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# 二维 Hausdorff 测度的欧氏归一化常数

等直径不等式给出一边。另一边对开集用任意小的互不相交闭圆盘
作几乎处处覆盖，去掉各尺度的例外零集后，直接对全体剩余点
使用 Hausdorff 测度的覆盖上界。由此算出平面上的 Haar 比是 π/4，
再代回任意度量空间上的二维欧氏归一化定义。
-/

@[expose] public noncomputable section

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace BKP.Coarea

namespace Calibration

def c : ℝ≥0∞ := ENNReal.ofReal (Real.pi / 4)

theorem c_ne : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi / 4)).ne'

theorem c_fin : c ≠ ∞ := ENNReal.ofReal_ne_top

theorem volume_le (U : Set Flat) : volume U ≤ μH[2] U * c := by
  have h : c⁻¹ • (volume : Measure Flat) ≤ μH[2] := by
    apply Measure.le_hausdorffMeasure 2 _ 1 one_pos
    intro s _
    change c⁻¹ * volume s ≤ _
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff c_ne c_fin, ENNReal.rpow_two, mul_comm]
    exact planar_isodiametric s
  have hi := Measure.le_iff'.mp h U
  change c⁻¹ * volume U ≤ _ at hi
  rwa [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff c_ne c_fin] at hi

/-- 闭圆盘的覆盖代价以其体积为上界。 -/
theorem disk_cost (x : Flat) (r : ℝ) (hr : 0 < r) :
    ediam (closedBall x r) ^ (2 : ℝ) * c ≤ volume (closedBall x r) := by
  rw [ENNReal.rpow_two, EuclideanSpace.volume_closedBall_fin_two]
  refine le_trans (mul_le_mul_left (pow_le_pow_left₀ (by positivity)
    (ediam_closedBall_le (x := x) (r := r)) 2) c) ?_
  unfold c
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- 每个开集均有一族半径小于指定值的两两不交内接闭圆盘，
可数并集覆盖几乎所有点。这里的零测直接相对于二维 Hausdorff 测度。 -/
theorem disks {U : Set Flat} (hu : IsOpen U) (R : ℝ) (hR : 0 < R) :
    ∃ (t : Set Flat) (r : Flat → ℝ), t.Countable ∧
      (∀ x ∈ t, closedBall x (r x) ⊆ U ∧ r x ∈ Ioo 0 R) ∧
      μH[2] (U \ ⋃ x : t, closedBall (x : Flat) (r x)) = 0 ∧
      t.PairwiseDisjoint (fun x ↦ closedBall x (r x)) := by
  let f := fun x : Flat ↦ {ρ : ℝ | closedBall x ρ ⊆ U}
  have hf : ∀ x ∈ U, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨a, ha, hi⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
    obtain ⟨d, hd, hb⟩ := exists_between (lt_min ha hδ)
    exact ⟨d, (closedBall_subset_closedBall (hb.trans_le (min_le_left _ _)).le).trans hi,
      hd, hb.trans_le (min_le_right _ _)⟩
  obtain ⟨t,r,ht,_,hi,hn,hd⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae
    μH[(2 : ℕ)] f U hf (fun _ ↦ R) (fun _ _ ↦ hR)
  refine ⟨t,r,ht,hi,?_,hd⟩
  rw [Nat.cast_two, Set.biUnion_eq_iUnion] at hn
  exact hn

/-- 对开集取一列尺度，所有尺度共同覆盖的部分仍为满测。 -/
theorem cost_le {U : Set Flat} (hu : IsOpen U) : μH[2] U * c ≤ volume U := by
  let R (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < R n := by unfold R; positivity
  choose t r ht hi hn hd using fun n ↦ disks hu (R n) (hr n)
  let B (n : ℕ) (x : t n) := closedBall (x : Flat) (r n x)
  let W := ⋂ n : ℕ, ⋃ x : t n, B n x
  have hnull : μH[2] (U \ W) = 0 := by
    rw [show W = ⋂ n : ℕ, ⋃ x : t n, B n x from rfl, sdiff_iInter]
    exact measure_iUnion_null hn
  let _ : ∀ n, Countable (t n) := fun n ↦ (ht n).to_subtype
  let ε (n : ℕ) := 2 * ENNReal.ofReal (R n)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have he : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ε, Function.comp_def, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      (ENNReal.continuous_ofReal.tendsto _).comp (he.const_mul 2)
  have hsmall (n : ℕ) (x : t n) : ediam (B n x) ≤ ε n :=
    ediam_closedBall_le.trans (by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hi n _ x.property).2.2.le) 2)
  have hcover (n : ℕ) : U \ (U \ W) ⊆ ⋃ x : t n, B n x := by
    intro x hx
    have hxw : x ∈ W := by by_contra h; exact hx.2 ⟨hx.1, h⟩
    exact Set.mem_iInter.mp hxw n
  have hcost (n : ℕ) : (∑' x : t n, ediam (B n x) ^ (2 : ℝ)) ≤ volume U / c := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl c_ne) (Or.inl c_fin), ← ENNReal.tsum_mul_right]
    have hd' : Pairwise (fun x y : t n ↦ Disjoint (B n x) (B n y)) :=
      fun x y hxy ↦ hd n x.property y.property (fun he ↦ hxy (Subtype.ext he))
    calc
      _ ≤ ∑' x : t n, volume (B n x) :=
        tsum_le_tsum fun x ↦ disk_cost _ _ (hi n _ x.property).2.1
      _ = volume (⋃ x : t n, B n x) :=
        (measure_iUnion hd' (fun _ ↦ measurableSet_closedBall)).symm
      _ ≤ volume U := measure_mono (Set.iUnion_subset (fun x ↦ (hi n _ x.property).1))
  rw [← ENNReal.le_div_iff_mul_le (Or.inl c_ne) (Or.inl c_fin), ← measure_sdiff_null hnull]
  exact (Measure.hausdorffMeasure_le_liminf_tsum 2 _ ε hε B
    (Eventually.of_forall hsmall) (Eventually.of_forall hcover)).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hcost).frequently)

end Calibration

/-- 平面归一化常数的显式值。 -/
theorem planeScale_eq : (planeScale : ℝ≥0∞) = ENNReal.ofReal (Real.pi / 4) := by
  let U := ball (0 : Flat) 1
  have hν : volume U = μH[2] U * Calibration.c :=
    le_antisymm (Calibration.volume_le _) (Calibration.cost_le isOpen_ball)
  have hκ : volume U = (planeScale : ℝ≥0∞) * μH[2] U := by
    rw [← calibrated_area, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hn : μH[2] U ≠ 0 := by
    simpa only [Nat.cast_two] using (measure_ball_pos μH[(2 : ℕ)] (0 : Flat) one_pos).ne'
  have hf : μH[2] U ≠ ∞ := by
    have h : μH[(2 : ℕ)] (ball (0 : Flat) 1) < ∞ := measure_ball_lt_top
    simpa only [Nat.cast_two] using h.ne
  rw [mul_comm] at hν
  exact le_antisymm ((ENNReal.mul_le_mul_iff_left hn hf).mp (hκ.symm.trans hν).le)
    ((ENNReal.mul_le_mul_iff_left hn hf).mp (hν.symm.trans hκ).le)

/-- 任意度量空间上按欧氏体积标定的二维测度与直径定义的测度之比。 -/
theorem area_eq_pi_div_four {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : Set X) : μHE[2] s = ENNReal.ofReal (Real.pi / 4) * μH[2] s := by
  rw [calibrated_area, planeScale_eq]

theorem area_toReal {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : Set X) : (μHE[2] s).toReal = Real.pi / 4 * (μH[2] s).toReal := by
  rw [area_eq_pi_div_four, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end BKP.Coarea
