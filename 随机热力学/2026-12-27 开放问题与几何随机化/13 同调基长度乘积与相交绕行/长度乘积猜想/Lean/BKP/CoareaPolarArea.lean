module

public import BKP.CoareaPolarIntegral
public import BKP.CoareaGradient

/-!
# 从半球度量的逐向量上界得到平滑封帽面积上界

这里的面积为原稿中归一化的二维 Hausdorff 测度。先对任意图中 Borel 子集
证明加权坐标公式，再对封帽应用正定二阶矩阵的行列式估计。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle
open scoped Real ENNReal Topology ContDiff Bundle Classical

namespace BKP.Coarea

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 不需要参数图的任意域外取值可测，也不要求权为连续函数。 -/
theorem Patch.surface_integral (C : Patch M) {s : Set Point} (hm : MeasurableSet s)
    (hs : s ⊆ C.e.source) {w : M → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y in C.e '' s, w y ∂μHE[2]) =
      ∫⁻ p in s, ENNReal.ofReal (Real.sqrt (C.form p).det) * w (C.e p) ∂plane := by
  let f := fun x ↦ (C.e.symm x).1
  have ha : C.Adapted f := by
    intro p hp
    exact congrArg Prod.fst (C.e.left_inv hp)
  let A := C.toCoordinates ha
  have hv : C.e '' s ⊆ C.e.target :=
    image_subset_iff.mpr (fun _ h ↦ C.e.map_source (hs h))
  have he : EqOn A.ψ C.e s := fun _ h ↦ C.extend_eq (hs h)
  have hi : MeasurableSet (C.e '' s) := by
    rw [← he.image_eq]
    exact hm.image_of_measurable_injOn A.measurable (A.injective.mono hs)
  have hm' := hw.indicator hi
  erw [← Measure.restrict_restrict_of_subset hv, ← lintegral_indicator hi, A.area,
    lintegral_map hm' A.measurable,
    lintegral_withDensity_eq_lintegral_mul plane A.T.area_meas (hm'.comp A.measurable),
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro p
  change (C.e.source.indicator (fun z ↦ ENNReal.ofReal (Real.sqrt (C.form z).det)) p) *
    ((C.e '' s).indicator w (C.extend p)) = _
  by_cases hp : p ∈ s
  · rw [indicator_of_mem (hs hp), C.extend_eq (hs hp), indicator_of_mem (mem_image_of_mem _ hp),
      indicator_of_mem hp]
  rw [indicator_of_notMem hp]
  by_cases hu : p ∈ C.e.source
  · have hn : C.e p ∉ C.e '' s := by
      rintro ⟨z,hz,he'⟩
      exact hp ((C.e.injOn (hs hz) hu he') ▸ hz)
    rw [C.extend_eq hu, indicator_of_notMem hn, mul_zero]
  rw [indicator_of_notMem hu, zero_mul]

namespace Polar

/-- 正定矩阵受 h 倍欧氏形式上界控制时，面积密度至多 h。 -/
theorem area_density_le {G : Form} {h : ℝ} (hg : G.positive)
    (hu : ∀ v : Point, G.square v.1 v.2 ≤ h * sq v) : Real.sqrt G.det ≤ h := by
  have ha : G.aa ≤ h := by simpa [Form.square, sq] using hu (1,0)
  have hz : G.zz ≤ h := by simpa [Form.square, sq] using hu (0,1)
  have hp := (Form.zz_pos hg).le
  have hh := hp.trans hz
  apply Real.sqrt_le_iff.mpr
  exact ⟨hh, (sub_le_self _ (sq_nonneg (G.az))).trans
    ((mul_le_mul ha hz hp hh).trans_eq (pow_two h).symm)⟩

variable {C : Patch M} {R k : ℝ}

def Upper (C : Patch M) (R k : ℝ) : Prop :=
  ∀ p ∈ closedDisk 1, ∀ v : Point,
    (C.form p).square v.1 v.2 ≤ (k * factor R (rad p) ^ 2) * sq v

/-- 逐向量上界推到任意径向权。借助非负积分，该引理不假设权事先可积。 -/
theorem Upper.integral (h : Upper C R k) (hk : 0 ≤ k) (hc : Inside C 1)
    {w : M → ℝ≥0∞} (hw : Measurable w) {f : ℝ → ℝ}
    (he : ∀ p ∈ closedDisk 1, w (C.e p) = ENNReal.ofReal (f (rad p))) :
    (∫⁻ y in C.e '' closedDisk 1, w y ∂μHE[2]) ≤ ENNReal.ofReal k *
      (∫⁻ p in closedDisk 1, ENNReal.ofReal (factor R (rad p) ^ 2 * f (rad p)) ∂plane) := by
  rw [C.surface_integral (closed_disk _).measurableSet hc.sub hw,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (closed_disk _).measurableSet
  intro p hp
  rw [he p hp, ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul hk]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (area_density_le (C.positive (hc.sub hp)) (h p hp))) _

theorem Upper.total (h : Upper C R k) (hk : 0 ≤ k) (hc : Inside C 1) :
    μHE[2] (C.e '' closedDisk 1) ≤ ENNReal.ofReal (k * ((2 * π * R) ^ 2 / (2 * π))) := by
  have ht := h.integral hk hc (w := fun _ ↦ 1) measurable_const
    (f := fun _ ↦ 1) (fun _ _ ↦ ENNReal.ofReal_one.symm)
  simp only [setLIntegral_const, one_mul, mul_one, hemisphere] at ht
  rwa [ENNReal.ofReal_mul hk]

theorem Upper.weighted (h : Upper C R k) (hk : 0 ≤ k) (hc : Inside C 1)
    {w : M → ℝ≥0∞} (hw : Measurable w)
    (he : ∀ p ∈ closedDisk 1, w (C.e p) = ENNReal.ofReal (weight (rad p))) :
    (∫⁻ y in C.e '' closedDisk 1, w y ∂μHE[2]) ≤
      ENNReal.ofReal (k * ((2 * π * R) ^ 2 / 4)) := by
  rw [ENNReal.ofReal_mul hk, ← weighted_hemisphere]
  exact h.integral hk hc hw he

end Polar
end BKP.Coarea
