module

public import BKP.CoareaDensity
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# 冻结二维度量后的精确标定

参数域用普通的乘积可测空间，距离计算在欧氏平面中进行。
在每个点固定度量矩阵，构造将它化为欧氏内积的线性映射。
面积缩放来自线性换元定理，竖直切片的缩放来自实直线的长度测度。
二维测度采用 Mathlib 的欧氏归一化，常数以平面 Haar 测度的比给出。
-/

@[expose] public noncomputable section

open Set MeasureTheory MeasureTheory.Measure WithLp
open scoped NNReal ENNReal Pointwise

namespace BKP.Coarea

abbrev Flat := EuclideanSpace ℝ (Fin 2)

/-- 使欧氏平面上的二维 Hausdorff 测度等于平面体积的归一化系数。 -/
def planeScale : ℝ≥0 := addHaarScalarFactor (volume : Measure Flat) μH[(2 : ℕ)]

theorem planeScale_pos : 0 < planeScale :=
  pos_of_ne_zero (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)

theorem calibrated_area {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : Set X) : (μHE[2] : Measure X) s = (planeScale : ℝ≥0∞) * μH[2] s := by
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply]
  change (planeScale : ℝ≥0∞) * μH[((2 : ℕ) : ℝ)] s = _
  rw [Nat.cast_two]

theorem calibrated_length (c : ℝ) (hc : 0 ≤ c) (s : Set ℝ) :
    μH[1] ((fun z : ℝ ↦ c * z) '' s) = ENNReal.ofReal c * volume s := by
  rw [hausdorffMeasure_real]
  change volume (c • s) = _
  rw [Measure.addHaar_smul_of_nonneg volume hc, Module.finrank_self, pow_one]

namespace Form

def matrix (G : Form) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt G.det / Real.sqrt G.zz, 0; G.az / Real.sqrt G.zz, Real.sqrt G.zz]

def frame (G : Form) (p : Point) : Flat :=
  toLp 2 (G.matrix.mulVecLin ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm p))

variable {G : Form}

theorem det_matrix (hG : G.positive) : G.matrix.det = Real.sqrt G.det := by
  have hc : 0 < Real.sqrt G.zz := Real.sqrt_pos.2 (zz_pos hG)
  simp [matrix, Matrix.det_fin_two, div_mul_cancel₀ _ hc.ne']

theorem frame_zero (G : Form) (p : Point) :
    (G.frame p).ofLp 0 = Real.sqrt G.det / Real.sqrt G.zz * p.1 := by
  simp [frame, matrix]
  ring

theorem frame_one (G : Form) (p : Point) :
    (G.frame p).ofLp 1 = G.az / Real.sqrt G.zz * p.1 + Real.sqrt G.zz * p.2 := by
  simp [frame, matrix]
  ring

theorem frame_dist_sq (hG : G.positive) (p q : Point) :
    dist (G.frame p) (G.frame q) ^ 2 = G.square (p.1 - q.1) (p.2 - q.2) := by
  have hc : 0 < Real.sqrt G.zz := Real.sqrt_pos.2 (zz_pos hG)
  have h₁ : (Real.sqrt G.det / Real.sqrt G.zz) ^ 2 +
      (G.az / Real.sqrt G.zz) ^ 2 = G.aa := by
    rw [div_pow, div_pow, Real.sq_sqrt (det_pos hG).le,
      Real.sq_sqrt (zz_pos hG).le, ← add_div, div_eq_iff (zz_pos hG).ne']
    simp [det]
  have h₂ := div_mul_cancel₀ G.az hc.ne'
  have h₃ := Real.sq_sqrt (zz_pos hG).le
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [ofLp_sub, Pi.sub_apply, frame_zero, frame_one]
  generalize p.1 = a; generalize p.2 = b; generalize q.1 = c; generalize q.2 = d
  calc
    _ = ((Real.sqrt G.det / Real.sqrt G.zz) ^ 2 + (G.az / Real.sqrt G.zz) ^ 2) *
          (a - c) ^ 2 + 2 * (G.az / Real.sqrt G.zz * Real.sqrt G.zz) *
          (a - c) * (b - d) + (Real.sqrt G.zz) ^ 2 * (b - d) ^ 2 := by ring
    _ = _ := by rw [h₁, h₂, h₃]; rfl

theorem frame_dist (hG : G.positive) (p q : Point) :
    dist (G.frame p) (G.frame q) = Real.sqrt (G.square (p.1 - q.1) (p.2 - q.2)) := by
  rw [← frame_dist_sq hG, Real.sqrt_sq dist_nonneg]

theorem vertical_dist (hG : G.positive) (a z w : ℝ) :
    dist (G.frame (a,z)) (G.frame (a,w)) =
      dist (Real.sqrt G.zz * z) (Real.sqrt G.zz * w) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [frame_dist_sq hG, Real.dist_eq, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt (zz_pos hG).le]
  simp [square]

/-- 这里先在真正的 ℓ² 平面使用欧氏归一化，再通过体积保持的可测等价
回到乘积坐标，所以无需把 ℓ∞ 的距离当作欧氏距离。 -/
theorem frame_area (hG : G.positive) (s : Set Point) :
    (planeScale : ℝ≥0∞) * μH[2] (G.frame '' s) = ENNReal.ofReal (Real.sqrt G.det) * plane s := by
  rw [← calibrated_area, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  let e := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  have he : (volume : Measure (Fin 2 → ℝ)) (e.symm '' s) = plane s := by
    have hs : e.symm '' s = e ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · exact fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩
    rw [hs, (volume_preserving_piFinTwo (fun _ ↦ ℝ)).measure_preimage_emb
      e.measurableEmbedding]
    rfl
  have hp (t : Set (Fin 2 → ℝ)) : (volume : Measure Flat) (toLp 2 '' t) = volume t := by
    have ht : toLp 2 '' t = (@ofLp 2 (Fin 2 → ℝ)) ⁻¹' t := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · exact fun hy ↦ ⟨ofLp y, hy, rfl⟩
    rw [ht, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_emb
      (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding]
  change volume ((toLp 2 ∘ (G.matrix.mulVecLin ∘ e.symm)) '' s) = _
  rw [image_comp, image_comp, hp, Measure.addHaar_image_linearMap,
    Matrix.det_mulVecLin, det_matrix hG, abs_of_nonneg (Real.sqrt_nonneg _), he]

end Form
end BKP.Coarea
