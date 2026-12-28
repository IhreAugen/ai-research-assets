module

public import BKP.CoareaTensor
public import BKP.Target
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# 用路径长度把切向量比较提升为点对距离比较

上界沿坐标线段逐点比较速度。下界先对任意留在大邻域中的光滑曲线比较，
再在小球中选取一条近最短路。近最短性同时保证该路始终留在大球中，
因此允许曲面距离由全曲面上所有路径定义。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

set_option backward.isDefEq.respectTransparency false in
/-- 任意凸坐标片上的上界。比较器 A 不必是坐标域本来的范数。 -/
theorem segment_bound (ψ : Point → M) (A : Point →L[ℝ] Plane) {V W : Set Point}
    (ho : IsOpen V) (hψ : ContMDiffOn P J 1 ψ V) (hw : Convex ℝ W) (hs : W ⊆ V)
    {r : ℝ≥0} (hb : ∀ q ∈ W, ∀ w : Point, ‖mfderiv P J ψ q w‖ ≤ (r : ℝ) * ‖A w‖)
    {u v : Point} (hu : u ∈ W) (hv : v ∈ W) :
    dist (ψ u) (ψ v) ≤ (r : ℝ) * dist (A u) (A v) := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := ψ ∘ η
  have hη : MapsTo η (Icc 0 1) W := by
    change Icc 0 1 ⊆ ⇑η ⁻¹' W
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact hw.segment_subset hu hv
  have hη' : ContMDiffOn L₁ P 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγ : ContMDiffOn L₁ J 1 γ (Icc 0 1) := hψ.comp hη' (fun _ ht ↦ hs (hη ht))
  have he : riemannianEDist J (ψ u) (ψ v) ≤ pathELength J γ 0 1 := by
    apply riemannianEDist_le_pathELength hγ _ _ zero_le_one <;>
      simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  rw [← edist_le_ofReal (by positivity), IsRiemannianManifold.out («I» := J)]
  apply he.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hi : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderivWithin L₁ J γ (Icc 0 1) t 1‖ₑ ≤
      ENNReal.ofReal ((r : ℝ) * dist (A u) (A v)) := by
    intro t ht
    have hm := (hψ.contMDiffAt (ho.mem_nhds (hs (hη ht)))).mdifferentiableAt one_ne_zero
    have hcomp : mfderivWithin L₁ J γ (Icc 0 1) t =
        (mfderiv P J ψ (η t)) ∘L (mfderivWithin L₁ P η (Icc 0 1) t) := by
      apply mfderiv_comp_mfderivWithin t hm (hη'.mdifferentiableOn one_ne_zero t ht)
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
    have hd : mfderivWithin L₁ P η (Icc 0 1) t 1 = (v - u : Point) := by
      rw [mfderivWithin_eq_fderivWithin]
      change fderivWithin ℝ η (Icc 0 1) t 1 = _
      rw [fderivWithin_derivWithin, ContinuousAffineMap.coe_lineMap_eq]
      exact AffineMap.hasDerivWithinAt_lineMap.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hd' : mfderivWithin L₁ J γ (Icc 0 1) t 1 =
        mfderiv P J ψ (η t) (mfderivWithin L₁ P η (Icc 0 1) t 1) := congr($hcomp 1)
    rw [hd', hd, ← ofReal_norm,
      dist_comm, dist_eq_norm, ← map_sub]
    exact ENNReal.ofReal_le_ofReal (hb _ (hη ht) _)
  refine (setLIntegral_mono' measurableSet_Icc hi).trans ?_
  simp [Real.volume_Icc]

set_option backward.isDefEq.respectTransparency false in
omit [IsRiemannianManifold J M] in
/-- 任意光滑坐标函数在一条光滑路径上的变差估计。 -/
theorem path_bound (F : M → Plane) {U : Set M} (ho : IsOpen U)
    (hf : ContMDiffOn J J 1 F U) {r : ℝ≥0}
    (hb : ∀ y ∈ U, ∀ w : TangentSpace J y, ‖mfderiv J J F y w‖ ≤ (r : ℝ) * ‖w‖)
    (γ : ℝ → M) (hγ : ContMDiffOn L₁ J 1 γ (Icc 0 1)) (hc : MapsTo γ (Icc 0 1) U) :
    edist (F (γ 0)) (F (γ 1)) ≤ (r : ℝ≥0∞) * pathELength J γ 0 1 := by
  let f := F ∘ γ
  have hh : ContMDiffOn L₁ J 1 f (Icc 0 1) := hf.comp hγ hc
  rw [edist_comm, eDist_eq_eNorm_sub]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin f (Icc 0 1) t‖ₑ :=
      eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
        (contMDiffOn_iff_contDiffOn.mp hh) zero_le_one
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin L₁ J f (Icc 0 1) t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (r : ℝ≥0∞) *
        ‖mfderivWithin L₁ J γ (Icc 0 1) t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hd : mfderivWithin L₁ J f (Icc 0 1) t =
          (mfderiv J J F (γ t)) ∘L (mfderivWithin L₁ J γ (Icc 0 1) t) := by
        apply mfderiv_comp_mfderivWithin
        · exact (hf.contMDiffAt (ho.mem_nhds (hc ht))).mdifferentiableAt one_ne_zero
        · exact hγ.mdifferentiableOn one_ne_zero _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      have hd' : mfderivWithin L₁ J f (Icc 0 1) t 1 =
          mfderiv J J F (γ t) (mfderivWithin L₁ J γ (Icc 0 1) t 1) := congr($hd 1)
      rw [hd', ← ofReal_norm, ← ofReal_norm,
        ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul r.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hb _ (hc ht) _)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]

set_option backward.isDefEq.respectTransparency false in
/-- 球内的导数上界给出四分之一球内任意两点的距离上界。 -/
theorem near_bound (F : M → Plane) {x : M} {R : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn J J 1 F (ball x R)) {r : ℝ≥0} (hr : 0 < r)
    (hb : ∀ y ∈ ball x R, ∀ w : TangentSpace J y, ‖mfderiv J J F y w‖ ≤ (r : ℝ) * ‖w‖) :
    LipschitzOnWith r F (ball x (R/4)) := by
  intro u hu v hv
  rw [mem_ball] at hu hv
  have huv : edist u v < ENNReal.ofReal (3*R/4) := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [dist_triangle_right u v x]
  rw [mul_comm, ← ENNReal.div_le_iff (by simpa using hr.ne') ENNReal.coe_ne_top]
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  have hlt := lt_min hs huv
  rw [IsRiemannianManifold.out («I» := J)] at hlt
  obtain ⟨γ, hu', hv', hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt
  have hstay : MapsTo γ (Icc 0 1) (ball x R) := by
    intro t ht
    have he : edist u (γ t) ≤ pathELength J γ 0 1 := by
      rw [IsRiemannianManifold.out («I» := J)]
      refine le_trans ?_ (pathELength_mono (le_refl 0) ht.2)
      exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hu' rfl ht.1
    have hd := he.trans_lt ((lt_min_iff.mp hlen).2)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd
    rw [mem_ball]
    linarith [dist_triangle_left (γ t) x u]
  have hbound := path_bound F isOpen_ball hf hb γ hγ hstay
  rw [hu', hv'] at hbound
  rw [ENNReal.div_le_iff (by simpa using hr.ne') ENNReal.coe_ne_top, mul_comm]
  exact hbound.trans (mul_le_mul le_rfl (lt_min_iff.mp hlen).1.le zero_le zero_le)

end BKP.Coarea
