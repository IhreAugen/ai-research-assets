module

public import BKP.CoareaApproxBlend

/-!
# 从局部差商到微分范数与全局 Lipschitz 常数

在非临界点的子浸没坐标中沿任意方向走足够小的一步，
第一坐标的增量就是函数值的增量。把坐标的度量误差令至零后，
得到逐点而非仅几乎处处的微分范数界。反过来对任意光滑路径
应用链式法则并积分，再取近最短路，得到全局 Lipschitz 估计。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Smoothing

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] {f : M → ℝ} {K : ℝ}

theorem direction (C : Patch M) (ha : C.Adapted f) (h : LocalBound f K) (hK : 0 ≤ K)
    {p : Point} (hp : p ∈ C.e.source) {r : ℝ≥0} (hr : 1 < r) (v : Point) :
    |v.1| ≤ K * (r : ℝ) * ‖(C.form p).frameLinear v‖ := by
  obtain ⟨W,ho,hw,hs,hb⟩ := C.pullback.freezing p hp r hr
  let a := fun t : ℝ ↦ p + t • v
  have he : Tendsto a (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
    simpa [a] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hplus : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hpos,ht,hv⟩ := (hplus.and
    ((he.eventually (ho.mem_nhds hw)).and
      (he.eventually ((C.diff hp).continuousAt.eventually (h (C.e p)))))).exists
  have ht' : 0 < t := hpos
  have hd := (hb (a t) ht p hw).1
  rw [← Form.frame_dist (C.tensor.pos p hp)] at hd
  have hn : dist ((C.form p).frame (a t)) ((C.form p).frame p) =
      t * ‖(C.form p).frameLinear v‖ := by
    rw [← Form.frameLinear_apply, ← Form.frameLinear_apply, dist_eq_norm, ← map_sub,
      show a t - p = t • v by unfold a; abel, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht']
  have hu : |f (C.e (a t)) - f (C.e p)| = t * |v.1| := by
    rw [ha _ (hs ht), ha p hp]
    change |p.1 + t * v.1 - p.1| = _
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht']
  have hfull : t * |v.1| ≤ K * ((r : ℝ) * (t * ‖(C.form p).frameLinear v‖)) := by
    rw [← hu, ← hn]
    exact hv.trans (mul_le_mul_of_nonneg_left hd hK)
  apply (mul_le_mul_iff_right₀ ht').mp
  exact hfull.trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
theorem slope_bound (hf : ContMDiff J L₁ 1 f) (h : LocalBound f K) (hK : 0 ≤ K) (x : M) :
    slope f x ≤ K := by
  by_cases hx : slope f x = 0
  · exact hx.le.trans hK
  obtain ⟨C,hc,ha⟩ := regular_patch (hf x) hx
  have hb (r : ℝ≥0) (hr : 1 < r) : slope f x ≤ K * (r : ℝ) := by
    apply (mfderiv J L₁ f x).opNorm_le_bound (by positivity)
    intro w
    rw [C.scalar_deriv ha hc]
    let v : Point := mfderiv J P C.e.symm x w
    change ‖v.1‖ ≤ _
    rw [Real.norm_eq_abs]
    have hv := direction C ha h hK (C.e.map_target hc) hr v
    exact hv.trans_eq (congrArg (fun z : ℝ ↦ K * (r : ℝ) * z) (C.pullback.speed_inv hc w))
  have ht : Tendsto (fun s : ℝ ↦ K*s) (𝓝[>] 1) (𝓝 K) := by
    have hc : Continuous (fun s : ℝ ↦ K*s) := continuous_const.mul continuous_id
    simpa using (hc.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s at hs
  let r : ℝ≥0 := ⟨s, by linarith⟩
  exact hb r (by exact_mod_cast (show (1 : ℝ) < (r : ℝ) from hs))

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold J ∞ M] [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
    [IsRiemannianManifold J M] in
theorem scalar_path (hf : ContMDiff J L₁ 1 f) {r : ℝ≥0} (hb : ∀ x, slope f x ≤ r)
    (γ : ℝ → M) (hγ : ContMDiffOn L₁ J 1 γ (Icc 0 1)) :
    edist (f (γ 0)) (f (γ 1)) ≤ (r : ℝ≥0∞) * pathELength J γ 0 1 := by
  let g := f ∘ γ
  have hg : ContMDiffOn L₁ L₁ 1 g (Icc 0 1) := hf.comp_contMDiffOn hγ
  rw [edist_comm, eDist_eq_eNorm_sub]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin g (Icc 0 1) t‖ₑ :=
      eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
        (contMDiffOn_iff_contDiffOn.mp hg) zero_le_one
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin L₁ L₁ g (Icc 0 1) t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (r : ℝ≥0∞) *
        ‖mfderivWithin L₁ J γ (Icc 0 1) t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hd : mfderivWithin L₁ L₁ g (Icc 0 1) t =
          (mfderiv J L₁ f (γ t)) ∘L (mfderivWithin L₁ J γ (Icc 0 1) t) := by
        apply mfderiv_comp_mfderivWithin
        · exact (hf _).mdifferentiableAt one_ne_zero
        · exact hγ.mdifferentiableOn one_ne_zero _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      have hd' : mfderivWithin L₁ L₁ g (Icc 0 1) t 1 =
          mfderiv J L₁ f (γ t) (mfderivWithin L₁ J γ (Icc 0 1) t 1) := congr($hd 1)
      rw [hd', ← ofReal_norm, ← ofReal_norm, ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul r.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (((mfderiv J L₁ f (γ t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]

omit [IsManifold J ∞ M] [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)] in
theorem global_lipschitz (hf : ContMDiff J L₁ 1 f) {r : ℝ≥0} (hr : 0 < r)
    (hb : ∀ x, slope f x ≤ r) : LipschitzWith r f := by
  intro x y
  rw [mul_comm, ← ENNReal.div_le_iff (by simpa using hr.ne') ENNReal.coe_ne_top]
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  rw [IsRiemannianManifold.out («I» := J)] at hs
  obtain ⟨γ,hx,hy,hγ,hlen⟩ := exists_lt_of_riemannianEDist_lt hs
  rw [ENNReal.div_le_iff (by simpa using hr.ne') ENNReal.coe_ne_top, mul_comm]
  have hi := scalar_path hf hb γ hγ
  rw [hx,hy] at hi
  exact hi.trans (mul_le_mul le_rfl hlen.le zero_le zero_le)

end BKP.Coarea.Smoothing
