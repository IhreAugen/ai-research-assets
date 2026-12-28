module
public import BKP.MetricField
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 第一变分给出的长度下界

速度平方能量 W 在对角线上消失。固定第一个端点后，sqrt(W+ε) 没有奇异点，
且沿任意短竞争曲线的变化率受该曲线的实际黎曼速度控制。让 ε 下降到零即得下界。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Velocity BKP.Endpoint Manifold Bundle MeasureTheory
namespace BKP.Diagonal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local notation "J₀" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  {m : Endpoint.Tensor Plane} {W : Plane × Plane → ℝ} {ε : ℝ}

/-- 偏微分不等式保留坐标度量，故不需要固定的双 Lipschitz 误差。 -/
structure Calibrated (m : Endpoint.Tensor Plane) (W : Plane × Plane → ℝ) (p : Plane × Plane) : Prop where
  smooth : ContDiffAt ℝ ∞ W p
  nonneg : 0 ≤ W p
  slope : ∀ v : Plane, (fderiv ℝ W p (0,v))^2 ≤ 4 * W p * m.g p.2 v v

lemma Calibrated.root_bound {a b v : Plane} {d : ℝ} (hc : Calibrated m W (a,b))
    (he : 0 < ε) (hd : 0 ≤ d) (hv : m.g b v v = d^2) :
    ‖fderiv ℝ W (a,b) (0,v) / (2 * Real.sqrt (W (a,b) + ε))‖ ≤ d := by
  have hp : 0 < W (a,b) + ε := add_pos_of_nonneg_of_pos hc.nonneg he
  have hden : 0 < 2 * Real.sqrt (W (a,b) + ε) := by positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hden,div_le_iff₀ hden]
  apply le_of_sq_le_sq _ (mul_nonneg hd hden.le)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hp.le]
  have hs : (fderiv ℝ W (a,b) (0,v))^2 ≤ 4 * W (a,b) * m.g b v v := hc.slope v
  rw [hv] at hs
  linarith [mul_nonneg he.le (sq_nonneg d)]

lemma Calibrated.root_velocity {a : Plane} {d t : ℝ} {f : ℝ → Plane} {v : Plane}
    (hc : Calibrated m W (a,f t)) (he : 0 < ε) (hd : 0 ≤ d)
    (hv : m.g (f t) v v = d^2) (ht : t ∈ I) (hf : HasDerivWithinAt f v I t) :
    ‖derivWithin (fun u => Real.sqrt (W (a,f u) + ε)) I t‖ ≤ d := by
  have hp : 0 < W (a,f t) + ε := add_pos_of_nonneg_of_pos hc.nonneg he
  have hpair : HasDerivWithinAt (fun u => (a,f u)) (0,v) I t :=
    (hasDerivAt_const t a).hasDerivWithinAt.prodMk hf
  have hw := (hc.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hpair
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) _ ht
  have hb := ((hw.add_const ε).sqrt hp.ne').derivWithin hu
  rw [show derivWithin (fun u => Real.sqrt (W (a,f u) + ε)) I t = _ from hb]
  exact hc.root_bound he hd hv

lemma smooth_root {a : Plane} {f : ℝ → Plane} (he : 0 < ε)
    (hs : ContDiffOn ℝ 1 f I) (hc : ∀ t ∈ I, Calibrated m W (a,f t)) :
    ContDiffOn ℝ 1 (fun u => Real.sqrt (W (a,f u) + ε)) I := by
  intro t ht
  have hw := ((hc t ht).smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).comp_contDiffWithinAt
    t ((contDiffWithinAt_const (c := a)).prodMk (hs t ht))
  apply (hw.add contDiffWithinAt_const).sqrt
  exact (add_pos_of_nonneg_of_pos (hc t ht).nonneg he).ne'

/-- 沿竞争曲线积分。这里的右边直接是 Mathlib 的黎曼长度。 -/
theorem competitor (x : M) {a : Plane} {γ : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) J₀ 1 γ I)
    (hpush : ∀ t ∈ I, Push x m (γ t))
    (hcal : ∀ t ∈ I, Calibrated m W (a,extChartAt J₀ x (γ t)))
    (he : 0 < ε) :
    edist (Real.sqrt (W (a,extChartAt J₀ x (γ 0)) + ε))
      (Real.sqrt (W (a,extChartAt J₀ x (γ 1)) + ε)) ≤ pathELength J₀ γ 0 1 := by
  let f := extChartAt J₀ x ∘ γ
  let g (u : ℝ) := Real.sqrt (W (a,f u) + ε)
  have hf : ContDiffOn ℝ 1 f I := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp hc (fun t ht => (hpush t ht).1)
  have hg : ContDiffOn ℝ 1 g I := smooth_root he hf hcal
  change edist (g 0) (g 1) ≤ _
  rw [edist_comm,eDist_eq_eNorm_sub,pathELength_eq_lintegral_mfderivWithin_Icc]
  apply (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hg zero_le_one).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) _ ht
  have hchain : mfderivWithin 𝓘(ℝ,ℝ) J₀ f I t =
      (mfderiv J₀ J₀ (extChartAt J₀ x) (γ t)) ∘L (mfderivWithin 𝓘(ℝ,ℝ) J₀ γ I t) := by
    apply mfderiv_comp_mfderivWithin
    · exact mdifferentiableAt_extChartAt (hpush t ht).1
    · exact hc.mdifferentiableOn one_ne_zero _ ht
    · rwa [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
  let v := mfderivWithin 𝓘(ℝ,ℝ) J₀ γ I t 1
  let w := mfderiv J₀ J₀ (extChartAt J₀ x) (γ t) v
  have hw : derivWithin f I t = w := by
    have h' : mfderivWithin 𝓘(ℝ,ℝ) J₀ f I t 1 = w := congr($hchain 1)
    rw [mfderivWithin_eq_fderivWithin] at h'
    exact h'
  have hd : HasDerivWithinAt f w I t := by
    rw [← hw]
    exact (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hcal t ht).root_velocity he (norm_nonneg v)
    ((hpush t ht).2 v) ht hd)

/-- 从正方向令 ε 趋于零。整个论证不在 W=0 处求平方根的导数。 -/
theorem competitor_limit (x : M) {a : Plane} {γ : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) J₀ 1 γ I)
    (hpush : ∀ t ∈ I, Push x m (γ t))
    (hcal : ∀ t ∈ I, Calibrated m W (a,extChartAt J₀ x (γ t)))
    (hzero : W (a,extChartAt J₀ x (γ 0)) = 0) :
    ENNReal.ofReal (Real.sqrt (W (a,extChartAt J₀ x (γ 1)))) ≤ pathELength J₀ γ 0 1 := by
  let F (e : ℝ) := edist (Real.sqrt (W (a,extChartAt J₀ x (γ 0)) + e))
    (Real.sqrt (W (a,extChartAt J₀ x (γ 1)) + e))
  have hF : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) := hF.continuousWithinAt
  have hh : F 0 ≤ pathELength J₀ γ 0 1 := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with e he
    exact competitor x hc hpush hcal he
  simpa only [F,hzero,add_zero,Real.sqrt_zero,edist_dist,Real.dist_eq,zero_sub,abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)] using hh

variable [IsRiemannianManifold J₀ M]

/-- 比较局部表达式与全局距离。对于两个充分靠近中心的端点，若存在更短的曲线，
    由长度控制离起点的距离，它全程都在上述估计的有效范围内。 -/
theorem lower (x : M) (hpush : ∀ᶠ y in 𝓝 x, Push x m y)
    (hzero : ∀ᶠ a in 𝓝 (extChartAt J₀ x x), W (a,a) = 0)
    (hcal : ∀ᶠ p in 𝓝 (extChartAt J₀ x x,extChartAt J₀ x x), Calibrated m W p) :
    ∀ᶠ p in 𝓝 (extChartAt J₀ x x,extChartAt J₀ x x),
      Real.sqrt (W p) ≤ dist ((extChartAt J₀ x).symm p.1) ((extChartAt J₀ x).symm p.2) := by
  let f := extChartAt J₀ x
  let o := f x
  have hc : ContinuousAt f x := continuousAt_extChartAt x
  have ht : Tendsto f.symm (𝓝 o) (𝓝 x) := by
    have hc' : ContinuousAt f.symm (f x) := continuousAt_extChartAt_symm x
    have h : f.symm (f x) = x := f.left_inv (by simp [f])
    simpa only [h] using hc'.tendsto
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff.mp hcal
  obtain ⟨ρ,hρ,hcontrol⟩ := Metric.eventually_nhds_iff.mp
    (hpush.and (hc.eventually (Metric.ball_mem_nhds o hr)))
  have hnear : ∀ᶠ u in 𝓝 o, u ∈ f.target ∧ dist (f.symm u) x < ρ/4 :=
    (show ∀ᶠ u in 𝓝 o, u ∈ f.target from extChartAt_target_mem_nhds x).and
      (ht.eventually (Metric.ball_mem_nhds x (by positivity : 0 < ρ/4)))
  have h₁ : Tendsto Prod.fst (𝓝 (o,o)) (𝓝 o) := continuousAt_fst
  have h₂ : Tendsto Prod.snd (𝓝 (o,o)) (𝓝 o) := continuousAt_snd
  filter_upwards [h₁.eventually hnear,h₂.eventually hnear,h₁.eventually hzero,
    h₁.eventually (Metric.ball_mem_nhds o hr)] with p ha hb hz hpa
  let z := f.symm p.1
  let w := f.symm p.2
  have hdist : dist z w < ρ/2 := by
    have ha' : dist z x < ρ/4 := ha.2
    have hb' : dist w x < ρ/4 := hb.2
    linarith [dist_triangle_right z w x]
  by_contra! hlt
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hdist hlt)
  have hs₀ := dist_nonneg.trans_lt hs
  obtain ⟨hsρ,hsW⟩ := lt_min_iff.mp hs'
  have hlt' : riemannianEDist J₀ z w < ENNReal.ofReal s := by
    rw [← IsRiemannianManifold.out («I» := J₀),edist_dist,ENNReal.ofReal_lt_ofReal_iff hs₀]
    exact hs
  obtain ⟨γ,hz',hw',hc',hlen⟩ := exists_lt_of_riemannianEDist_lt hlt'
  have hball (t : ℝ) (ht' : t ∈ I) : dist (γ t) x < ρ := by
    have hv := riemannianEDist_le_pathELength
      (hc'.mono (Icc_subset_Icc_right ht'.2)) hz' rfl ht'.1
    have hl := (hv.trans (pathELength_mono le_rfl ht'.2)).trans_lt hlen
    rw [← IsRiemannianManifold.out («I» := J₀),edist_dist,ENNReal.ofReal_lt_ofReal_iff hs₀] at hl
    have ha' : dist z x < ρ/4 := ha.2
    linarith [dist_triangle_left (γ t) x z]
  have hpass (t : ℝ) (ht' : t ∈ I) : Calibrated m W (p.1,f (γ t)) := by
    apply hbox
    rw [Prod.dist_eq]
    exact max_lt hpa (hcontrol (hball t ht')).2
  have hzero' : W (p.1,f (γ 0)) = 0 := by
    rw [hz',show f z = p.1 from f.right_inv ha.1]
    exact hz
  have h := (competitor_limit x hc' (fun t h => (hcontrol (hball t h)).1)
    hpass hzero').trans_lt hlen
  rw [hw',show extChartAt J₀ x w = p.2 from f.right_inv hb.1,Prod.mk.eta,
    ENNReal.ofReal_lt_ofReal_iff hs₀] at h
  exact hsW.not_ge h.le

/-- 用所求端点解作为测试路径。沿这条路径，实际黎曼速度处处为 sqrt(W)。 -/
theorem upper (x : M) (z : Plane × C(I,Plane)) (b : ℝ)
    (hm : ∀ t : I, Pull x m (pos z t) ∧ b = m.g (pos z t) (z.2 t) (z.2 t)) :
    dist ((extChartAt J₀ x).symm z.1) ((extChartAt J₀ x).symm (pos z 1)) ≤ Real.sqrt b := by
  let f := extChartAt J₀ x
  let η := extend (pos z)
  let γ := f.symm ∘ η
  have hs : ContMDiffOn 𝓘(ℝ,ℝ) J₀ 1 η I :=
    contMDiffOn_iff_contDiffOn.mpr (pos_contDiffOn z)
  have hg : I ⊆ η ⁻¹' f.target := by
    intro t ht
    change extend (pos z) t ∈ f.target
    rw [extend_mem _ ht]
    exact (hm ⟨t,ht⟩).1.1
  have hlen : riemannianEDist J₀ (f.symm z.1) (f.symm (pos z 1)) ≤
      pathELength J₀ γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp hs hg
    · simp [γ,η]
    · simp [γ,η]
  have hv (t : ℝ) (ht : t ∈ I) :
      ‖mfderivWithin 𝓘(ℝ,ℝ) J₀ γ I t 1‖ = Real.sqrt b := by
    have he : mfderivWithin 𝓘(ℝ,ℝ) J₀ γ I t =
        (mfderivWithin J₀ J₀ f.symm (range J₀) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ,ℝ) J₀ η I t) := by
      apply mfderivWithin_comp
      · exact mdifferentiableWithinAt_extChartAt_symm (hg ht)
      · exact hs.mdifferentiableOn one_ne_zero t ht
      · exact hg.trans (Set.preimage_mono (extChartAt_target_subset_range x))
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one t ht
    have hv' : mfderivWithin 𝓘(ℝ,ℝ) J₀ η I t 1 = extend z.2 t := by
      rw [mfderivWithin_eq_fderivWithin]
      exact (pos_time z ht).derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)
    have hs' : mfderivWithin 𝓘(ℝ,ℝ) J₀ γ I t 1 =
        (mfderivWithin J₀ J₀ f.symm (range J₀) (η t))
          (mfderivWithin 𝓘(ℝ,ℝ) J₀ η I t 1) := congr($he 1)
    rw [hs',hv']
    change ‖mfderivWithin J₀ J₀ (extChartAt J₀ x).symm (range J₀)
      (extend (pos z) t) (extend z.2 t)‖ = Real.sqrt b
    rw [extend_mem _ ht,extend_mem _ ht,(hm ⟨t,ht⟩).2,(hm ⟨t,ht⟩).1.2,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),← edist_dist,
    IsRiemannianManifold.out («I» := J₀)]
  apply hlen.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc
    _ ≤ ∫⁻ _t in I, ENNReal.ofReal (Real.sqrt b) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      rw [← ofReal_norm,hv t ht]
    _ = _ := by simp [unitInterval]

variable [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

/-- 局部等式的两边分别来自显式测试曲线和全体竞争曲线。
    前者给出距离的上界，后者给出下界。 -/
theorem local_square (x : M) :
    ∃ W : Plane × Plane → ℝ, ∀ᶠ p in 𝓝 (extChartAt J₀ x x,extChartAt J₀ x x),
      ContDiffAt ℝ ∞ W p ∧ Pair.squareDistance (extChartAt J₀ x).symm p = W p := by
  let e := extChartAt J₀ x
  let o := e x
  obtain ⟨m,hpush,hpull⟩ := metric_field x
  have hu : {a | Pull x m a} ∈ 𝓝 o := hpull.mono (fun _ h => h.1)
  obtain ⟨W,hzero,hsol⟩ := m.local_energy hu (hpull.mono (fun _ h => h.2.1))
  have h₂ : Tendsto Prod.snd (𝓝 (o,o)) (𝓝 o) := continuousAt_snd
  have hall : ∀ᶠ p in 𝓝 (o,o), Calibrated m W p ∧
      dist (e.symm p.1) (e.symm p.2) ≤ Real.sqrt (W p) := by
    filter_upwards [hsol,h₂.eventually hpull] with p hp hs
    obtain ⟨hsm,z,ha,hb,hc,hd⟩ := hp
    have hkey : W p = m.g p.2 (z.2 1) (z.2 1) := by
      have he := (hc 1).2
      rwa [hb] at he
    have hpos : 0 ≤ W p := by
      rw [hkey,hs.1.2]
      exact sq_nonneg _
    refine ⟨⟨hsm,hpos,?_⟩,?_⟩
    · intro v
      have hcs := hs.2.2 (z.2 1) v
      rw [hd,hkey,mul_pow]
      linarith
    have h := upper (m := m) x z (W p) hc
    rw [ha,hb] at h
    exact h
  have hlo := lower x hpush hzero (hall.mono (fun _ h => h.1))
  refine ⟨W,?_⟩
  filter_upwards [hall,hlo] with p hp hle
  refine ⟨hp.1.smooth,?_⟩
  change dist (e.symm p.1) (e.symm p.2) ^ 2 = W p
  rw [le_antisymm hp.2 hle,Real.sq_sqrt hp.1.nonneg]

/-- 黎曼距离平方在对角线附近光滑。不需要紧性、完备性或测地线方程作为假设。 -/
theorem diagonal_smooth (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M] : Rounding.DiagonalSmooth M := by
  intro x
  obtain ⟨W,hw⟩ := local_square x
  filter_upwards [eventually_eventually_nhds.mpr hw] with p hp
  exact hp.self_of_nhds.1.congr_of_eventuallyEq (hp.mono (fun _ h => h.2))

/-- 交叉点唯一性、非分支和有限图细分所需的二阶版本。 -/
theorem diagonal_C2 (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M] : Pair.DiagonalC2 M :=
  (diagonal_smooth M).two

end BKP.Diagonal
