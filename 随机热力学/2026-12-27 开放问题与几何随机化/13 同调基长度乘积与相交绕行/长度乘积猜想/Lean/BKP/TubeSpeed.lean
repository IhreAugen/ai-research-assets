module
public import BKP.TubeSides

/-!
# 实际光滑圈的弧长微分

先在局部度量下证明速度光滑且非零，再用测地端点的一阶展开计算
右侧度量速度。结合累计变差的下界和黎曼长度的上界，得到两个长度定义
在任意光滑嵌入圈上相同。
-/

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff RealInnerProductSpace Bundle
open MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

def velocity (γ : ℝ → M) (t : ℝ) := ‖mfderiv J₁ J₀ γ t 1‖

lemma velocity_pos (c : Seam.Loop M) (s : ℝ) : 0 < velocity (run c.path) s :=
  norm_pos_iff.mpr (c.velocity_ne_zero continuous_id s)

lemma coord_velocity {γ : ℝ → M} (hγ : MDifferentiableAt J₁ J₀ γ s)
    (hx : γ s ∈ (chartAt Plane x).source) (j : Jet x)
    (hp : Pull x j.m (extChartAt J₀ x (γ s))) :
    let q := extChartAt J₀ x ∘ γ
    j.m.g (q s) (deriv q s) (deriv q s) = velocity γ s ^ 2 := by
  let q := extChartAt J₀ x ∘ γ
  let F := (extChartAt J₀ x).symm ∘ q
  have he : F =ᶠ[𝓝 s] γ := by
    filter_upwards [hγ.continuousAt.eventually ((chartAt Plane x).open_source.mem_nhds hx)]
      with t ht
    exact (extChartAt J₀ x).left_inv (by rw [extChartAt_source]; exact ht)
  have hj : MDifferentiableAt J₁ J₀ q s := (mdifferentiableAt_extChartAt hx).comp s hγ
  have hf : MDifferentiableAt J₀ J₀ (extChartAt J₀ x).symm (q s) := by
    apply (mdifferentiableWithinAt_extChartAt_symm hp.1).mdifferentiableAt
    rw [ModelWithCorners.range_eq_univ]
    exact univ_mem
  have hv : velocity F s = velocity γ s := by
    unfold velocity
    rw [he.mfderiv_eq]
    exact cast_norm he.self_of_nhds.symm (mfderiv J₁ J₀ γ s 1)
  change j.m.g (q s) (deriv q s) (deriv q s) = _
  change Pull x j.m (q s) at hp
  rw [hp.2,ModelWithCorners.range_eq_univ,mfderivWithin_univ,← hv]
  unfold velocity F
  rw [mfderiv_comp _ hf hj,mfderiv_eq_fderiv]
  rfl

lemma smooth_velocity_jet (j : Jet x) (hx : run c.path s = x) :
    ContDiffAt ℝ ∞ (velocity (run c.path)) s := by
  let q := coord c x
  have hq := (smooth_coord hx).self_of_nhds
  have hv : ContDiffAt ℝ ∞ (deriv q) s := hq.derivWithin (by simp)
  have hw := ((j.m.smooth.contDiffAt.comp _ hq).clm_apply hv).clm_apply hv
  have ht : Tendsto q (𝓝 s) (𝓝 (point x)) := by
    simpa only [coord_center hx] using hq.continuousAt.tendsto
  have hs : run c.path s ∈ (chartAt Plane x).source := by rw [hx]; exact mem_chart_source _ _
  have h : ∀ᶠ t in 𝓝 s, j.m.g (q t) (deriv q t) (deriv q t) =
      velocity (run c.path) t ^ 2 := by
    filter_upwards [ht.eventually j.positive,(run_continuous c.path).continuousAt.eventually
      ((chartAt Plane x).open_source.mem_nhds hs)] with t hp hx'
    exact coord_velocity ((c.contMDiff continuous_id t).mdifferentiableAt (by simp)) hx' j hp.1
  have hn : j.m.g (q s) (deriv q s) (deriv q s) ≠ 0 := by
    rw [h.self_of_nhds]
    exact pow_ne_zero _ (velocity_pos c s).ne'
  apply (hw.sqrt hn).congr_of_eventuallyEq
  filter_upwards [h] with t he
  exact (congrArg Real.sqrt he).trans (Real.sqrt_sq (velocity_pos c t).le) |>.symm

/-- 在同一张坐标图内，用端点映射的一阶微分取出度量速度。 -/
lemma velocity_limit_jet {γ : ℝ → M} (hγ : MDifferentiableAt J₁ J₀ γ s)
    (j : Jet x) (hx : γ s = x) :
    Tendsto (fun t => dist (γ s) (γ t) / (t-s)) (𝓝[>] s) (𝓝 (velocity γ s)) := by
  let q := extChartAt J₀ x ∘ γ
  have he : q s = point x := by simp [q,hx,point]
  have hm : γ s ∈ (chartAt Plane x).source := by rw [hx]; exact mem_chart_source _ _
  have hd : DifferentiableAt ℝ q s := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_extChartAt hm).comp s hγ)
  have hv : j.m.g (point x) (deriv q s) (deriv q s) = velocity γ s ^ 2 := by
    rw [← he]
    exact coord_velocity hγ hm j (show Pull x j.m (q s) by
      rw [he]; exact j.positive.self_of_nhds.1)
  let F := fun t => (j.F (point x,q t)).2
  have hf : F s = point x := by unfold F; rw [he,j.zero.self_of_nhds.1]
  have hF : HasDerivAt F (deriv q s) s := by
    have h' := j.dF
    rw [show diag x = (point x,q s) by rw [he]] at h'
    have hd' := h'.comp_hasDerivAt (l := j.F) s
      ((hasDerivAt_const s (point x)).prodMk hd.hasDerivAt)
    exact (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt s hd'
  have hp : Tendsto (fun t => (point x,q t)) (𝓝 s) (𝓝 (diag x)) := by
    have ht := hd.continuousAt.tendsto
    rw [he] at ht
    exact tendsto_const_nhds.prodMk_nhds ht
  have hl : ∀ᶠ t in 𝓝 s, dist (γ s) (γ t) ^ 2 =
      j.m.g (point x) (F t - point x) (F t - point x) := by
    filter_upwards [hp.eventually j.law,hγ.continuousAt.eventually
      ((chartAt Plane x).open_source.mem_nhds hm)] with t ht ht'
    have hl' := ht.2.1
    have hr : (extChartAt J₀ x).symm (q t) = γ t :=
      (extChartAt J₀ x).left_inv (by rw [extChartAt_source]; exact ht')
    have h₀ : (extChartAt J₀ x).symm (point x) = γ s := by
      rw [hx]; exact (extChartAt J₀ x).left_inv (by simp)
    simp only [chartSq,Pair.squareDistance,hr,h₀] at hl'
    exact hl'
  have ht := hF.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
  have hc : Continuous (fun v : Plane => j.m.g (point x) v v) := by fun_prop
  have ht' : Tendsto (fun t => j.m.g (point x) (slope F s t) (slope F s t))
      (𝓝[>] s) (𝓝 (j.m.g (point x) (deriv q s) (deriv q s))) :=
    (hc.tendsto _).comp ht
  rw [hv] at ht'
  have hroot := ht'.sqrt
  rw [Real.sqrt_sq (show 0 ≤ velocity γ s from norm_nonneg _)] at hroot
  apply hroot.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hl] with t hti htl
  have hpos : 0 < t-s := sub_pos.mpr hti
  rw [slope_def_module,hf,map_smul,map_smul]
  change Real.sqrt ((t-s)⁻¹ * ((t-s)⁻¹ * j.m.g (point x) (F t-point x) (F t-point x))) = _
  rw [← htl,← mul_assoc,← sq,← mul_pow,Real.sqrt_sq (mul_nonneg
      (inv_nonneg.mpr hpos.le) dist_nonneg),div_eq_mul_inv,mul_comm]

variable [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

theorem smooth_velocity (c : Seam.Loop M) : ContDiff ℝ ∞ (velocity (run c.path)) :=
  contDiff_iff_contDiffAt.mpr (fun s =>
    (jet (run c.path s)).elim (fun j => smooth_velocity_jet j rfl))

theorem velocity_limit {γ : ℝ → M} (hγ : MDifferentiableAt J₁ J₀ γ s) :
    Tendsto (fun t => dist (γ s) (γ t) / (t-s)) (𝓝[>] s) (𝓝 (velocity γ s)) :=
  (jet (γ s)).elim (fun j => velocity_limit_jet hγ j rfl)

/-- 由右侧导数的下界恢复整段长度下界。 -/
lemma integral_le_length {γ : ℝ → M} {a b : M} (p : Path a b) (hf : p.length ≠ ⊤)
    (hp : ∀ t : I, γ t = p t) (hd : ∀ t ∈ Ico (0:ℝ) 1, MDifferentiableAt J₁ J₀ γ t)
    (hc : Continuous (velocity γ)) :
    (∫ t in (0:ℝ)..1, velocity γ t) ≤ p.length.toReal := by
  let f : ℝ → ℝ := fun t => -elapsed p (projIcc 0 1 zero_le_one t)
  let B : ℝ → ℝ := fun t => -(∫ u in (0:ℝ)..t, velocity γ u)
  let B' : ℝ → ℝ := fun t => -velocity γ t
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = -elapsed p ⟨t,ht⟩ := by
    simp only [f,projIcc_of_mem zero_le_one ht]
  have h₀ : f 0 ≤ B 0 := by
    rw [he 0 (left_mem_Icc.mpr zero_le_one)]
    change -(elapsed p 0) ≤ _
    simp [B,Geodesic.elapsed_zero]
  have hB (t : ℝ) : HasDerivAt B (B' t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg
  have hB' : Continuous B := continuous_iff_continuousAt.mpr fun t => (hB t).continuousAt
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ∀ r, B' t < r → ∃ᶠ u in 𝓝[>] t, slope f t u < r := by
    intro t ht r hr
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hl := (velocity_limit (hd t ht)).neg
    apply Eventually.frequently
    filter_upwards [hl.eventually (gt_mem_nhds hr),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with u hu hut hu'
    have hu₀ : t < u := hut
    have hi : u ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hu₀.le,hu'.le⟩
    have h := Geodesic.dist_le_elapsed hf ⟨t,ht'⟩ ⟨u,hi⟩
    have h' := Geodesic.elapsed_mono hf
      (show (⟨t,ht'⟩ : I) ≤ ⟨u,hi⟩ from hu₀.le)
    rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
    rw [slope_def_field,he _ hi,he _ ht']
    change -(dist (γ t) (γ u) / (u-t)) < r at hu
    rw [← neg_div,show γ t = _ from hp ⟨t,ht'⟩,show γ u = _ from hp ⟨u,hi⟩] at hu
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hu₀.le)) hu
  have hc' : Continuous f := ((elapsed_continuous hf).comp continuous_projIcc).neg
  have h := image_le_of_liminf_slope_right_le_deriv_boundary hc'.continuousOn h₀
    hB'.continuousOn (fun t _ => (hB t).hasDerivWithinAt) hbound (right_mem_Icc.mpr zero_le_one)
  rw [he _ (right_mem_Icc.mpr zero_le_one)] at h
  change -(elapsed p 1) ≤ -(∫ u in (0:ℝ)..1, velocity γ u) at h
  rwa [Geodesic.elapsed_one hf,neg_le_neg_iff] at h

theorem length_of_integral {γ : ℝ → M} {a b : M} (p : Path a b)
    (hp : ∀ t : I, γ t = p t) (hd : ContMDiff J₁ J₀ 1 γ)
    (hc : Continuous (velocity γ)) :
    p.length = ENNReal.ofReal (∫ t in (0:ℝ)..1, velocity γ t) := by
  have hl : p.length ≤ ENNReal.ofReal (∫ t in (0:ℝ)..1, velocity γ t) := by
    apply (path_length_le_integral hd.contMDiffOn p (fun t => (hp t).symm)).trans
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
        (Eventually.of_forall (fun _ => norm_nonneg _)),pathELength_eq_lintegral_mfderiv_Icc]
    simp [velocity]
  have hf : p.length ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  refine hl.antisymm ?_
  have hu := ENNReal.ofReal_le_ofReal (integral_le_length p hf hp
    (fun t _ => (hd t).mdifferentiableAt one_ne_zero) hc)
  rwa [ENNReal.ofReal_toReal hf] at hu

theorem length_formula (c : Seam.Loop M) :
    c.path.length = ENNReal.ofReal (∫ t in (0:ℝ)..1, velocity (run c.path) t) :=
  length_of_integral c.path (run_eq c.path)
    ((c.contMDiff continuous_id).of_le (by simp)) (smooth_velocity c).continuous

theorem length_real (c : Seam.Loop M) :
    c.path.length.toReal = ∫ t in (0:ℝ)..1, velocity (run c.path) t := by
  rw [length_formula,ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => (velocity_pos c t).le)

theorem length_positive (c : Seam.Loop M) : 0 < c.path.length.toReal := by
  rw [length_real]
  exact intervalIntegral.integral_pos zero_lt_one (smooth_velocity c).continuous.continuousOn
    (fun t _ => (velocity_pos c t).le) ⟨0,left_mem_Icc.mpr zero_le_one,velocity_pos c 0⟩

omit [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)] in
lemma velocity_periodic (c : Seam.Loop M) : Function.Periodic (velocity (run c.path)) 1 := by
  intro s
  let g := fun t : ℝ => t + 1
  have he : run c.path ∘ g = run c.path :=
    funext (fun t => run_period c t (AddCircle.coe_period (1:ℝ)))
  have hg : HasDerivAt g 1 s := (hasDerivAt_id' s).add_const 1
  have hu : MDifferentiableAt J₁ J₀ (run c.path) (g s) :=
    (c.contMDiff continuous_id _).mdifferentiableAt (by simp)
  have h := mfderiv_comp s hu (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt)
  suffices velocity (run c.path) (s+1) = velocity (run c.path ∘ g) s by rwa [he] at this
  rw [mfderiv_eq_fderiv,hg.hasFDerivAt.fderiv] at h
  unfold velocity
  rw [h]
  change ‖mfderiv J₁ J₀ (run c.path) (g s) 1‖ =
    ‖mfderiv J₁ J₀ (run c.path) (g s) ((1:ℝ) • (1:ℝ))‖
  rw [one_smul]

end BKP.Tube
