module
public import BKP.TubeJet

/-!
# 法足的局部唯一性

到曲面的点 y 的距离平方沿参数圈求导。作为 y 的函数，此导数就是
该点相对曲线的初速度与切向的内积乘以负二。在中心截面二阶导数严格为正，
故给定近旁的 y，临界点在小参数区间内唯一。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

def Critical (c : Seam.Loop M) (t : ℝ) (y : M) : Prop :=
  HasDerivAt (fun s => dist (run c.path s) y ^ 2) 0 t

def coord (c : Seam.Loop M) (x : M) : ℝ → Plane := extChartAt J₀ x ∘ run c.path

variable [IsManifold J₀ ∞ M] {c : Seam.Loop M} {x : M} {s : ℝ}

lemma smooth_coord (h : run c.path s = x) :
    ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ (coord c x) t := by
  have hs : ContMDiff J₁ J₀ ∞ (run c.path) := c.contMDiff continuous_id
  have h₀ : run c.path s ∈ (chartAt Plane x).source := by rw [h]; exact mem_chart_source _ _
  filter_upwards [(run_continuous c.path).continuousAt.eventually
    ((chartAt Plane x).open_source.mem_nhds h₀)] with t ht
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' ht).comp t (hs t))

lemma speed_coord (h : run c.path s = x) : deriv (coord c x) s ≠ 0 := by
  have hs : ContMDiff J₁ J₀ ∞ (run c.path) := c.contMDiff continuous_id
  have h₀ : run c.path s ∈ (chartAt Plane x).source := by rw [h]; exact mem_chart_source _ _
  let u := (NormedSpace.fromTangentSpace s (𝕜 := ℝ)).symm 1
  have hv : mfderiv J₁ J₀ (run c.path) s u ≠ 0 := c.velocity_ne_zero continuous_id s
  let e := trivializationAt Plane (TangentSpace J₀) x
  have hb : run c.path s ∈ e.baseSet := by
    rw [show e.baseSet = _ from TangentBundle.trivializationAt_baseSet x]
    exact h₀
  have hi : Function.Injective (mfderiv J₀ J₀ (extChartAt J₀ x) (run c.path s)) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt («I» := J₀) h₀]
    change Function.Injective (e.continuousLinearMapAt ℝ (run c.path s))
    rw [← e.coe_continuousLinearEquivAt_eq hb]
    exact (e.continuousLinearEquivAt ℝ _ hb).injective
  have hn : mfderiv J₁ J₀ (coord c x) s u ≠ 0 := by
    unfold coord
    rw [mfderiv_comp s (mdifferentiableAt_extChartAt h₀) ((hs s).mdifferentiableAt (by simp))]
    intro hh
    apply hv
    apply hi
    rw [map_zero]
    exact hh
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hn
  unfold u at hn
  intro he
  apply hn
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv,he,map_zero]

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

def thrust (j : Jet x) (c : Seam.Loop M) (z : ℝ × Plane) : ℝ :=
  j.m.g (coord c x z.1) ((j.F (coord c x z.1,z.2)).2 - coord c x z.1)
    (deriv (coord c x) z.1)

omit [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)] in
lemma coord_center (h : run c.path s = x) : coord c x s = point x := by
  simp only [coord,Function.comp_apply,h,point]

lemma thrust_smooth (j : Jet x) (h : run c.path s = x) :
    ∀ᶠ z in 𝓝 (s,point x), ContDiffAt ℝ ∞ (thrust j c) z := by
  have ht : Tendsto Prod.fst (𝓝 (s,point x)) (𝓝 s) := continuousAt_fst
  have he : Tendsto (fun z : ℝ × Plane => (coord c x z.1,z.2))
      (𝓝 (s,point x)) (𝓝 (diag x)) := by
    have hc := (smooth_coord h).self_of_nhds.continuousAt.tendsto.comp ht
    rw [coord_center h] at hc
    exact hc.prodMk_nhds continuousAt_snd
  filter_upwards [ht.eventually (smooth_coord h),he.eventually j.smooth] with z hz hf
  have hq := hz.comp z (contDiffAt_fst (F := Plane))
  have hd : ContDiffAt ℝ ∞ (deriv (coord c x)) z.1 :=
    hz.derivWithin (by simp)
  exact ((j.m.smooth.contDiffAt.comp z hq).clm_apply
    ((hf.1.comp z (hq.prodMk contDiffAt_snd)).snd.sub hq)).clm_apply
    (hd.comp z contDiffAt_fst)

lemma thrust_center (j : Jet x) (h : run c.path s = x) :
    fderiv ℝ (thrust j c) (s,point x) (1,0) < 0 := by
  let q := coord c x
  let v := deriv q s
  have hq : HasDerivAt q v s := ((smooth_coord h).self_of_nhds.differentiableAt
    (by simp)).hasDerivAt
  have hv : DifferentiableAt ℝ (deriv q) s :=
    ((smooth_coord h).self_of_nhds.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : q s = point x := coord_center h
  have hf : HasFDerivAt j.F (ContinuousLinearMap.id ℝ _) (q s,point x) := by rw [he]; exact j.dF
  have hpair := hq.prodMk (hasDerivAt_const s (point x))
  have hs := hf.comp_hasDerivAt s hpair
  have hg := (j.m.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hq
  have hvel := ((ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt s hs).sub hq
  have hh := (hg.clm_apply hvel).clm_apply hv.hasDerivAt
  have hd := ((thrust_smooth j h).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have he' := (hd.comp_hasDerivAt (l := thrust j c) s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (point x)))).unique hh
  rw [he']
  have hn := j.positive.self_of_nhds.2.2 v (speed_coord h)
  simp [he,j.zero.self_of_nhds.1]
  exact hn

/-- 临界点的定义独立于坐标，便于在不同局部构造间比较。 -/
lemma critical_iff (j : Jet x) (h : run c.path s = x) :
    ∀ᶠ z in 𝓝 (s,point x),
      Critical c z.1 ((extChartAt J₀ x).symm z.2) ↔ thrust j c z = 0 := by
  have ht : Tendsto Prod.fst (𝓝 (s,point x)) (𝓝 s) := continuousAt_fst
  have he : Tendsto (fun z : ℝ × Plane => (coord c x z.1,z.2))
      (𝓝 (s,point x)) (𝓝 (diag x)) := by
    have hc := (smooth_coord h).self_of_nhds.continuousAt.tendsto.comp ht
    rw [coord_center h] at hc
    exact hc.prodMk_nhds continuousAt_snd
  have hr : ∀ᶠ t in 𝓝 s, (extChartAt J₀ x).symm (coord c x t) = run c.path t := by
    have hm : run c.path s ∈ (extChartAt J₀ x).source := by rw [h]; simp
    filter_upwards [(run_continuous c.path).continuousAt.eventually
      (by rw [extChartAt_source] at hm ⊢; exact (chartAt _ _).open_source.mem_nhds hm :
        (extChartAt J₀ x).source ∈ 𝓝 (run c.path s))] with t ht'
    exact (extChartAt J₀ x).left_inv ht'
  filter_upwards [he.eventually j.law,ht.eventually (smooth_coord h),
    ht.eventually (eventually_eventually_nhds.mpr hr)] with z hz hq hv
  have hd := hq.differentiableAt (by simp) |>.hasDerivAt
  have hmodel := hz.1.differentiableAt (by simp)
  have h' := hmodel.hasFDerivAt.comp_hasDerivAt (l := chartSq x) z.1
    (hd.prodMk (hasDerivAt_const z.1 z.2))
  rw [hz.2.2] at h'
  have hd' : HasDerivAt (fun t => dist (run c.path t) ((extChartAt J₀ x).symm z.2)^2)
      (-2 * thrust j c z) z.1 := by
    apply h'.congr_of_eventuallyEq
    filter_upwards [hv] with t h'
    simp only [Function.comp_apply,chartSq,Pair.squareDistance,h']
  constructor
  · intro hc
    have hzero : -2 * thrust j c z = 0 := hd'.unique hc
    linarith
  intro hh
  rw [hh,mul_zero] at hd'
  exact hd'

theorem unique_critical (j : Jet x) (h : run c.path s = x) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ t ∈ Metric.ball s r, ∀ u ∈ Metric.ball s r,
      Critical c t y → Critical c u y → t = u := by
  have hsm := thrust_smooth j h
  have hc : ContinuousAt (fun z => fderiv ℝ (thrust j c) z (1,0)) (s,point x) :=
    (hsm.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    (hsm.and ((critical_iff j h).and (hc.eventually (gt_mem_nhds (thrust_center j h)))))
  refine ⟨r,hr,?_⟩
  have hchart : ContinuousAt (extChartAt J₀ x) x := continuousAt_extChartAt x
  filter_upwards [hchart.eventually (Metric.ball_mem_nhds (point x) hr),
    extChartAt_source_mem_nhds («I» := J₀) x] with y hy hy'
  let b := extChartAt J₀ x y
  have ht (t : ℝ) (ht' : t ∈ Metric.ball s r) : dist (t,b) (s,point x) < r := by
    rw [Prod.dist_eq]
    exact max_lt ht' hy
  let f (t : ℝ) := thrust j c (t,b)
  have hd (t : ℝ) (ht' : t ∈ Metric.ball s r) :
      HasDerivAt f (fderiv ℝ (thrust j c) (t,b) (1,0)) t :=
    ((hb (ht t ht')).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (l := thrust j c) (f := fun v => (v,b)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t b))
  have hanti : StrictAntiOn f (Metric.ball s r) := by
    apply strictAntiOn_of_deriv_neg (convex_ball _ _) (fun t ht' =>
      (hd t ht').continuousAt.continuousWithinAt)
    intro t ht'
    rw [(hd t (interior_subset ht')).deriv]
    exact (hb (ht t (interior_subset ht'))).2.2
  have hz (t : ℝ) (ht' : t ∈ Metric.ball s r) (hc' : Critical c t y) : f t = 0 := by
    apply (hb (ht t ht')).2.1.mp
    change Critical c t ((extChartAt J₀ x).symm (extChartAt J₀ x y))
    rwa [(extChartAt J₀ x).left_inv hy']
  intro t ht' u hu h₁ h₂
  exact hanti.injOn ht' hu ((hz t ht' h₁).trans (hz u hu h₂).symm)

/-- 在一个小参数区间上选取一侧的单位法向量。 -/
theorem frame (j : Jet x) (h : run c.path s = x) :
    ∃ n : ℝ → Plane, ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ n t ∧
      j.m.g (coord c x t) (deriv (coord c x) t) (n t) = 0 ∧
      j.m.g (coord c x t) (n t) (n t) = 1 := by
  let q := coord c x
  let v := deriv q
  let g := j.m.g ∘ q
  let L := g s (v s)
  have hker : LinearMap.ker L.toLinearMap ≠ ⊥ := by
    intro hk
    have hf := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
    simp [Plane] at hf
  obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have he : g s (v s) w = 0 := hw
  have hq := smooth_coord h
  have hp := j.positive.self_of_nhds.2.2
  rw [← coord_center h] at hp
  have hv : 0 < g s (v s) (v s) := hp _ (speed_coord h)
  have smooth_v : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ v t :=
    hq.mono fun _ hb => hb.derivWithin (by simp)
  have smooth_g : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ g t :=
    hq.mono fun t hb => j.m.smooth.contDiffAt.comp t hb
  let u (t : ℝ) := w - (g t (v t) w / g t (v t) (v t)) • v t
  have hu : u s = w := by simp [u,he]
  have hd : ∀ᶠ t in 𝓝 s, 0 < g t (v t) (v t) := by
    have hc := (smooth_g.self_of_nhds.continuousAt.clm_apply
      smooth_v.self_of_nhds.continuousAt).clm_apply smooth_v.self_of_nhds.continuousAt
    exact hc.eventually (lt_mem_nhds hv)
  have smooth_u : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ u t := by
    filter_upwards [smooth_g,smooth_v,hd] with t hg hv' hpos
    exact contDiffAt_const.sub ((((hg.clm_apply hv').clm_apply contDiffAt_const).div
      ((hg.clm_apply hv').clm_apply hv') hpos.ne').smul hv')
  have hpos : 0 < g s (u s) (u s) := by rw [hu]; exact hp w hw'
  have hn : ∀ᶠ t in 𝓝 s, 0 < g t (u t) (u t) := by
    have hc := (smooth_g.self_of_nhds.continuousAt.clm_apply
      smooth_u.self_of_nhds.continuousAt).clm_apply smooth_u.self_of_nhds.continuousAt
    exact hc.eventually (lt_mem_nhds hpos)
  let n (t : ℝ) := (Real.sqrt (g t (u t) (u t)))⁻¹ • u t
  refine ⟨n,?_⟩
  filter_upwards [smooth_g,smooth_u,hd,hn] with t hg hu' hd' hn'
  have hu₀ : g t (v t) (u t) = 0 := by
    unfold u
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hd'.ne',sub_self]
  have hroot := Real.sqrt_pos_of_pos hn'
  refine ⟨(((hg.clm_apply hu').clm_apply hu').sqrt hn'.ne').inv hroot.ne' |>.smul hu',?_,?_⟩
  · change g t (v t) (n t) = 0
    rw [show n t = _ from rfl,map_smul,hu₀,smul_zero]
  change g t (n t) (n t) = 1
  unfold n
  rw [map_smul,map_smul]
  change (Real.sqrt (g t (u t) (u t)))⁻¹ *
    ((Real.sqrt (g t (u t) (u t)))⁻¹ * g t (u t) (u t)) = 1
  rw [← mul_assoc,
    ← sq,inv_pow,Real.sq_sqrt hn'.le,inv_mul_cancel₀ hn'.ne']

end BKP.Tube
