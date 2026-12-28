module
public import BKP.TubeFoot

/-!
# 局部管状坐标

在法向初速度 r n(t) 上求测地终点，得到以弧参数和横向距离为坐标的
局部微分同胚。用中心点的微分控制管状映射的一阶度量。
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

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {U : ℝ × ℝ → M}

lemma chart_diffeo (x : M) {W : ℝ × ℝ → Plane} {z : ℝ × ℝ}
    (hw : ∀ᶠ a in 𝓝 z, ContDiffAt ℝ ∞ W a)
    (h₀ : W z = point x) (hi : Function.Injective (fderiv ℝ W z)) :
    ∀ᶠ a in 𝓝 z, DiffeoAt ((extChartAt J₀ x).symm ∘ W) a := by
  have he : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Plane := by simp [Plane]
  have hb : Function.Bijective (fderiv ℝ W z) := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ W z).toLinearMap) he).mp hi⟩
  have hinv : ∀ᶠ a in 𝓝 z, fderiv ℝ W a ∈
      range (ContinuousLinearEquiv.toContinuousLinearMap :
        ((ℝ × ℝ) ≃L[ℝ] Plane) → (ℝ × ℝ) →L[ℝ] Plane) := by
    apply (hw.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    apply ContinuousLinearEquiv.isOpen.eventually_mem
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ W z)
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2),rfl⟩
  have ht : W z ∈ (chartAt Plane x).target := by
    rw [h₀]
    exact (chartAt Plane x).map_source (mem_chart_source _ _)
  filter_upwards [hw,hinv,hw.self_of_nhds.continuousAt.eventually
    ((chartAt Plane x).open_target.mem_nhds ht)] with a ha hai hat
  obtain ⟨L,hL⟩ := hai
  have hd : HasFDerivAt W (L : (ℝ × ℝ) →L[ℝ] Plane) a := by
    rw [hL]
    exact (ha.differentiableAt (by simp)).hasFDerivAt
  have hs := ha.hasStrictFDerivAt hd (by simp)
  let e := hs.toOpenPartialHomeomorph W
  have hsrc : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have htar : W a ∈ e.target := e.map_source hsrc
  have hsym : ContDiffAt ℝ ∞ e.symm (W a) := by
    apply e.contDiffAt_symm (f₀' := L) htar
    · rw [show e.symm (W a) = a from e.left_inv hsrc]; exact hd
    · rw [show e.symm (W a) = a from e.left_inv hsrc]; exact ha
  have ha' : W a ∈ (extChartAt J₀ x).target := by
    rw [extChartAt_target,ModelWithCorners.range_eq_univ,inter_univ]
    exact hat
  have hf : ContMDiffAt J₀ J₀ ∞ (extChartAt J₀ x).symm (W a) := by
    apply (contMDiffWithinAt_extChartAt_symm_range x ha').contMDiffAt
    rw [ModelWithCorners.range_eq_univ]
    exact univ_mem
  refine ⟨hf.comp _ (contMDiffAt_iff_contDiffAt.mpr ha),
    e.trans (chartAt Plane x).symm,⟨hsrc,hat⟩,EventuallyEq.rfl,?_⟩
  have hg : ContMDiffAt J₀ J₀ ∞ (extChartAt J₀ x) ((extChartAt J₀ x).symm (W a)) :=
    contMDiffAt_extChartAt' ((chartAt Plane x).map_target hat)
  exact (contMDiffAt_iff_contDiffAt.mpr hsym).comp_of_eq hg
    ((extChartAt J₀ x).right_inv ha')

/-- 法足是距离临界点，横坐标的绝对值即相对于法足的距离。 -/
def Geom (c : Seam.Loop M) (U : ℝ × ℝ → M) (z : ℝ × ℝ) : Prop :=
  DiffeoAt U z ∧ dist (run c.path z.1) (U z) = |z.2| ∧ Critical c z.1 (U z)

def GoodAt (c : Seam.Loop M) (U : ℝ × ℝ → M) (s : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (s,(0:ℝ)), Geom c U z

omit [IsManifold J₀ ∞ M] in
lemma GoodAt.center (h : GoodAt c U s) : U (s,0) = run c.path s := by
  apply Eq.symm
  apply dist_eq_zero.mp
  exact h.self_of_nhds.2.1.trans (abs_zero)

omit [IsManifold J₀ ∞ M] in
lemma GoodAt.near (h : GoodAt c U s) : ∀ᶠ t in 𝓝 s, GoodAt c U t :=
  (continuousAt_id.prodMk_nhds continuousAt_const).eventually (eventually_eventually_nhds.mpr h)

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

def NormalAt (U : ℝ × ℝ → M) (s : ℝ) : Prop :=
  ‖mfderiv J₂ J₀ U (s,0) (0,1)‖ = 1 ∧
    ⟪mfderiv J₂ J₀ U (s,0) (1,0),mfderiv J₂ J₀ U (s,0) (0,1)⟫ = 0

def shoot (q n : ℝ → Plane) (z : ℝ × ℝ) := (q z.1,q z.1 + z.2 • n z.1)

def target (j : Jet x) (q n : ℝ → Plane) (z : ℝ × ℝ) := (j.G (shoot q n z)).2

omit [IsManifold J₀ ∞ M] in
lemma target_linear (j : Jet x) {q n : ℝ → Plane} (hq : DifferentiableAt ℝ q s)
    (hn : DifferentiableAt ℝ n s) (hx : q s = point x) (u : ℝ × ℝ) :
    fderiv ℝ (target j q n) (s,0) u = u.1 • deriv q s + u.2 • n s := by
  have he : shoot q n (s,0) = diag x := by simp [shoot,hx,diag]
  have hd := hq.hasDerivAt.hasFDerivAt.comp (s,(0:ℝ)) hasFDerivAt_fst
  have hd' := hn.hasDerivAt.hasFDerivAt.comp (s,(0:ℝ)) hasFDerivAt_fst
  have hG := j.dG
  rw [← he] at hG
  have hy := (hG.comp _ (hd.prodMk (hd.add (hasFDerivAt_snd.smul hd')))).snd
  change fderiv ℝ (fun z => ((j.G ∘ shoot q n) z).2) (s,0) u = _
  rw [hy.fderiv]
  simp

omit [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)] in
lemma basis_injective {g : Form Plane} {v n : Plane} {A : ℝ × ℝ →L[ℝ] Plane}
    (h : ∀ u : ℝ × ℝ, A u = u.1 • v + u.2 • n) (hv : 0 < g v v) (ho : g v n = 0)
    (hn : g n n = 1) : Function.Injective A := by
  apply (injective_iff_map_eq_zero A).mpr
  intro u hu
  rw [h] at hu
  have hu₁ := congrArg (g v) hu
  simp [ho] at hu₁
  have he := hu₁.resolve_right hv.ne'
  rw [he,zero_smul,zero_add] at hu
  have hu₂ := congrArg (g n) hu
  simp [hn] at hu₂
  exact Prod.ext he hu₂

lemma norm_law (j : Jet x) {Y : ℝ × ℝ → Plane}
    (ht : ContDiffAt ℝ ∞ Y (s,0)) (he : Y (s,0) = point x) (u : ℝ × ℝ) :
    ‖mfderiv J₂ J₀ ((extChartAt J₀ x).symm ∘ Y) (s,0) u‖ ^ 2 =
      j.m.g (point x) (fderiv ℝ Y (s,0) u) (fderiv ℝ Y (s,0) u) := by
  have hl : Pull x j.m (Y (s,0)) := by rw [he]; exact j.positive.self_of_nhds.1
  have hf : ContMDiffAt J₀ J₀ ∞ (extChartAt J₀ x).symm (Y (s,0)) := by
    apply (contMDiffWithinAt_extChartAt_symm_range x hl.1).contMDiffAt
    rw [ModelWithCorners.range_eq_univ]
    exact univ_mem
  have hd := (contMDiffAt_iff_contDiffAt.mpr ht).mdifferentiableAt (by simp)
  rw [← he,hl.2,ModelWithCorners.range_eq_univ,mfderivWithin_univ,
    mfderiv_comp _ (hf.mdifferentiableAt (by simp)) hd,mfderiv_eq_fderiv]
  rfl

lemma normal_at (j : Jet x) {Y : ℝ × ℝ → Plane}
    (ht : ContDiffAt ℝ ∞ Y (s,0)) (he : Y (s,0) = point x)
    {v n : Plane} (h : ∀ u : ℝ × ℝ, fderiv ℝ Y (s,0) u = u.1 • v + u.2 • n)
    (ho : j.m.g (point x) v n = 0) (hn : j.m.g (point x) n n = 1) :
    NormalAt ((extChartAt J₀ x).symm ∘ Y) s := by
  have h₁ := norm_law j ht he (1,0)
  have h₂ := norm_law j ht he (0,1)
  have h₃ := norm_law j ht he ((1,0)+(0,1))
  have ho' := (j.positive.self_of_nhds.2.1 n v).trans ho
  simp only [h,map_add,zero_smul,one_smul,zero_add,add_zero,Prod.fst_add,Prod.snd_add,
    norm_add_sq_real,hn] at h₁ h₂ h₃
  have hs : (j.m.g (point x) v + j.m.g (point x) n) v +
      (j.m.g (point x) v + j.m.g (point x) n) n = j.m.g (point x) v v + 1 := by
    change (j.m.g (point x) v v + j.m.g (point x) n v) + (j.m.g (point x) v n + j.m.g (point x) n n) = _
    rw [ho,ho',hn,zero_add,add_zero]
  rw [hs] at h₃
  constructor
  · exact (sq_eq_one_iff.mp h₂).resolve_right (by exact ne_of_gt (by
      linarith [norm_nonneg (mfderiv J₂ J₀ ((extChartAt J₀ x).symm ∘ Y) (s,0) (0,1))]))
  · linarith

theorem jet_tube (j : Jet x) (h : run c.path s = x) :
    ∃ U : ℝ × ℝ → M, GoodAt c U s ∧ NormalAt U s := by
  obtain ⟨n,hn⟩ := frame j h
  let q := coord c x
  let Y := target j q n
  let U := (extChartAt J₀ x).symm ∘ Y
  have hx : q s = point x := coord_center h
  have ht : Tendsto Prod.fst (𝓝 (s,(0:ℝ))) (𝓝 s) := continuousAt_fst
  have hq := smooth_coord h
  have he : shoot q n (s,0) = diag x := by simp [shoot,hx,diag]
  have hp : ∀ᶠ z in 𝓝 (s,(0:ℝ)), ContDiffAt ℝ ∞ (shoot q n) z := by
    filter_upwards [ht.eventually hq,ht.eventually hn] with z hq' hn'
    have hf := hq'.comp z (contDiffAt_fst (F := ℝ))
    exact hf.prodMk (hf.add (contDiffAt_snd.smul (hn'.1.comp z contDiffAt_fst)))
  have hp' : Tendsto (shoot q n) (𝓝 (s,0)) (𝓝 (diag x)) := by
    rw [← he]; exact hp.self_of_nhds.continuousAt
  have hy : ∀ᶠ z in 𝓝 (s,(0:ℝ)), ContDiffAt ℝ ∞ Y z := by
    filter_upwards [hp,hp'.eventually j.smooth] with z hz ha
    exact (ha.2.comp z hz).snd
  have hy₀ : Y (s,0) = point x := by
    unfold Y target
    rw [he,diag,j.zero.self_of_nhds.2]
  have hd : ∀ u : ℝ × ℝ, fderiv ℝ Y (s,0) u = u.1 • deriv q s + u.2 • n s :=
    target_linear j (hq.self_of_nhds.differentiableAt (by simp))
      (hn.self_of_nhds.1.differentiableAt (by simp)) hx
  have hc := hn.self_of_nhds.2
  rw [coord_center h] at hc
  have hi := basis_injective hd (j.positive.self_of_nhds.2.2 _ (speed_coord h)) hc.1 hc.2
  refine ⟨U,?_,normal_at j hy.self_of_nhds hy₀ hd hc.1 hc.2⟩
  have ht' : Tendsto Y (𝓝 (s,0)) (𝓝 (point x)) := by
    rw [← hy₀]; exact hy.self_of_nhds.continuousAt
  have hu : Tendsto (q ∘ Prod.fst) (𝓝 (s,(0:ℝ))) (𝓝 (point x)) := by
    rw [← hx]; exact hq.self_of_nhds.continuousAt.tendsto.comp ht
  have hr : ∀ᶠ t in 𝓝 s, (extChartAt J₀ x).symm (q t) = run c.path t := by
    have hm : run c.path s ∈ (extChartAt J₀ x).source := by rw [h]; simp
    filter_upwards [(run_continuous c.path).continuousAt.eventually
      (by rw [extChartAt_source] at hm ⊢; exact (chartAt _ _).open_source.mem_nhds hm :
        (extChartAt J₀ x).source ∈ 𝓝 (run c.path s))] with t ht''
    exact (extChartAt J₀ x).left_inv ht''
  filter_upwards [chart_diffeo x hy hy₀ hi,hp'.eventually j.inv,
    (hu.prodMk_nhds ht').eventually j.law,ht.eventually hn,ht.eventually hr,
    (ht.prodMk_nhds ht').eventually (critical_iff j h),hu.eventually j.positive]
    with z hf hg hl hn' hr' hcr hpos
  simp only [Function.comp_apply] at hl hpos
  have heq : (j.F (q z.1,Y z)).2 - q z.1 = z.2 • n z.1 := by
    have hpz : (q z.1,Y z) = j.G (shoot q n z) := Prod.ext hg.2.symm rfl
    rw [hpz,hg.1]
    exact add_sub_cancel_left _ _
  refine ⟨hf,?_,hcr.mpr ?_⟩
  · have hl' : dist (run c.path z.1) (U z) ^ 2 = z.2 ^ 2 := by
      rw [← hr']
      change chartSq x (q z.1,Y z) = _
      rw [hl.2.1]
      rw [heq,map_smul,map_smul]
      change z.2 * (z.2 * j.m.g (q z.1) (n z.1) (n z.1)) = _
      rw [show j.m.g (q z.1) (n z.1) (n z.1) = 1 from hn'.2.2,mul_one,sq]
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (hl'.trans (sq_abs _).symm)
  change j.m.g (q z.1) ((j.F (q z.1,Y z)).2 - q z.1) (deriv q z.1) = 0
  rw [heq,map_smul]
  change z.2 * j.m.g (q z.1) (n z.1) (deriv q z.1) = 0
  rw [hpos.2.1,show j.m.g (q z.1) (deriv q z.1) (n z.1) = 0 from hn'.2.1,mul_zero]

variable [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

theorem local_tube (c : Seam.Loop M) (s : ℝ) :
    ∃ U : ℝ × ℝ → M, GoodAt c U s ∧ NormalAt U s :=
  (jet (run c.path s)).elim (fun j => jet_tube j rfl)

end BKP.Tube
