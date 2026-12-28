module
public import BKP.TubeBase

/-!
# 局部测地坐标的初速度

端点方程在静止解处的线性化是恒等。这使得起点和初速度能够替代起点和终点
作为一组光滑局部参数。保留距离及其关于起点的第一变分，以辨认同一条法线。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Velocity BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)

section Initial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Endpoint.Tensor

def headL : (E × C(I,E)) →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E C(I,E)).prod
    ((ContinuousLinearMap.fst ℝ E C(I,E)) + velAt 0)

lemma headL_apply (z : E × C(I,E)) : headL z = (z.1, z.1 + z.2 0) := rfl

lemma head_target (p : E × E) : headL (target p) = p := by
  rw [headL_apply]
  simp [target]

variable [CompleteSpace E] {m : Endpoint.Tensor E} {a : E}

local instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (Form E) := inferInstance
local instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (Form E) := inferInstance

set_option synthInstance.maxHeartbeats 90000 in
/-- 在常值解处参数变换 (x,y) ↦ (x,x+v(0)) 的导数为恒等。 -/
theorem initial_data {A : E ≃L[ℝ] Endpoint.Dual E} (hA : (A : E →L[ℝ] Endpoint.Dual E) = m.g a) :
    ∃ f : E × E → E × C(I,E), (∀ᶠ x in 𝓝 a, f (x,x) = (x,0)) ∧
      (∀ᶠ p in 𝓝 (a,a), ContDiffAt ℝ ∞ f p ∧ m.Solves p (f p)) ∧
      HasStrictFDerivAt (headL ∘ f)
        ((ContinuousLinearEquiv.refl ℝ (E × E)) : _ →L[ℝ] _) (a,a) := by
  let F := m.equation a A
  have hF := m.equation_deriv a A
  let G := hF.localInverse F (ContinuousLinearEquiv.refl ℝ _) (a,0)
  have hi := Rounding.inverse_regular hF
    (Eventually.of_forall fun z => (m.smooth_equation a A).contDiffAt)
  have he (x : E) : target (x,x) = F (x,0) := by
    have hdef : m.defect a (x,0) = 0 := by
      have hf : m.force (x,0) = 0 := map_zero _
      unfold defect
      rw [hf]
      simp
    simp only [target,F,equation,hdef,map_zero,add_zero,sub_self]
  have ht : Tendsto target (𝓝 (a,a)) (𝓝 (F (a,0))) := by
    rw [← he]
    exact smooth_target.continuous.continuousAt
  refine ⟨G ∘ target,?_,?_,?_⟩
  · have hc : Tendsto (fun x : E => (x,(0:C(I,E)))) (𝓝 a) (𝓝 (a,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hc.eventually hF.eventually_left_inverse] with x hx
    rw [Function.comp_apply,he]
    exact hx
  · filter_upwards [ht.eventually hi,ht.eventually hF.eventually_right_inverse] with u hu hq
    exact ⟨hu.1.comp u smooth_target.contDiffAt,m.equation_solves hA u _ hq⟩
  have hg : HasFDerivAt G (ContinuousLinearMap.id ℝ _) (target (a,a)) := by
    rw [he]
    exact hF.to_localInverse.hasFDerivAt
  have hsg : ContDiffAt ℝ ∞ G (target (a,a)) := by
    rw [he]
    exact hi.self_of_nhds.1
  have hh : ContDiff ℝ ∞ (headL (E := E)) := by fun_prop
  have hd : HasFDerivAt (headL (E := E)) headL (G (target (a,a))) :=
    ContinuousLinearMap.hasFDerivAt _
  have hsd := hh.contDiffAt.comp (a,a) (hsg.comp (a,a) smooth_target.contDiffAt)
  apply hsd.hasStrictFDerivAt _ (by simp)
  have eq : headL ∘ (target (E := E)) = id := funext head_target
  have ht' := (smooth_target.differentiable (by simp) (a,a)).hasFDerivAt
  have hl : HasFDerivAt (headL (E := E)) headL (target (a,a)) :=
    ContinuousLinearMap.hasFDerivAt _
  have hf := hl.comp (a,a) ht'
  rw [eq] at hf
  have hcl := hf.unique (hasFDerivAt_id (𝕜 := ℝ) (a,a))
  convert hd.comp (a,a) (hg.comp (a,a) ht') using 1
  exact hcl.symm

end Initial

section Geometry
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

abbrev point (x : M) := extChartAt J₀ x x
abbrev diag (x : M) := (point x,point x)
abbrev chartSq (x : M) := Pair.squareDistance (extChartAt J₀ x).symm

/-- F(u,y)=(u,u+v)，v 为从 u 到 y 的初速度。G 局部反演 F。
    保留“初速度 = F 的第二分量减去起点”的线性记号，使两个微分都是恒等。 -/
structure Jet (x : M) where
  m : Endpoint.Tensor Plane
  F : Plane × Plane → Plane × Plane
  G : Plane × Plane → Plane × Plane
  dF : HasFDerivAt F (ContinuousLinearMap.id ℝ _) (diag x)
  dG : HasFDerivAt G (ContinuousLinearMap.id ℝ _) (diag x)
  smooth : ∀ᶠ p in 𝓝 (diag x), ContDiffAt ℝ ∞ F p ∧ ContDiffAt ℝ ∞ G p
  inv : ∀ᶠ p in 𝓝 (diag x), F (G p) = p ∧ (G p).1 = p.1
  zero : ∀ᶠ a in 𝓝 (point x), F (a,a) = (a,a) ∧ G (a,a) = (a,a)
  positive : ∀ᶠ a in 𝓝 (point x), Pull x m a ∧
    (∀ v w : Plane, m.g a v w = m.g a w v) ∧
    (∀ v : Plane, v ≠ 0 → 0 < m.g a v v)
  law : ∀ᶠ p in 𝓝 (diag x),
    ContDiffAt ℝ ∞ (chartSq x) p ∧
    chartSq x p = m.g p.1 ((F p).2-p.1) ((F p).2-p.1) ∧
    ∀ w : Plane, fderiv ℝ (chartSq x) p (w,0) = -2 * m.g p.1 ((F p).2-p.1) w

omit [IsManifold J₀ ∞ M] in
lemma positive_form {x : M} {a : Plane} {m : Endpoint.Tensor Plane}
    (h : Pull x m a) (hi : (m.g a).IsInvertible)
    (hc : ∀ v w : Plane, (m.g a v w)^2 ≤ m.g a v v * m.g a w w) :
    ∀ v : Plane, v ≠ 0 → 0 < m.g a v v := by
  intro v hv
  have hn : 0 ≤ m.g a v v := by rw [h.2]; exact sq_nonneg _
  apply hn.lt_of_ne
  intro he
  have hz : m.g a v = 0 := by
    ext w
    have hs := hc v w
    rw [← he,zero_mul] at hs
    exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
  obtain ⟨A,hA⟩ := hi
  rw [← hA] at hz
  exact hv (A.injective (hz.trans (map_zero A).symm))

variable [IsRiemannianManifold J₀ M]

set_option maxHeartbeats 480000 in
/-- 初速度表示距离平方及在第一个端点的偏导。 -/
theorem velocity_law (x : M) {m : Endpoint.Tensor Plane}
    (hpush : ∀ᶠ y in 𝓝 x, Push x m y)
    (hpull : ∀ᶠ a in 𝓝 (point x), Pull x m a ∧
      ((m.g a).IsInvertible ∧ ∀ v w, m.g a v w = m.g a w v) ∧
      ∀ v w : Plane, (m.g a v w)^2 ≤ m.g a v v * m.g a w w)
    {f : Plane × Plane → Plane × C(I,Plane)}
    (hdiag : ∀ᶠ a in 𝓝 (point x), f (a,a) = (a,0))
    (hsol : ∀ᶠ p in 𝓝 (diag x), ContDiffAt ℝ ∞ f p ∧ m.Solves p (f p)) :
    ∀ᶠ p in 𝓝 (diag x), ContDiffAt ℝ ∞ (chartSq x) p ∧
      chartSq x p = m.g p.1 ((f p).2 0) ((f p).2 0) ∧
      ∀ w : Plane, fderiv ℝ (chartSq x) p (w,0) = -2 * m.g p.1 ((f p).2 0) w := by
  let W := m.energy ∘ f
  have hzero : ∀ᶠ a in 𝓝 (point x), W (a,a) = 0 := by
    filter_upwards [hdiag] with a ha
    simp [W,ha,Endpoint.Tensor.energy,Endpoint.Tensor.kinetic]
  have hpos : Tendsto (pos ∘ f) (𝓝 (diag x)) (𝓝 (constL (point x))) := by
    have hc := (smooth_pos.continuous.continuousAt.comp hsol.self_of_nhds.1.continuousAt).tendsto
    rw [Function.comp_apply,show f (diag x) = _ from hdiag.self_of_nhds,pos_rest] at hc
    exact hc
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hpull
  have near : ∀ᶠ p in 𝓝 (diag x), (∀ t : I, Pull x m (pos (f p) t)) ∧
      m.Regular (f p) := by
    filter_upwards [hpos.eventually (Metric.ball_mem_nhds _ hr)] with p hp
    have hm (t : I) : dist (pos (f p) t) (point x) < r :=
      (ContinuousMap.dist_apply_le_dist (f := pos (f p)) (g := constL (point x)) t).trans_lt hp
    exact ⟨fun t => (hb (hm t)).1,fun t => (hb (hm t)).2.1.1,fun t => (hb (hm t)).2.1.2⟩
  have hs : ∀ᶠ p in 𝓝 (diag x), ∀ᶠ u in 𝓝 p, m.Solves u (f u) :=
    eventually_eventually_nhds.mpr (hsol.mono (fun _ h => h.2))
  have hcal : ∀ᶠ p in 𝓝 (diag x), Calibrated m W p ∧
      dist ((extChartAt J₀ x).symm p.1) ((extChartAt J₀ x).symm p.2) ≤ Real.sqrt (W p) := by
    have h₂ : Tendsto Prod.snd (𝓝 (diag x)) (𝓝 (point x)) := continuousAt_snd
    filter_upwards [hsol,near,hs,h₂.eventually hpull] with p hp hr' hs' hy
    have hc (t : I) : Pull x m (pos (f p) t) ∧ W p =
        m.g (pos (f p) t) ((f p).2 t) ((f p).2 t) := ⟨hr'.1 t,hp.2.energy_eq hr'.2 t⟩
    have hkey : W p = m.g p.2 ((f p).2 1) ((f p).2 1) := by
      have hh := (hc 1).2
      rwa [hp.2.right] at hh
    have hnonneg : 0 ≤ W p := by rw [hkey,hy.1.2]; exact sq_nonneg _
    refine ⟨⟨m.smooth_energy.contDiffAt.comp p hp.1,hnonneg,?_⟩,?_⟩
    · intro v
      have hcs := hy.2.2 ((f p).2 1) v
      have hd : fderiv ℝ W p (0,v) = 2 * m.g p.2 ((f p).2 1) v := by
        unfold W
        rw [Endpoint.Tensor.endpoint_derivative hs' hr'.2 (hp.1.differentiableAt (by simp)),
          m.momentum_apply,hp.2.right]
        simp
      rw [hd,hkey,mul_pow]
      linarith
    have h := upper (m := m) x (f p) (W p) hc
    rw [hp.2.left,hp.2.right] at h
    exact h
  have hlo := lower x hpush hzero (hcal.mono (fun _ h => h.1))
  have he : chartSq x =ᶠ[𝓝 (diag x)] W := by
    filter_upwards [hcal,hlo] with p h h'
    unfold chartSq Pair.squareDistance
    rw [le_antisymm h.2 h',Real.sq_sqrt h.1.nonneg]
  filter_upwards [hsol,near,hs,eventually_eventually_nhds.mpr he] with p hp hr' hs' he'
  refine ⟨(m.smooth_energy.contDiffAt.comp p hp.1).congr_of_eventuallyEq he',?_,?_⟩
  · rw [show chartSq x p = m.energy (f p) from he'.self_of_nhds,
      hp.2.energy_eq hr'.2 0,pos_zero,hp.2.left]
  intro w
  change chartSq x =ᶠ[𝓝 p] W at he'
  rw [he'.fderiv_eq]
  unfold W
  rw [Endpoint.Tensor.endpoint_derivative hs' hr'.2 (hp.1.differentiableAt (by simp)),
    m.momentum_apply,m.momentum_apply,pos_zero,hp.2.left]
  simp

variable [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

theorem jet (x : M) : Nonempty (Jet x) := by
  obtain ⟨m,hpush,hpull⟩ := metric_field x
  obtain ⟨A,hA⟩ := hpull.self_of_nhds.2.1.1
  obtain ⟨f,hdiag,hsol,hd⟩ := initial_data hA
  let F := headL ∘ f
  let G := hd.localInverse F (ContinuousLinearEquiv.refl ℝ _) (diag x)
  have hf : ∀ᶠ p in 𝓝 (diag x), ContDiffAt ℝ ∞ F p := by
    have h : ContDiff ℝ ∞ (headL (E := Plane)) := by fun_prop
    exact hsol.mono (fun p hp => h.contDiffAt.comp p hp.1)
  have hrest : ∀ᶠ a in 𝓝 (point x), F (a,a) = (a,a) := by
    filter_upwards [hdiag] with a ha
    rw [show F (a,a) = _ from headL_apply (f (a,a)),ha]
    simp
  have he : F (diag x) = diag x := hrest.self_of_nhds
  have hg := Rounding.inverse_regular hd hf
  change ∀ᶠ p in 𝓝 (F (diag x)), ContDiffAt ℝ ∞ G p ∧ _ at hg
  rw [he] at hg
  have hinv : ∀ᶠ p in 𝓝 (diag x), F (G p) = p := by
    have h : ∀ᶠ p in 𝓝 (F (diag x)), F (G p) = p := hd.eventually_right_inverse
    rwa [he] at h
  have h₀ : G (diag x) = diag x := by
    have h : G (F (diag x)) = diag x := hd.localInverse_apply_image
    rwa [he] at h
  have ht : Tendsto G (𝓝 (diag x)) (𝓝 (diag x)) := by
    have h := hg.self_of_nhds.1.continuousAt.tendsto
    rwa [h₀] at h
  have hdG : HasFDerivAt G (ContinuousLinearMap.id ℝ _) (diag x) := by
    have h : HasFDerivAt G (ContinuousLinearMap.id ℝ _) (F (diag x)) :=
      hd.to_localInverse.hasFDerivAt
    rwa [he] at h
  refine ⟨⟨m,F,G,hd.hasFDerivAt,hdG,hf.and (hg.mono (fun _ h => h.1)),?_,?_,?_,?_⟩⟩
  · filter_upwards [hinv,ht.eventually hsol] with p h hp
    exact ⟨h,hp.2.left.symm.trans (congrArg Prod.fst h)⟩
  · have hp : Tendsto (fun u : Plane => (u,u)) (𝓝 (point x)) (𝓝 (diag x)) :=
      tendsto_id.prodMk_nhds tendsto_id
    filter_upwards [hrest,hp.eventually hd.eventually_left_inverse] with u hu hi
    exact ⟨hu,(congrArg G hu.symm).trans hi⟩
  · exact hpull.mono (fun _ h => ⟨h.1,h.2.1.2,positive_form h.1 h.2.1.1 h.2.2⟩)
  filter_upwards [velocity_law x hpush hpull hdiag hsol,hsol] with p h hp
  have hx : (F p).2 - p.1 = (f p).2 0 := by
    rw [show F p = _ from headL_apply (f p)]
    simp only [hp.2.left,add_sub_cancel_left]
  rw [hx]
  exact h

end Geometry
end BKP.Tube
