module

public import BKP.PaperSurfaceCapped
public import BKP.PaperSurfaceKernel
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle

/-!
# 展开稿引理 13 的封帽核

把与 N 相交的开接缝邻域径向收缩到边界圈，直接计算模二封帽核。
-/

@[expose] public noncomputable section

namespace BKP.PaperSurface

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped NNReal Real
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


open Tube Coarea Rounding

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] {A : Finset (Seam.Loop M)} (S : System A)

/-- 开帽图中的 N 部分为贴着单位圆的半开环带。沿半径向内推到单位圆。
同伦全程留在 N，故给出 N 自己同调中的等式。 -/
theorem retract_rim (a : S.Side) {x : ↥S.bottom} (p : Path x x)
    (hp : ∀ t, (p t).val ∈ (S.attach_chart a).target) :
    ∃ (y : ↥S.bottom) (q : Path y y), (∀ t, (q t).val ∈ frontier (S.hat a)) ∧
      loopClass F₂ p = loopClass F₂ q := by
  let e := S.attach_chart a
  let f := fun s : I => e.symm (p s).val
  have hf : Continuous f := e.continuousOn_symm.comp_continuous
    (continuous_subtypeVal.comp p.continuous) hp
  have hm (t : I) : f t ∈ S.patch a := e.map_target (hp t)
  have hr (t : I) : 1 ≤ rad (f t) :=
    (S.bottom_at a (hm t)).mp (by
      change e (e.symm (p t).val) ∈ S.bottom
      rw [e.right_inv (hp t)]
      exact (p t).property)
  have hn (t : I) : rad (f t) ≠ 0 := (zero_lt_one.trans_le (hr t)).ne'
  let g := fun z : I × I => (1 - (z.1:ℝ) + z.1 / rad (f z.2)) • f z.2
  have hg : Continuous g :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
      ((continuous_subtypeVal.comp continuous_fst).div
        (rad_cont.comp (hf.comp continuous_snd)) (fun z => hn z.2))).smul
          (hf.comp continuous_snd)
  have he (z : I × I) : rad (g z) = (1 - (z.1:ℝ)) * rad (f z.2) + z.1 := by
    have hu : 0 ≤ 1 - (z.1:ℝ) + z.1 / rad (f z.2) :=
      add_nonneg (sub_nonneg.mpr z.1.property.2) (div_nonneg z.1.property.1 (rad_nonneg _))
    have hh : rad (g z) = (1 - (z.1:ℝ) + z.1 / rad (f z.2)) * rad (f z.2) := by
      apply (sq_eq_sq₀ (rad_nonneg _) (mul_nonneg hu (rad_nonneg _))).mp
      rw [rad_sq,mul_pow,rad_sq]
      simp [g,Polar.sq,mul_pow,mul_add]
    rw [hh,add_mul,div_mul_cancel₀ _ (hn z.2)]
  have hlo (z : I × I) : 1 ≤ rad (g z) := by
    rw [he]
    nlinarith [hr z.2,z.1.property.2]
  have hm' (z : I × I) : g z ∈ S.patch a := by
    apply ((S.height_mono a).monotone _).trans_lt (hm z.2)
    rw [he]
    nlinarith [hr z.2,z.1.property.1]
  let H : C(I × I,↥S.bottom) := ⟨_,((S.attach_cont a).comp_continuous hg hm').subtype_mk
    (fun z => (S.bottom_at a (hm' z)).mpr (hlo z))⟩
  have h (t : I) : H (t,0) = H (t,1) := by
    apply Subtype.ext
    change S.attach a (g (t,0)) = S.attach a (g (t,1))
    simp [g,f]
  let q : Path (H (1,0)) (H (1,0)) :=
    ⟨⟨fun t => H (1,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      rfl,(h 1).symm⟩
  refine ⟨_,q,?_,free_homotopy F₂ H ?_ (fun _ => rfl) h⟩
  · intro t
    rw [S.hat_frontier]
    refine ⟨g (1,t),show rad (g (1,t)) = 1 by simp [he],rfl⟩
  intro t
  apply Subtype.ext
  change e (g (0,t)) = (p t).val
  simpa [f,g] using e.right_inv (hp t)


section Circle

variable {X : Type*} [MetricSpace X] {x y : X}

/-- 单圈的任意走法所给的类，都在绕一次的类的线性张成中。先沿
ℝ → ℝ/ℤ 提升。若一个泛函在绕一次时为零，它在实轴上的原函数就以 1 为周期。 -/
theorem in_circle {c : Path x x} (hc : Rounding.Simple c) (p : Path y y)
    (hp : ∀ t, p t ∈ range c) :
    loopClass F₂ p ∈ Submodule.span F₂ {loopClass F₂ c} := by
  by_contra hn
  obtain ⟨L,hp',hL⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨E,hE⟩ := LinearMap.exists_extend L
  have hce : E (edge F₂ c.toContinuousMap) = 0 := by
    have h := LinearMap.mem_ker.mp (hL (Submodule.subset_span (Set.mem_singleton _)))
    rw [← hE] at h
    exact h
  let F : C(ℝ,X) := ⟨run c, run_continuous c⟩
  have hnull {a : ℝ} (q : Path a a) (_ : ∀ t, q t ∈ (univ : Set ℝ)) :
      (E.comp (pushChains F₂ F)) (edge F₂ q.toContinuousMap) = 0 := by
    let H : C(I × I,ℝ) := ⟨fun z => (1 - (z.1:ℝ)) * q z.2,by fun_prop⟩
    have he : loopClass F₂ q = loopClass F₂ (Path.refl (0:ℝ)) := by
      apply free_homotopy F₂ H
      · intro t
        simp [H]
      · intro t
        simp [H]
      intro t
      simp [H]
    have hz : edge F₂ q.toContinuousMap = 0 :=
      (congrArg Subtype.val he).trans (constant_edge F₂ (0:ℝ))
    rw [hz,map_zero]
  obtain ⟨g,hg⟩ := primitive_on univ (E.comp (pushChains F₂ F)) hnull
  have hd {a b : ℝ} (q : Path a b) :
      E (edge F₂ (F.comp q.toContinuousMap)) = g b - g a := by
    simpa only [LinearMap.comp_apply,push_edge] using hg q (fun _ => mem_univ _)
  have he : F.comp (Path.segment (0:ℝ) 1).toContinuousMap = c.toContinuousMap := by
    ext t
    change run c (Path.segment (0:ℝ) 1 t) = c t
    simpa [Path.segment_apply,AffineMap.lineMap_apply] using run_eq c t
  have h₀ : g 1 = g 0 := sub_eq_zero.mp ((hd _).symm.trans (by rw [he,hce]))
  have hperiod : Periodic g 1 := by
    intro a
    let q := Path.segment (0:ℝ) a
    let q' := q.map (f := fun t => t + 1) (continuous_id.add continuous_const)
    have hs : F.comp q'.toContinuousMap = F.comp q.toContinuousMap := by
      ext t
      change run c (q t + 1) = run c (q t)
      apply run_congr
      rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    have h : g (a+1) - g (0+1) = g a - g 0 :=
      (hd q').symm.trans (by rw [hs,hd])
    rw [zero_add,h₀] at h
    simpa only [sub_add_cancel] using congrArg (· + g 0) h
  choose ξ hξ using hp
  let w : I → Rounding.Circle := fun t => ((ξ t:ℝ) : Rounding.Circle)
  have hw (t : I) : loop c (w t) = p t := (run_eq c (ξ t)).trans (hξ t)
  have hwc : Continuous w :=
    ((loop_continuous c).isClosedEmbedding hc).isEmbedding.continuous_iff.mpr
      (by rw [show loop c ∘ w = p from funext hw]; exact p.continuous)
  have hcov := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨u,hu,_⟩ := hcov.exists_path_lifts ⟨w,hwc⟩ (ξ 0:ℝ) rfl
  have hw' (t : I) : ((u t:ℝ) : Rounding.Circle) = w t := congrFun hu t
  have h1 : g (u 1) = g (u 0) := by
    have ht : w 1 = w 0 := hc ((hw 1).trans (by rw [p.target,← p.source,hw]))
    simpa only [Periodic.lift_coe] using congrArg hperiod.lift
      ((hw' 1).trans (ht.trans (hw' 0).symm))
  let q : Path (u 0) (u 1) := ⟨u,rfl,rfl⟩
  have he' : F.comp q.toContinuousMap = p.toContinuousMap := by
    ext t
    exact (congrArg (loop c) (hw' t)).trans (hw t)
  apply hp'
  rw [← hE]
  change E (edge F₂ p.toContinuousMap) = 0
  rw [← he',hd,h1,sub_self]

end Circle


/-- N 中的一个边界点，参数单位为一圈。 -/
def rimPoint (a : S.Side) (t : ℝ) : ↥S.bottom :=
  ⟨S.attach a (Polar.pol 1 t),
    (S.bottom_at a (S.patch_mem _ (rad_pol zero_le_one t).le)).mpr (rad_pol zero_le_one t).ge⟩

/-- 每个帽缘取一个生成元，包括单侧缝的唯一帽缘。 -/
def boundaryLoop (a : S.Side) : Path (rimPoint S a 0) (rimPoint S a 0) where
  toFun t := rimPoint S a t
  continuous_toFun := by
    have hc : Continuous (fun t : I => Polar.pol 1 t) := by unfold Polar.pol;fun_prop
    exact ((S.attach_cont a).comp_continuous hc
      (fun t => S.patch_mem _ (rad_pol zero_le_one _).le)).subtype_mk _
  source' := rfl
  target' := by
    apply Subtype.ext
    change S.attach a (Polar.pol 1 1) = S.attach a (Polar.pol 1 0)
    exact congrArg (S.attach a) (by simpa using Polar.pol_periodic 1 0)

def boundarySpan : Submodule F₂ (H1 F₂ ↥S.bottom) :=
  Submodule.span F₂ (range (fun a : S.Side => loopClass F₂ (boundaryLoop S a)))

lemma boundary_inj (a : S.Side) : InjOn (boundaryLoop S a) (Ico (0:I) 1) := by
  intro t ht u hu he
  have eq := S.attach_inj a (S.patch_mem _ (rad_pol zero_le_one (t:ℝ)).le)
    (S.patch_mem _ (rad_pol zero_le_one (u:ℝ)).le) (congrArg Subtype.val he)
  exact Subtype.ext (AddCircle.injOn_coe_Ico 1 0
    (show (t:ℝ) ∈ Ico 0 (0+1:ℝ) by rw [zero_add]; exact ⟨ht.1,ht.2⟩)
    (show (u:ℝ) ∈ Ico 0 (0+1:ℝ) by rw [zero_add]; exact ⟨hu.1,hu.2⟩)
    (polar_unique zero_lt_one eq))

lemma boundary_range (a : S.Side) {x : ↥S.bottom} :
    x ∈ range (boundaryLoop S a) ↔ x.val ∈ frontier (S.hat a) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact S.on_rim a t
  exact fun h => ⟨S.phase a x.val,Subtype.ext (S.phase_on a h)⟩

lemma boundary_dies (a : S.Side) :
    induced F₂ (cap S) (loopClass F₂ (boundaryLoop S a)) = 0 := by
  let p := boundaryLoop S a
  have hm (t : I) : (p t).val ∈ closure (S.hat a) :=
    frontier_subset_closure (S.on_rim a t)
  let q : Path (⟨(p 0).val,hm 0⟩ : ↥(closure (S.hat a))) ⟨(p 0).val,hm 0⟩ :=
    ⟨⟨fun t => ⟨(p t).val,hm t⟩,(continuous_subtypeVal.comp p.continuous).subtype_mk _⟩,
      rfl,Subtype.ext (congrArg (Subtype.val : ↥S.bottom → S.Capped) (p.target.trans p.source.symm))⟩
  obtain ⟨z,H,h₀,h₁⟩ := S.disc_contract a
  have he := induced_null F₂ (f := inclusion (closure (S.hat a))) z H h₀ h₁
  have hq := DFunLike.congr_fun he (loopClass F₂ q)
  rw [induced_loop] at hq ⊢
  exact hq

/-- 封帽的核恰由每个边界的单绕类生成。没有关于这些生成元独立的假设。 -/
theorem cap_kernel [CompactSpace M] [ConnectedSpace M]
    (hf : S.Framed) (hp : PathConnectedSpace S.Capped) :
    LinearMap.ker (induced F₂ (cap S)) = boundarySpan S := by
  let _ := (S.metricData hf).metric hp
  refine le_antisymm (ker_le S.bottom (fun a => (S.attach_chart a).target)
    (fun a => (S.attach_chart a).open_target) (fun _ _ h => S.chart_apart h) ?_ _ ?_)
    (Submodule.span_le.mpr ?_)
  · intro x hx
    cases x with
    | base u => exact (hx (by rw [interior_eq]; exact ⟨u,rfl⟩)).elim
    | disk a p => exact ⟨a,S.disk_target a p⟩
  · intro a x p hp'
    obtain ⟨y,q,hq,h⟩ := retract_rim S a p hp'
    rw [h]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr
      (show loopClass F₂ (boundaryLoop S a) ∈ range (fun a => loopClass F₂ (boundaryLoop S a))
        from ⟨a,rfl⟩)) (in_circle (simple_iff.mpr (boundary_inj S a)) q
          (fun t => (boundary_range S a).mpr (hq t)))
  rintro _ ⟨a,rfl⟩
  exact LinearMap.mem_ker.mpr (boundary_dies S a)

end BKP.PaperSurface
