module

public import BKP.IntersectionOrient
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# 闭测地线速度场的局部延拓

一条正则曲线附近可用沿其某一非零坐标方向的投影恢复参数。在切丛的
局部平凡化中，将坐标速度与该时间函数复合，即得所需的局部向量场。
此构造针对一个给定的参数值，在自交处也只跟随该分支。
-/

@[expose] public noncomputable section

namespace BKP.VelocityField

open Manifold Set Filter Bundle
open scoped Topology ContDiff Bundle

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  {t : ℝ} {f : ℝ → M}

private theorem inverse_near {φ : ℝ → ℝ} {d : ℝ}
    (hφ : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ φ s)
    (hd : HasDerivAt φ d t) (hn : d ≠ 0) :
    ∃ b : ℝ → ℝ, (∀ᶠ y in 𝓝 (φ t), ContDiffAt ℝ ∞ b y) ∧
      ∀ᶠ s in 𝓝 t, b (φ s) = s := by
  have hs := hφ.self_of_nhds
  have hd' := hd.hasFDerivAt_equiv hn
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hs.toOpenPartialHomeomorph φ hd' hinf
  have hh : φ t ∈ e.target := hs.image_mem_toOpenPartialHomeomorph_target hd' hinf
  have ht : Tendsto e.symm (𝓝 (φ t)) (𝓝 t) := by
    have he := e.symm.continuousAt hh
    rw [ContinuousAt,show e.symm (φ t) = t from
      e.left_inv (hs.mem_toOpenPartialHomeomorph_source hd' hinf)] at he
    exact he
  have hc : ContinuousAt (deriv φ) t :=
    (hs.continuousAt_fderiv hinf).clm_apply continuousAt_const
  have hn' : ∀ᶠ s in 𝓝 t, deriv φ s ≠ 0 :=
    hc.eventually_ne (by rwa [hd.deriv])
  refine ⟨e.symm,?_,(e.open_source.eventually_mem
    (hs.mem_toOpenPartialHomeomorph_source hd' hinf)).mono (fun _ hu => e.left_inv hu)⟩
  filter_upwards [e.open_target.mem_nhds hh,ht.eventually hφ,ht.eventually hn'] with y hy hyφ hy'
  exact e.contDiffAt_symm_deriv hy' hy (hyφ.differentiableAt (by simp)).hasDerivAt hyφ

/-- 沿非零速度的投影有局部光滑逆。在同一邻域上同时获得全部阶数的光滑性。 -/
theorem leftInverse (hi : Rounding.ImmersedAt f t)
    (hs : ∀ᶠ s in 𝓝 t, ContMDiffAt L J ∞ f s) :
    ∃ τ : M → ℝ, (∀ᶠ z in 𝓝 (f t), ContMDiffAt J L ∞ τ z) ∧
      ∀ᶠ s in 𝓝 t, τ (f s) = s := by
  obtain ⟨x,hx,_,v,hv,hd⟩ := hi
  let A : Plane →L[ℝ] ℝ := innerSL ℝ v
  let ψ := A ∘ (extChartAt J x)
  have hne : A v ≠ 0 := inner_self_ne_zero.mpr hv
  rw [extChartAt_source] at hx
  have hψ : ∀ᶠ z in 𝓝 (f t), ContMDiffAt J L ∞ ψ z := by
    filter_upwards [(chartAt Plane x).open_source.mem_nhds hx] with z hz
    have he : ContMDiffAt J J ∞ (extChartAt J x) z := contMDiffAt_extChartAt' hz
    exact (contMDiffAt_iff_contDiffAt.mpr A.contDiff.contDiffAt).comp z he
  have hφ : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ (ψ ∘ f) s := by
    filter_upwards [hs,hs.self_of_nhds.continuousAt.eventually hψ] with s hs' hs''
    exact contMDiffAt_iff_contDiffAt.mp (hs''.comp s hs')
  obtain ⟨b,hb,hleft⟩ := inverse_near hφ (A.hasFDerivAt.comp_hasDerivAt t hd) hne
  refine ⟨b ∘ ψ,?_,hleft⟩
  filter_upwards [hψ,hψ.self_of_nhds.continuousAt.eventually hb] with z hψ' hb'
  exact (contMDiffAt_iff_contDiffAt.mpr hb').comp z hψ'

/-- 将浸入所给的单图光滑性换成流形光滑性。 -/
theorem smooth (hf : ContinuousAt f t) (hi : Rounding.ImmersedAt f t) :
    ContMDiffAt L J ∞ f t := by
  obtain ⟨x,hx,hs,_⟩ := hi
  rw [extChartAt_source] at hx
  exact (contMDiffAt_iff_target_of_mem_source hx).mpr ⟨hf,contMDiffAt_iff_contDiffAt.mpr hs⟩

private abbrev frame (a : M) := trivializationAt Plane (TangentSpace J) a

/-- 切丛平凡化中的向量就是相应坐标曲线的速度。 -/
theorem coords (a : M) (hx : f t ∈ (chartAt Plane a).source) (hf : MDifferentiableAt L J f t) :
    (trivializationAt Plane (TangentSpace J) a).continuousLinearMapAt ℝ (f t)
      (mfderiv L J f t (1:ℝ)) = fderiv ℝ (extChartAt J a ∘ f) t 1 := by
  have he := mfderiv_comp_apply t (mdifferentiableAt_extChartAt (I:=J) hx) hf (1:ℝ)
  rw [mfderiv_eq_fderiv] at he
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I:=J) hx]
  exact he.symm

/-- 对浸入曲线的一条局部分支给出速度场延拓。 -/
theorem extend_immersed (hi : Rounding.ImmersedAt f t)
    (hs : ∀ᶠ s in 𝓝 t, ContMDiffAt L J ∞ f s) :
    ∃ X : ∀ z : M, TangentSpace J z,
      (∀ᶠ y in 𝓝 (f t), ContMDiffAt J (ModelWithCorners.prod J J) ∞
        (fun z => (X z : TangentBundle J M)) y) ∧
      ∀ᶠ s in 𝓝 t, X (f s) = mfderiv L J f s (1:ℝ) := by
  obtain ⟨τ,hτ,hleft⟩ := leftInverse hi hs
  have hf := hs.self_of_nhds.continuousAt
  let a := f t
  let v := fun s : ℝ => fderiv ℝ (extChartAt J a ∘ f) s 1
  have hx : (chartAt Plane a).source ∈ 𝓝 (f t) :=
    (chartAt Plane a).open_source.mem_nhds (mem_chart_source _ _)
  have hv : ∀ᶠ s in 𝓝 (τ (f t)), ContDiffAt ℝ ∞ v s := by
    rw [hleft.self_of_nhds]
    filter_upwards [hs,hf.eventually hx] with s hs' hx'
    have he : ContMDiffAt J J ∞ (extChartAt J a) (f s) := contMDiffAt_extChartAt' hx'
    have hc := contMDiffAt_iff_contDiffAt.mp (he.comp s hs')
    exact (hc.fderiv_right (by simp)).clm_apply contDiffAt_const
  let X : ∀ z : M, TangentSpace J z := fun z => (frame a).symmL ℝ z (v (τ z))
  have ha : a ∈ (frame a).baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  have hb : (frame a).baseSet ∈ 𝓝 (f t) := (frame a).open_baseSet.mem_nhds ha
  refine ⟨X,?_,?_⟩
  · filter_upwards [hb,hτ,hτ.self_of_nhds.continuousAt.eventually hv] with y hy hy' hv'
    have hw : ContMDiffAt J J ∞ (v ∘ τ) y :=
      (contMDiffAt_iff_contDiffAt.mpr hv').comp y hy'
    rw [(frame a).contMDiffAt_section_iff hy]
    apply hw.congr_of_eventuallyEq
    filter_upwards [(frame a).open_baseSet.mem_nhds hy] with z hz
    have H := (frame a).continuousLinearMapAt_symmL (R:=ℝ) hz (v (τ z))
    rw [(frame a).continuousLinearMapAt_apply_of_mem ℝ hz] at H
    exact H
  · filter_upwards [hleft,hf.eventually hb,hf.eventually hx,hs] with s he hb' hx' hs'
    change (frame a).symmL ℝ (f s) (fderiv ℝ (extChartAt J a ∘ f) (τ (f s)) 1) = _
    rw [he,← coords a hx' (hs'.mdifferentiableAt (by simp))]
    exact (frame a).symmL_continuousLinearMapAt hb' _

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 真实闭测地线在任一参数值附近都有沿该曲线等于速度的光滑向量场。
周期延拓允许参数恰好位于接缝处。 -/
theorem extend_near (c : ClosedGeodesic M) (t : ℝ) :
    ∃ X : ∀ z : M, TangentSpace J z,
      (∀ᶠ y in 𝓝 (Rounding.run c.path t), ContMDiffAt J (ModelWithCorners.prod J J) ∞
        (fun z => (X z : TangentBundle J M)) y) ∧
      ∀ᶠ s in 𝓝 t, X (Rounding.run c.path s) = mfderiv L J (Rounding.run c.path) s (1:ℝ) :=
  extend_immersed (Intersection.geodesic_periodic c t)
    (.of_forall fun s => smooth (Rounding.run_continuous c.path).continuousAt
      (Intersection.geodesic_periodic c s))

/-- 只在中心点调用切丛微分公式时使用的版本。 -/
theorem extend (c : ClosedGeodesic M) (t : ℝ) :
    ∃ X : ∀ z : M, TangentSpace J z,
      ContMDiffAt J (ModelWithCorners.prod J J) ∞ (fun z => (X z : TangentBundle J M))
        (Rounding.run c.path t) ∧
      ∀ᶠ s in 𝓝 t, X (Rounding.run c.path s) = mfderiv L J (Rounding.run c.path) s (1:ℝ) := by
  obtain ⟨X,hX,he⟩ := extend_near c t
  exact ⟨X,hX.self_of_nhds,he⟩

end BKP.VelocityField
