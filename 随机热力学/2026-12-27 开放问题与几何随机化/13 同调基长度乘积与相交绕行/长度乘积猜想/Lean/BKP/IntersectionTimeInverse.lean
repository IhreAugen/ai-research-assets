module

public import BKP.IntersectionTimeSum
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# 可逆平均参数的光滑性

由局部坐标增量的比较得到导数严格非零，用逆函数定理得到光滑的正则圈。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding
open scoped Topology

open scoped Classical Bundle ContDiff ENNReal

namespace Parameter

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)


variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {f : ℝ → M}

private theorem local_inv {φ : ℝ → ℝ} {a : ℝ} (h : ContDiffAt ℝ ∞ φ a)
    (hd : deriv φ a ≠ 0) :
    ∃ b : ℝ → ℝ, ContDiffAt ℝ ∞ b (φ a) ∧ ∀ᶠ r in 𝓝 a, b (φ r) = r := by
  have hd' := (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph φ hd' hn
  exact ⟨e.symm,h.to_localInverse hd' hn,(e.open_source.eventually_mem
    (h.mem_toOpenPartialHomeomorph_source hd' hn)).mono (fun _ hu => e.left_inv hu)⟩

private theorem positive_slope {φ T : ℝ → ℝ} {C s : ℝ}
    (hc : 0 < C) (ht : Continuous T)
    (hm : ∃ S ∈ 𝓝 s, StrictMonoOn T S)
    (hb : ∀ᶠ y in 𝓝 s, s ≤ y → T y - T s ≤ C * (φ (T y) - φ (T s)))
    (hd : ContDiffAt ℝ ∞ φ (T s)) : deriv φ (T s) ≠ 0 := by
  intro hz
  obtain ⟨S,hs,hm⟩ := hm
  have h := (hd.differentiableAt (by simp)).hasDerivAt.tendsto_slope
  rw [hz] at h
  have hv := eventually_nhdsWithin_iff.mp (h.eventually (gt_mem_nhds (inv_pos.mpr hc)))
  obtain ⟨y,hy,hy',hy'',hy₁⟩ := ((show ∀ᶠ y in 𝓝[>] s, y ∈ Ioi s from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (inter_mem hs (inter_mem hb
      (ht.continuousAt.eventually hv))))).exists
  have hdif := hm (mem_of_mem_nhds hs) hy' hy
  have hlt : slope φ (T s) (T y) < C⁻¹ := hy₁ hdif.ne'
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hdif)] at hlt
  apply (hy'' hy.le).not_gt
  simpa only [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] using
    mul_lt_mul_of_pos_left hlt hc

/-- 在局部参数的坐标中，平均参数有光滑逆函数。 -/
theorem Clock.trace_local (P : Clock f) (hf : Continuous f) (t : ℝ) :
    ContMDiffAt L J ∞ (P.trace hf) t ∧
    ∃ u : M → ℝ, ContMDiffAt J L ∞ u (P.trace hf t) ∧ u ∘ P.trace hf =ᶠ[𝓝 t] id := by
  obtain ⟨s,rfl⟩ := P.onto hf t
  obtain ⟨u,hu,he⟩ := P.smooth s
  have hr : Tendsto (P.order hf).symm (𝓝 (P.h s)) (𝓝 s) := by
    change Tendsto _ (𝓝 ((P.order hf) s)) _
    simpa using ((P.order hf).symm.continuous.tendsto ((P.order hf) s))
  have hrr (t : ℝ) : P.h ((P.order hf).symm t) = t := (P.order hf).apply_symm_apply t
  refine ⟨?_,u,by rw [P.trace_apply]; exact hu,?_⟩
  · obtain ⟨T,⟨v,hv,hv',hm⟩,hb⟩ := P.bound s
    let φ := u ∘ v
    have hφ : ContDiffAt ℝ ∞ φ (T.h s) := by
      rw [hv'.eq_of_nhds,Function.comp_apply] at hu
      exact contMDiffAt_iff_contDiffAt.mp (hu.comp _ hv)
    have hfactor : P.h =ᶠ[𝓝 s] φ ∘ T.h := he.trans (hv'.fun_comp u)
    have hd : deriv φ (T.h s) ≠ 0 := by
      apply positive_slope P.pos (T.continuous hf) hm _ hφ
      filter_upwards [hfactor] with z hz h
      rw [← show P.h z = φ (T.h z) from hz]
      rw [← show P.h s = φ (T.h s) from hfactor.eq_of_nhds]
      exact hb _ _ h
    obtain ⟨b,hb,hb'⟩ := local_inv hφ hd
    have h₀ : P.h s = φ (T.h s) := hfactor.eq_of_nhds
    have hb₀ : b (P.h s) = T.h s := h₀ ▸ hb'.self_of_nhds
    rw [← h₀] at hb
    rw [← hb₀] at hv
    apply (hv.comp _ (contMDiffAt_iff_contDiffAt.mpr hb)).congr_of_eventuallyEq
    apply hr.eventually (p := fun r => f r = v (b (P.h r))) _ |>.mono
      (fun t ht => by rw [hrr] at ht; exact ht)
    filter_upwards [hv',hfactor,(T.continuous hf).continuousAt.eventually hb'] with r hx hy hz
    rw [hy,Function.comp_apply,hz,hx]
    rfl
  · filter_upwards [hr.eventually he] with t ht
    exact ht.symm.trans (hrr t)

/-- 光滑局部左逆的导数与曲线速度合成为一，故速度非零。 -/
theorem immersed_of_inverse {q : ℝ → M} {u : M → ℝ} {t : ℝ}
    (hq : ContMDiffAt L J ∞ q t) (hu : ContMDiffAt J L ∞ u (q t))
    (he : u ∘ q =ᶠ[𝓝 t] id) : ImmersedAt q t := by
  let e := extChartAt J (q t)
  have ht : q t ∈ e.source := by simp [e]
  have hD : ContDiffAt ℝ ∞ (e ∘ q) t :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp _ hq)
  have hk : ContDiffAt ℝ ∞ (u ∘ e.symm) ((e ∘ q) t) := by
    rw [contMDiffAt_iff_source] at hu
    exact contMDiffAt_iff_contDiffAt.mp (hu.contMDiffAt (by simp))
  have hv := (hD.differentiableAt (by simp)).hasDerivAt
  refine ⟨q t,ht,hD,_,?_,hv⟩
  have hh : (u ∘ e.symm) ∘ e ∘ q =ᶠ[𝓝 t] id := by
    have hs : e.source ∈ 𝓝 (q t) := by
      rw [show e = _ from rfl,extChartAt_source]
      exact (chartAt Plane _).open_source.mem_nhds (mem_chart_source _ _)
    filter_upwards [hq.continuousAt.eventually hs,he] with r hr hz
    simp only [Function.comp_apply,e.left_inv hr]
    exact hz
  have hd := (hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv
  have h := (hd.congr_of_eventuallyEq hh.symm).unique (hasDerivAt_id t)
  intro hz
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem Clock.trace_immersed (P : Clock f) (hf : Continuous f) (t : ℝ) :
    ImmersedAt (P.trace hf) t := by
  obtain ⟨hq,_,hu,he⟩ := P.trace_local hf t
  exact immersed_of_inverse hq hu he

end Parameter
end BKP.Intersection
