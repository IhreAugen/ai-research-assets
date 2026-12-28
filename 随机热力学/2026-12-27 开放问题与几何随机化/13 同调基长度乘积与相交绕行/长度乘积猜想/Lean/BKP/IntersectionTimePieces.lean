module

public import BKP.IntersectionTimeClip

/-!
# 局部实坐标与单调周期函数

在每一条小弧上构造一个实函数。它一周增加一，在曲线附近局部是光滑函数的限制，
在该小弧的中间具有光滑的局部逆参数。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding
open scoped Topology

open scoped Classical Bundle ContDiff ENNReal

namespace Parameter

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)


variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {f : ℝ → M} {a : ℝ}

def SmoothOnCurve (f : ℝ → M) (h : ℝ → ℝ) : Prop :=
  ∀ s, ∃ u : M → ℝ, ContMDiffAt J L ∞ u (f s) ∧ h =ᶠ[𝓝 s] u ∘ f

structure Tick (f : ℝ → M) where
  h : ℝ → ℝ
  mono : Monotone h
  shift : ∀ s (n : ℤ), h (s+n) = h s + n
  smooth : SmoothOnCurve f h

def Active (f : ℝ → M) (h : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ v : ℝ → M, ContMDiffAt L J ∞ v (h s) ∧ f =ᶠ[𝓝 s] v ∘ h ∧
    ∃ S ∈ 𝓝 s, StrictMonoOn h S

theorem Tick.continuous (T : Tick f) (hf : Continuous f) : Continuous T.h := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨u,hu,he⟩ := T.smooth s
  exact (hu.continuousAt.comp hf.continuousAt).congr he.symm

theorem Rise.smooth {A : Rise a} (hs : SmoothOnCurve f A.z)
    (hf : ∀ t (n : ℤ), f (t+n) = f t) : SmoothOnCurve f A.degree := by
  intro s
  obtain ⟨n,hn⟩ := A.shifted_near s
  obtain ⟨u,hu,he⟩ := hs (s-n)
  have hp (t : ℝ) : f (t-n) = f t := by rw [← hf (t-n) n,sub_add_cancel]
  rw [hp] at hu
  refine ⟨fun x => u x + n,hu.add contMDiffAt_const,?_⟩
  have h : Continuous (fun t : ℝ => t-n) := by fun_prop
  filter_upwards [hn,h.continuousAt.eventually he] with t h₁ h₂
  change A.z (t-n) = u (f (t-n)) at h₂
  rw [h₁,h₂,hp]
  rfl

theorem Active.shift {T : Tick f} (hf : ∀ t (n : ℤ), f (t+n) = f t)
    {s : ℝ} (ha : Active f T.h s) (n : ℤ) : Active f T.h (s+n) := by
  obtain ⟨v,hv,he,U,hu,hmono⟩ := ha
  have hh (t : ℝ) : T.h (t-n) = T.h t - n := by
    rw [eq_sub_iff_add_eq,← T.shift,sub_add_cancel]
  have hp (t : ℝ) : f (t-n) = f t := by rw [← hf (t-n) n,sub_add_cancel]
  have hc : Tendsto (fun t : ℝ => t-n) (𝓝 (s+n)) (𝓝 s) := by
    have he : Continuous (fun t : ℝ => t-n) := by fun_prop
    simpa only [add_sub_cancel_right] using (he.continuousAt (x := s+n)).tendsto
  refine ⟨fun r => v (r-n),?_,?_,(fun t : ℝ => t-n) ⁻¹' U,hc hu,?_⟩
  · have h' : ContMDiffAt L J ∞ v (T.h (s+n)-n) := by rwa [T.shift,add_sub_cancel_right]
    exact h'.comp _ (f := fun r : ℝ => r-n) (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  · filter_upwards [hc.eventually he] with t ht
    change f (t-n) = v (T.h (t-n)) at ht
    rwa [hp,hh] at ht
  intro s hs t ht hst
  have h' := hmono hs ht (sub_lt_sub_right hst (n:ℝ))
  rwa [hh,hh,sub_lt_sub_iff_right] at h'

/-- 在小窗内使用真坐标，在窗外用常数延长。 -/
structure Window (f : ℝ → M) (a : ℝ) where
  l : ℝ
  r : ℝ
  range : a - 1/3 < l ∧ l < a ∧ a < r ∧ r < a + 1/3
  u : M → ℝ
  v : ℝ → M
  mono : StrictMonoOn (u ∘ f) (Icc l r)
  low : u (f l) < 0
  high : 1 < u (f r)
  center : u (f a) = 1/2
  su : ∀ t ∈ Icc l r, ContMDiffAt J L ∞ u (f t)
  sv : ∀ t ∈ Icc l r, ContMDiffAt L J ∞ v (u (f t))
  inv : ∀ t ∈ Icc l r, v (u (f t)) = f t

namespace Window
variable (W : Window f a)

theorem lr : W.l ≤ W.r := (W.range.2.1.trans W.range.2.2.1).le
def flat (s : ℝ) := W.u (f (projIcc W.l W.r W.lr s))

theorem flat_continuous (hf : Continuous f) : Continuous W.flat := by
  have hc : ContinuousOn (W.u ∘ f) (Icc W.l W.r) :=
    fun t ht => ((W.su t ht).continuousAt.comp hf.continuousAt).continuousWithinAt
  exact hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun t => (projIcc W.l W.r W.lr t).property)

theorem flat_of_mem {s} (h : s ∈ Icc W.l W.r) : W.flat s = W.u (f s) := by
  rw [flat,projIcc_of_mem W.lr h]

theorem flat_left {s} (h : s ≤ W.l) : W.flat s < 0 := by
  rw [flat,projIcc_of_le_left W.lr h]
  exact W.low

theorem flat_right {s} (h : W.r ≤ s) : 1 < W.flat s := by
  rw [flat,projIcc_of_right_le W.lr h]
  exact W.high

def rise : Rise a where
  z s := clip (W.flat s)
  mono := fun s t h => clip_mono (W.mono.monotoneOn
    (projIcc _ _ W.lr s).property (projIcc _ _ W.lr t).property (monotone_projIcc W.lr h))
  left _ hs := clip_left (W.flat_left (hs.trans W.range.1.le)).le
  right _ hs := clip_right (W.flat_right (W.range.2.2.2.le.trans hs)).le


theorem rise_smooth (hf : Continuous f) : SmoothOnCurve f W.rise.z := by
  intro s
  rcases le_or_gt s W.l with hl|hl
  · refine ⟨fun _ => 0,contMDiffAt_const,?_⟩
    filter_upwards [(W.flat_continuous hf).continuousAt.eventually
      (gt_mem_nhds (W.flat_left hl))] with y hy
    exact clip_left hy.le
  rcases le_or_gt W.r s with hr|hr
  · refine ⟨fun _ => 1,contMDiffAt_const,?_⟩
    filter_upwards [(W.flat_continuous hf).continuousAt.eventually
      (lt_mem_nhds (W.flat_right hr))] with y hy
    exact clip_right hy.le
  refine ⟨clip ∘ W.u, (contMDiffAt_iff_contDiffAt.mpr clip_smooth.contDiffAt).comp _
    (W.su _ ⟨hl.le,hr.le⟩),?_⟩
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  exact congrArg clip (W.flat_of_mem (Ioo_subset_Icc_self hy))

theorem center_near (hf : Continuous f) :
    ∀ᶠ t in 𝓝 a, t ∈ Ioo W.l W.r ∧ W.rise.degree t = W.u (f t) := by
  have hm : W.flat a ∈ Ioo (1/4:ℝ) (3/4) := by
    rw [W.flat_of_mem ⟨W.range.2.1.le,W.range.2.2.1.le⟩,W.center]
    norm_num
  filter_upwards [Ioo_mem_nhds W.range.2.1 W.range.2.2.1,
    (W.flat_continuous hf).continuousAt.eventually (isOpen_Ioo.mem_nhds hm)] with t ht hu
  have h : |t-a| < 2/3 := abs_lt.mpr ⟨by linarith [W.range.1,ht.1],
    by linarith [W.range.2.2.2,ht.2]⟩
  exact ⟨ht,(W.rise.near_center h).trans
    ((clip_center hu).trans (W.flat_of_mem (Ioo_subset_Icc_self ht)))⟩

def tick (hf : Continuous f) (hp : ∀ t (n : ℤ), f (t+n) = f t) : Tick f :=
  ⟨W.rise.degree,W.rise.nondecreasing,W.rise.shifted,Rise.smooth (W.rise_smooth hf) hp⟩

theorem active (hf : Continuous f) (hp : ∀ t (n : ℤ), f (t+n) = f t) :
    ∀ᶠ s in 𝓝 a, Active f (W.tick hf hp).h s := by
  filter_upwards [(W.center_near hf).eventually_nhds] with s hs
  obtain ⟨hm,he⟩ := hs.self_of_nhds
  refine ⟨W.v,?_,?_,_,hs,?_⟩
  · change ContMDiffAt L J ∞ W.v (W.rise.degree s)
    rw [he]
    exact W.sv s (Ioo_subset_Icc_self hm)
  · filter_upwards [hs] with t ht
    change f t = W.v (W.rise.degree t)
    rw [ht.2,W.inv _ (Ioo_subset_Icc_self ht.1)]
  intro t ht u hu htu
  change W.rise.degree t < W.rise.degree u
  rw [ht.2,hu.2]
  exact W.mono (Ioo_subset_Icc_self ht.1) (Ioo_subset_Icc_self hu.1) htu

end Window

end Parameter
end BKP.Intersection
