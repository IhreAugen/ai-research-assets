module

public import BKP.IntersectionTimeAxes
public import BKP.TubeSpeed

/-!
# 正则闭路与原像完全一致

周期平均参数不改变圆的简单性。利用局部黎曼范数的连续性和弧长积分给出有限长度。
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

omit [ChartedSpace Plane M] in
private theorem period {x : M} (p : Path x x) (t : ℝ) (n : ℤ) :
    run p (t+n) = run p t := by
  apply run_congr
  rw [AddCircle.coe_add,Tube.coe_int,add_zero]


variable
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

open Endpoint Diagonal Tube

set_option backward.isDefEq.respectTransparency false in
/-- 闭圈建成之前先取速度连续性，此步不需要事先假定可求长。 -/
theorem velocity_continuous {γ : ℝ → M} (hg : ContMDiff L J ∞ γ) :
    Continuous (velocity γ) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨j⟩ := jet (γ s)
  let q := extChartAt J (γ s) ∘ γ
  have hq : ContDiffAt ℝ ∞ q s :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp _ (hg s))
  have hv : ContDiffAt ℝ ∞ (deriv q) s := hq.derivWithin (by simp)
  have hw := ((j.m.smooth.contDiffAt.comp _ hq).clm_apply hv).clm_apply hv
  have ht : Tendsto q (𝓝 s) (𝓝 (point (γ s))) := hq.continuousAt
  apply hw.continuousAt.sqrt.congr
  filter_upwards [ht.eventually j.positive,(hg s).continuousAt.eventually
    ((chartAt Plane (γ s)).open_source.mem_nhds (mem_chart_source _ _))] with t hp hx'
  have h := coord_velocity ((hg t).mdifferentiableAt (by simp)) hx' j hp.1
  exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (show 0 ≤ velocity γ t from norm_nonneg _))

/-- 赋予周期一的实参数曲线首尾相接的 Path 表达。 -/
theorem restrict_trace {γ : ℝ → M} (hg : ContMDiff L J ∞ γ)
    (hp : ∀ t (n : ℤ), γ (t+n) = γ t) :
    ∃ q : Path (γ 0) (γ 0), run q = γ ∧ q.length ≠ ⊤ := by
  have h : γ 1 = γ 0 := by simpa using hp 0 1
  let q : Path (γ 0) (γ 0) :=
    ⟨⟨fun t => γ t,hg.continuous.comp continuous_subtypeVal⟩,rfl,h⟩
  refine ⟨q,?_,?_⟩
  · ext t
    let a : I := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    have he : (a : ℝ) + ⌊t⌋ = t := by
      change Int.fract t + ⌊t⌋ = t
      rw [Int.fract,sub_add_cancel]
    rw [← he,period,hp,run_eq]
    rfl
  · rw [Tube.length_of_integral q (γ := γ) (fun _ => rfl)
      (hg.of_le (by simp)) (velocity_continuous hg)]
    exact ENNReal.ofReal_ne_top

/-- 一条拓扑简单圈只要能逐点用光滑实坐标双向读出，即可在保持整条像的情况下
赋予光滑、处处正则的参数。原参数不需要可求长或具有有界变差。 -/
theorem Axes.smooth_loop {K : Set M} (A : Axes K) {x : M} {p : Path x x}
    (hp : Simple p) (hk : range p ⊆ K) :
    ∃ c : Seam.Loop M, Seam.carrier c = range p := by
  have hf := run_continuous p
  obtain ⟨P⟩ := clock_exists hf (period p) (A.window hp hk)
  have hg : ContMDiff L J ∞ (P.trace hf) := fun s => (P.trace_local hf s).1
  obtain ⟨q,hq,hl⟩ := restrict_trace hg (P.trace_period hf (period p))
  have he (t : ℝ) : run q (P.h t) = run p t := by rw [hq,P.trace_apply]
  refine ⟨⟨_,q,?_,?_,hl⟩,?_⟩
  · intro s hs t ht h
    have hs' : (s:ℝ) < 1 := hs.2
    have ht' : (t:ℝ) < 1 := ht.2
    obtain ⟨a,ha⟩ := P.onto hf s
    obtain ⟨b,hb⟩ := P.onto hf t
    have hr : run p a = run p b := by rw [← he,← he,ha,hb,run_eq,run_eq,h]
    have h₁ : a < b+1 := P.increasing.lt_iff_lt.mp (by
      rw [P.shift_one,ha,hb]; linarith [t.property.1])
    have h₂ : b < a+1 := P.increasing.lt_iff_lt.mp (by
      rw [P.shift_one,ha,hb]; linarith [s.property.1])
    have hab : a = b := coe_short (abs_lt.mpr ⟨by linarith,by linarith⟩) (hp hr)
    exact Subtype.ext (ha.symm.trans ((congrArg P.h hab).trans hb))
  · intro t
    change ImmersedAt (run q) t
    rw [hq]
    exact P.trace_immersed hf t
  · change range q = range p
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      obtain ⟨s,hs⟩ := P.onto hf t
      rw [← run_eq q,← hs,he]
      exact run_mem p s
    · rintro _ ⟨t,rfl⟩
      rw [← run_eq p,← he]
      exact run_mem q _

end Parameter
end BKP.Intersection
