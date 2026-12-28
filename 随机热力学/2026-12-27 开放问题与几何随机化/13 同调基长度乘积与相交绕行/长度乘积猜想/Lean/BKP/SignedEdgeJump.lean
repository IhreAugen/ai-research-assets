module
public import BKP.SignedRead

/-!
# 从横截零集读出一次穿越

两个充分近的点若函数异号，必在管带的相反侧。证明只用两半球的凸性，
不要求闭路的管带与给定的横截函数有任何坐标兼容性。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Intersection

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 95000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

namespace Ribbon
variable (B : Ribbon M) {x y : M} {f : M → ℝ}

/-- 穿过中心零集的一对异号点一定在不同的半管带。 -/
theorem opposed (hx : x ∈ range (B.loop B.center_lt))
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hg : ∀ᶠ y in 𝓝 x, y ∈ range (B.loop B.center_lt) ↔ f y = 0) :
    ∃ U ∈ 𝓝 x, U ⊆ B.zone ∧ ∀ a ∈ U, ∀ b ∈ U, f a < 0 → 0 < f b →
      (0 < B.level a ↔ ¬ 0 < B.level b) := by
  obtain ⟨t,rfl⟩ := hx
  let c : Point := (t,0)
  have hc := B.regular c B.center_lt
  have h : ∀ᶠ z in 𝓝 c, |z.2| < B.width ∧ ContinuousAt f (B.U z) ∧
      (B.U z ∈ range (B.loop B.center_lt) ↔ f (B.U z) = 0) :=
    (continuous_snd.abs.continuousAt.eventually (eventually_lt_nhds B.center_lt)).and
      (hc.1.continuousAt.eventually (hf.and hg))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  let K := Metric.ball c r
  have hh (z : Point) (hz : z ∈ K) : |z.2| < B.width := (hr' hz).1
  have hzero (z : Point) (hz : z ∈ K) : f (B.U z) = 0 ↔ z.2 = 0 := by
    rw [← (hr' hz).2.2,B.loop_range]
    change (B.U z ∈ B.zone ∧ B.level (B.U z) = 0) ↔ _
    rw [B.level_at z (hh z hz),and_iff_right (B.mem_zone z (hh z hz))]
  have smooth : ContinuousOn (f ∘ B.U) K := fun z hz =>
    ((hr' hz).2.1.comp (B.regular z (hh z hz)).1.continuousAt).continuousWithinAt
  refine ⟨B.U '' K,hc.image_mem (Metric.ball_mem_nhds c hr),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact B.mem_zone z (hh z hz)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h₁ h₂
  rw [B.level_at a (hh a ha),B.level_at b (hh b hb)]
  have contra (H : Set Point) (hH : Convex ℝ H) (h₀ : ∀ z ∈ H, z.2 ≠ 0)
      (ha' : a ∈ H) (hb' : b ∈ H) : False := by
    have hc' : Convex ℝ K := convex_ball _ _
    have ho := (hc'.inter hH).isPreconnected
    obtain ⟨z,hz,he⟩ := ho.intermediate_value (show a ∈ K ∩ H from ⟨ha,ha'⟩)
      (show b ∈ K ∩ H from ⟨hb,hb'⟩) (smooth.mono inter_subset_left)
      (show (0:ℝ) ∈ Icc (f (B.U a)) (f (B.U b)) from ⟨h₁.le,h₂.le⟩)
    exact h₀ z hz.2 ((hzero z hz.1).mp he)
  have hlin : IsLinearMap ℝ (Prod.snd : Point → ℝ) := ⟨by intros; rfl,by intros; rfl⟩
  constructor
  · exact fun h₁ h₂ => contra _ (convex_halfSpace_gt hlin 0) (fun _ h => ne_of_gt h) h₁ h₂
  intro h₃
  by_contra h₄
  have hna : a.2 ≠ 0 := fun e => h₁.ne ((hzero a ha).mpr e)
  have hnb : b.2 ≠ 0 := fun e => h₂.ne' ((hzero b hb).mpr e)
  exact contra _ (convex_halfSpace_lt hlin 0) (fun _ h => ne_of_lt h)
    (lt_of_le_of_ne (le_of_not_gt h₄) hna) (lt_of_le_of_ne (le_of_not_gt h₃) hnb)

theorem one_hit (p : Path x y) (s : I) (hs : s ∈ Ioo (0:I) 1)
    (hf : ∀ᶠ z in 𝓝 (p s), ContinuousAt f z)
    (ha : ∀ᶠ t in 𝓝 s, (t < s → f (p t) < 0) ∧ (s < t → 0 < f (p t)))
    (hg : ∀ᶠ z in 𝓝 (p s), z ∈ range (B.loop B.center_lt) ↔ f z = 0)
    (h₀ : ∀ t, p t ∈ range (B.loop B.center_lt) → t = s)
    (m : ℤ) :
    let T := B.potential B.center_lt m
    T.integral p.toContinuousMap = m ∨ T.integral p.toContinuousMap = -m := by
  let T := B.potential B.center_lt m
  let q := p.toContinuousMap
  have hsub {W : Set I} : W ∈ 𝓝 s → ∃ u v, s ∈ Ioo u v ∧ Ioo u v ⊆ W :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0,hs.1⟩ ⟨1,hs.2⟩).mp
  have hz : p s ∈ range (B.loop B.center_lt) := by
    apply hg.self_of_nhds.mpr
    have hct := hf.self_of_nhds.comp (p.continuous.continuousAt (x := s))
    apply le_antisymm
    · by_contra! h
      obtain ⟨u,v,⟨hu,hv⟩,hc⟩ := hsub (ha.and (hct.eventually (eventually_gt_nhds h)))
      obtain ⟨w,hw,hw'⟩ := exists_between hu
      have e := hc (show w ∈ Ioo u v from ⟨hw,hw'.trans hv⟩)
      exact (e.1.1 hw').asymm e.2
    by_contra! h
    obtain ⟨u,v,⟨hu,hv⟩,hc⟩ := hsub (ha.and (hct.eventually (eventually_lt_nhds h)))
    obtain ⟨w,hw,hw'⟩ := exists_between hv
    have e := hc (show w ∈ Ioo u v from ⟨hu.trans hw,hw'⟩)
    exact (e.1.2 hw).asymm e.2
  obtain ⟨U,hU,hU',hu⟩ := B.opposed hz hf hg
  obtain ⟨u,v,⟨hu',hv'⟩,hc⟩ := hsub (ha.and (p.continuous.continuousAt.preimage_mem_nhds hU))
  obtain ⟨a,ha₀,ha₁⟩ := exists_between hu'
  obtain ⟨b,hb₀,hb₁⟩ := exists_between hv'
  have h₁ := hc (show a ∈ Ioo u v from ⟨ha₀,ha₁.trans hv'⟩)
  have h₂ := hc (show b ∈ Ioo u v from ⟨hu'.trans hb₀,hb₁⟩)
  have hdiff := hu (p a) h₁.2 (p b) h₂.2 (h₁.1.1 ha₁) (h₂.1.2 hb₀)
  have hleft : T.inc q 0 a = 0 := by
    rw [T.inc_chart q isPreconnected_Iio (i := false) (s := Iio s)
      (fun t ht h => (show t < s from ht).ne (h₀ t h)) hs.1 ha₁]
    exact sub_self (0:ℤ)
  have hright : T.inc q b 1 = 0 := by
    rw [T.inc_chart q isPreconnected_Ioi (i := false) (s := Ioi s)
      (fun t ht h => (show s < t from ht).ne' (h₀ t h)) hb₀ hs.2]
    exact sub_self (0:ℤ)
  have he : T.integral q = B.step 0 m (p b) - B.step 0 m (p a) := by
    rw [Potential.integral,← T.inc_add q 0 a 1,← T.inc_add q a b 1,hleft,hright,zero_add,add_zero]
    exact T.inc_chart q isPreconnected_Ioo (i := true) (s := Ioo u v)
      (fun _ ht => hU' (hc ht).2) ⟨ha₀,ha₁.trans hv'⟩ ⟨hu'.trans hb₀,hb₁⟩
  change T.integral q = m ∨ T.integral q = -m
  rw [he]
  by_cases hb : 0 < B.level (p b) <;> simp [step,hdiff,hb]

theorem no_hit (p : Path x y) (hn : ∀ t, p t ∉ range (B.loop B.center_lt)) (m : ℤ) :
    (B.potential B.center_lt m).integral p.toContinuousMap = 0 := by
  let T := B.potential B.center_lt m
  change T.inc p.toContinuousMap 0 1 = 0
  rw [T.inc_chart _ isPreconnected_univ (i := false) (fun t _ => hn t)
    (mem_univ _) (mem_univ _)]
  exact sub_self (0:ℤ)

/-- 右侧法向坐标与任意正则横截函数只差符号。 -/
theorem abs_hit [IsManifold J ∞ M] (V : SignedVolume M)
    (p : Path x y) (s : I) (hs : s ∈ Ioo (0:I) 1)
    (hf : ∀ᶠ z in 𝓝 (p s), ContinuousAt f z)
    (ha : ∀ᶠ t in 𝓝 s, (t < s → f (p t) < 0) ∧ (s < t → 0 < f (p t)))
    (hg : ∀ᶠ z in 𝓝 (p s), z ∈ range (B.loop B.center_lt) ↔ f z = 0)
    (h₀ : ∀ t, p t ∈ range (B.loop B.center_lt) → t = s) :
    let T := B.potential B.center_lt (B.face V)
    T.integral p.toContinuousMap = 1 ∨ T.integral p.toContinuousMap = -1 := by
  have h := B.one_hit p s hs hf ha hg h₀ (B.face V)
  have h' := B.face_unit V
  dsimp only at h ⊢
  omega

end Ribbon
end BKP.Intersection
