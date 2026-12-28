module
public import BKP.TubeOrientation
public import BKP.IntersectionJumps
public import BKP.IntersectionGeodesicSpan
public import BKP.IntersectionLift
public import BKP.SardLine

/-!
# 有向交数的双侧管带

这里仅保留定向读数需要的光滑坐标和拓扑条件，不对带的横向参数规定尺度。
这样在光滑开嵌入下无须等距假设。每条平行截线都是与中心线同调的单圈。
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

structure Ribbon (M : Type*) [MetricSpace M] [ChartedSpace Plane M] where
  U : Point → M
  width : ℝ
  pos : 0 < width
  period : ∀ r : ℝ, |r| < width → Function.Periodic (fun t : ℝ => U (t,r)) 1
  regular : ∀ z : Point, |z.2| < width → DiffeoAt U z
  inj : ∀ z w : Point, |z.2| < width → |w.2| < width → |z.1-w.1| < 1 → U z = U w → z = w

namespace Ribbon
variable (B : Ribbon M) {r s : ℝ} {x : M}

def zone := B.U '' {z : Point | |z.2| < B.width}

theorem opened : IsOpen B.zone := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  apply (B.regular z hz).image_mem
  exact (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hz

theorem center_lt : |(0:ℝ)| < B.width := by rw [abs_zero]; exact B.pos

def axis (r t : ℝ) := B.U (t,r)

theorem axis_cont (hr : |r| < B.width) : Continuous (B.axis r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (B.regular (t,r) hr).1.continuousAt.comp
    (f := fun s : ℝ => (s,r)) (by fun_prop)

theorem fract (hr : |r| < B.width) (t : ℝ) : B.U (Int.fract t,r) = B.U (t,r) := by
  have he := (B.period r hr).sub_zsmul_eq (x := t) ⌊t⌋
  simpa only [Int.fract,zsmul_eq_mul,mul_one] using he

theorem unique {z w : Point} (hz : |z.2| < B.width) (hw : |w.2| < B.width)
    (he : B.U z = B.U w) : z.2 = w.2 := by
  have hin : |Int.fract z.1 - Int.fract w.1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Int.fract_nonneg z.1,Int.fract_lt_one z.1,
      Int.fract_nonneg w.1,Int.fract_lt_one w.1]
  have h := B.inj (Int.fract z.1,z.2) (Int.fract w.1,w.2) hz hw hin
    (by rw [B.fract hz,B.fract hw]; exact he)
  have h' := congrArg Prod.snd h
  exact h'

lemma mem_zone (z : Point) (hz : |z.2| < B.width) : B.U z ∈ B.zone := ⟨z,hz,rfl⟩

/-- 有符号横坐标，带外的零值只是一种全函数延拓。 -/
def level (x : M) : ℝ := if hx : x ∈ B.zone then hx.choose.2 else 0

@[simp] lemma level_at (z : Point) (hz : |z.2| < B.width) : B.level (B.U z) = z.2 := by
  have ht := B.mem_zone z hz
  rw [level,dite_eq_left ht]
  exact B.unique ht.choose_spec.1 hz ht.choose_spec.2

lemma level_axis (hr : |r| < B.width) (t : ℝ) : B.level (B.axis r t) = r :=
  B.level_at (t,r) hr

lemma level_off (hx : x ∉ B.zone) : B.level x = 0 := by simp [level,hx]

lemma level_near (z : Point) (hz : |z.2| < B.width) :
    B.level ∘ B.U =ᶠ[𝓝 z] Prod.snd := by
  filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  exact B.level_at w hw

lemma level_smooth (hx : x ∈ B.zone) : ContMDiffAt J L₁ ∞ B.level x := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨_,e,he,hU,hi⟩ := B.regular z hz
  apply (((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff (n := ∞)).contMDiffAt.comp _ hi).congr_of_eventuallyEq
  filter_upwards [(B.regular z hz).image_mem
    ((B.level_near z hz).and (hU.and (e.open_source.eventually_mem he)))] with y hy
  obtain ⟨w,⟨hw,hw',ht⟩,rfl⟩ := hy
  rw [Function.comp_apply,hw',e.left_inv ht,← hw']
  exact hw

def loop (hr : |r| < B.width) : Path (B.U (0,r)) (B.U (0,r)) where
  toFun t := B.axis r t
  continuous_toFun := (B.axis_cont hr).comp continuous_subtypeVal
  source' := rfl
  target' := by simpa [axis] using B.period r hr 0

lemma loop_apply (hr : |r| < B.width) (t : I) : B.loop hr t = B.U (t,r) := rfl

lemma simple (hr : |r| < B.width) : InjOn (B.loop hr) (Iio 1) := by
  intro t ht u hu he
  have ht' : (t:ℝ) < 1 := ht
  have hu' : (u:ℝ) < 1 := hu
  have h : |(t:ℝ) - u| < 1 := by rw [abs_lt]; constructor <;> linarith [t.property.1,u.property.1]
  have e := B.inj (t,r) (u,r) hr hr h he
  exact Subtype.ext (Prod.mk.inj e).1

lemma loop_mem (hr : |r| < B.width) (t : ℝ) : B.U (t,r) ∈ range (B.loop hr) :=
  ⟨⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,B.fract hr t⟩

lemma loop_range (hr : |r| < B.width) :
    range (B.loop hr) = {x | x ∈ B.zone ∧ B.level x = r} := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨B.mem_zone (t,r) hr,B.level_axis hr t⟩
  rintro ⟨⟨⟨t,s⟩,hs,rfl⟩,he⟩
  have h : s = r := (B.level_axis hs t).symm.trans he
  subst s
  exact B.loop_mem hr t

def cls := loopClass ℤ (B.loop B.center_lt)

lemma homology (hr : |r| < B.width) : loopClass ℤ (B.loop hr) = B.cls := by
  let f (z : I × I) : Point := (z.2,(z.1:ℝ) * r)
  have hh (t : I) : |(t:ℝ) * r| < B.width := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt hr
  have hc : Continuous (B.U ∘ f) := by
    apply continuous_iff_continuousAt.mpr
    exact fun z => (B.regular _ (hh z.1)).1.continuousAt.comp
      (f := f) (show Continuous f by unfold f; fun_prop).continuousAt
  symm
  apply free_homotopy ℤ (p := B.loop B.center_lt) ⟨_,hc⟩
  · intro t
    change B.U (t,(0:ℝ)*r) = B.U (t,0)
    rw [zero_mul]
  · intro t
    change B.U (t,(1:ℝ)*r) = B.U (t,r)
    rw [one_mul]
  · intro t
    change B.U (0,(t:ℝ)*r) = B.U (1,(t:ℝ)*r)
    simpa only [zero_add] using (B.period _ (hh t) 0).symm

/-- 带中任意闭子环带紧，故横向移动截线只会在带内改变局部势。 -/
def slab (r : ℝ) := B.U '' (Icc (0:ℝ) 1 ×ˢ Icc (-r) r)

theorem slab_compact (h : r < B.width) : IsCompact (B.slab r) := by
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  intro z hz
  exact (B.regular z ((abs_le.mpr hz.2).trans_lt h)).1.continuousAt.continuousWithinAt

theorem slab_sub (h : r < B.width) : B.slab r ⊆ B.zone := by
  rintro _ ⟨z,hz,rfl⟩
  exact B.mem_zone z ((abs_le.mpr hz.2).trans_lt h)

theorem slab_mem (hx : x ∈ B.zone) (h : |B.level x| ≤ r) : x ∈ B.slab r := by
  obtain ⟨⟨s,u⟩,hu,rfl⟩ := hx
  rw [B.level_at _ hu] at h
  exact ⟨(Int.fract s,u),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,abs_le.mp h⟩,B.fract hu s⟩

end Ribbon
end BKP.Intersection
