module
public import BKP.TubeVolume

/-!
# 体积元从环带延拓到帽内

对每一个帽独立选定朝向。以赤道参数零处的面积形式为常值参照，
将其与沿径向抄下来的赤道面积形式作凸组合。角向符号由介值定理固定，
保证凸组合处处非零。混合系数在极点附近恒为零，在赤道以外恒为一。
-/
@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea BKP.Intersection
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Tube.System
open Volume AreaForm

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

variable (vol : TopForm M)

/-- 沿帽心到赤道线性混合，在半径 1/2 以前保持常值。 -/
def blend (p : Point) := max 0 (min 1 (2 * rad p - 1))

lemma blend_cont : Continuous blend := by
  have h := rad_cont
  unfold blend
  fun_prop

lemma blend_range (p : Point) : blend p ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma blend_zero {p : Point} (h : rad p ≤ 1/2) : blend p = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

lemma blend_one {p : Point} (h : 1 ≤ rad p) : blend p = 1 := by
  rw [blend,min_eq_left (by linarith),max_eq_right zero_le_one]

def annVol (a : S.Side) : Point → Volume.Flat := inPlane vol (S.ann a)

def diskVol (a : S.Side) (p : Point) : Volume.Flat :=
  blend p • S.annVol vol a (Polar.push p) +
    (1 - blend p) • S.annVol vol a (Polar.pol 1 0)

theorem diskVol_inner (a : S.Side) {p : Point} (h : rad p ≤ 1/2) :
    S.diskVol vol a p = S.annVol vol a (Polar.pol 1 0) := by simp [diskVol,blend_zero h]

theorem diskVol_outer (a : S.Side) {p : Point} (h : 1 ≤ rad p) :
    S.diskVol vol a p = S.annVol vol a p := by
  simp [diskVol,blend_one h,Polar.push_outer h]

variable {vol}

lemma ann_regular (a : S.Side) {p : Point} (hp : rad p = 1) : DiffeoAt (S.ann a) p :=
  S.ann_diffeo a (by rw [hp]; norm_num) (by simpa [hp] using S.pos)

lemma annVol_ne (hn : ∀ x, vol x ≠ 0) (a : S.Side) {p : Point} (hp : rad p = 1) :
    S.annVol vol a p axes ≠ 0 :=
  density_ne hn (S.ann_regular a hp).injective

lemma annVol_continuousAt (hc : Continuous (sectionOf vol)) (a : S.Side) {p : Point}
    (hp : rad p = 1) : ContinuousAt (fun q => S.annVol vol a q axes) p :=
  density_continuousAt hc ((S.ann_regular a hp).1.of_le (by simp))

/-- 同一帽的赤道上符号恒定，不同帽之间不强加符号约束。 -/
lemma annVol_same_sign (hn : ∀ x, vol x ≠ 0) (hc : Continuous (sectionOf vol))
    (a : S.Side) {p : Point} (hp : rad p = 1) :
    0 < S.annVol vol a p axes * S.annVol vol a (Polar.pol 1 0) axes := by
  let d (t : ℝ) := S.annVol vol a (Polar.pol 1 t) axes
  have hd (t : ℝ) : d t ≠ 0 := S.annVol_ne hn a (rad_pol zero_le_one _)
  have ht : Continuous (fun t : ℝ => Polar.pol 1 t) := by unfold Polar.pol; fun_prop
  have he : Continuous d := continuous_iff_continuousAt.mpr fun t =>
    (S.annVol_continuousAt hc a (rad_pol zero_le_one t)).comp
      (f := fun s => Polar.pol 1 s) ht.continuousAt
  have hpos (t : ℝ) : 0 < d t * d 0 := by
    by_contra! h
    obtain ⟨s,hs⟩ := intermediate_value_univ t 0 (he.mul (continuous_const (y := d 0)))
      ⟨h,mul_self_nonneg _⟩
    exact mul_ne_zero (hd s) (hd 0) hs
  have he' : Polar.pol 1 (angle p) = p := by simpa only [hp] using pol_angle p
  simpa only [d,he'] using hpos (angle p)

lemma diskVol_ne (hn : ∀ x, vol x ≠ 0) (hc : Continuous (sectionOf vol))
    (a : S.Side) {p : Point} (hp : rad p ≤ 1) :
    S.diskVol vol a p axes ≠ 0 := by
  have h₀ := S.annVol_ne hn a (rad_pol zero_le_one 0)
  by_cases hr : rad p ≤ 1 / 2
  · rw [S.diskVol_inner _ _ hr]
    exact h₀
  have h₁ : rad (Polar.push p) = 1 := (Polar.rad_push (show 0 < rad p by linarith)).trans (max_eq_left hp)
  have hm := S.annVol_same_sign hn hc a h₁
  have hs := blend_range p
  simp only [diskVol,add_apply,smul_apply,
    smul_eq_mul]
  have hb : 0 < blend p := (lt_min zero_lt_one (by linarith)).trans_le (le_max_right _ _)
  have ha := mul_pos hb hm
  have hc' := mul_nonneg (sub_nonneg.mpr hs.2)
    (mul_self_nonneg (S.annVol vol a (Polar.pol 1 0) axes))
  intro h
  apply (add_pos_of_pos_of_nonneg ha hc').ne'
  rw [← mul_assoc,← mul_assoc,← add_mul,h,zero_mul]

theorem diskVol_continuousAt (hn : ∀ x, vol x ≠ 0) (hc : Continuous (sectionOf vol))
    (a : S.Side) {p : Point} (hp : rad p ≤ 1) : ContinuousAt (S.diskVol vol a) p := by
  by_cases hr : rad p < 1/2
  · apply (continuousAt_const (y := S.annVol vol a (Polar.pol 1 0))).congr_of_eventuallyEq
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hr)] with q hq
    exact S.diskVol_inner _ _ (le_of_lt hq)
  have hr' : 0 < rad p := by linarith
  have he := (Polar.rad_push hr').trans (max_eq_left hp)
  have h₁ := (plane_cont_of_axes (S.annVol_ne hn a he)
    (S.annVol_continuousAt hc a he)).comp (f := Polar.push) (Polar.continuousAt_push hr')
  exact (blend_cont.continuousAt.smul h₁).add
    ((continuousAt_const.sub blend_cont.continuousAt).smul continuousAt_const)

end BKP.Tube.System
