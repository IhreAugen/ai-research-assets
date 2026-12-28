module

public import BKP.CapArc
public import BKP.CapVariation
public import BKP.TubeClosed

/-!
# 向内推移在领圈坐标中的公式

以原曲面的法向距离 h 为变量。用固定光滑截断函数把 h 变成 h + u χ(h)。
在赤道附近这是平移，在领圈外半段保持恒等。
-/

@[expose] public noncomputable section
namespace BKP.Tube.System
open Set Filter Function unitInterval Coarea Manifold Bundle Topology
open scoped Topology ContDiff Bundle Classical ENNReal
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)

def cutoff (r : ℝ) := Real.smoothTransition (2 - 4 * r / S.width)

lemma cutoff_one {r : ℝ} (hr : r ≤ S.width / 4) : S.cutoff r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : 4 * r / S.width ≤ 1 := (div_le_iff₀ S.pos).mpr (by linarith)
  linarith

lemma cutoff_zero {r : ℝ} (hr : S.width / 2 ≤ r) : S.cutoff r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 2 ≤ 4 * r / S.width := (le_div_iff₀ S.pos).mpr (by linarith)
  linarith

def field (a : S.Side) (p : Point) :=
  (S.cutoff (S.height a (rad p)) / (S.radius a * rad p)) • p

def slide (a : S.Side) (u : ℝ) (p : Point) := p + u • S.field a p

@[simp] theorem slide_zero (a : S.Side) (p : Point) : S.slide a 0 p = p := by simp [slide]

lemma slide_flat (a : S.Side) (u : ℝ) {p : Point} (hp : S.width / 2 ≤ S.height a (rad p)) :
    S.slide a u p = p := by
  simp [slide,field,S.cutoff_zero hp]

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

lemma field_diff (a : S.Side) {p : Point} (hp : 0 < rad p) :
    ContDiffAt ℝ 1 (S.field a) p := by
  have hr : ContDiffAt ℝ 1 rad p := by
    have hs : ContDiffAt ℝ 1 Polar.sq p := by unfold Polar.sq; fun_prop
    exact hs.sqrt (by rw [← rad_sq]; positivity)
  have hv : ContDiffAt ℝ 1 (fun q => 2 - 4 * S.height a (rad q) / S.width) p :=
    contDiffAt_const.sub ((contDiffAt_const.mul
      (contDiffAt_const.mul (hr.sub contDiffAt_const))).div_const _)
  have hw : ContDiffAt ℝ 1 (fun q => S.cutoff (S.height a (rad q))) p :=
    Real.smoothTransition.contDiff.contDiffAt.comp p hv
  exact (hw.div (contDiffAt_const.mul hr) (mul_pos (S.radius_pos a) hp).ne').smul contDiffAt_id

lemma slide_pol (a : S.Side) (u t : ℝ) {r : ℝ} (hr : 0 < r) :
    S.slide a u (Polar.pol r t) =
      Polar.pol (r + u * S.cutoff (S.height a r) / S.radius a) t := by
  unfold slide field
  rw [rad_pol hr.le]
  have hR := S.radius_pos a
  ext <;> simp only [Polar.pol,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp

lemma slide_height (a : S.Side) {p : Point} (hp : 1 ≤ rad p)
    {u : ℝ} (hu : 0 ≤ u) :
    S.height a (rad (S.slide a u p)) = S.height a (rad p) + u * S.cutoff (S.height a (rad p)) := by
  have he := S.slide_pol a u (angle p) (zero_lt_one.trans_le hp)
  rw [pol_angle] at he
  have hχ : 0 ≤ S.cutoff (S.height a (rad p)) := Real.smoothTransition.nonneg _
  have hR := S.radius_pos a
  have hr := rad_nonneg p
  rw [he,rad_pol (by positivity)]
  unfold height
  field_simp
  ring

lemma slide_patch (a : S.Side) {p : Point} (hp : 1 ≤ rad p) (hw : p ∈ S.patch a)
    {u : ℝ} (hu : u ∈ Ico 0 (S.width / 2)) : S.slide a u p ∈ S.patch a := by
  rcases le_or_gt (S.width / 2) (S.height a (rad p)) with h|h
  · rwa [S.slide_flat a u h]
  change S.height a (rad _) < S.width
  rw [S.slide_height a hp hu.1]
  have hχ : S.cutoff (S.height a (rad p)) ≤ 1 := Real.smoothTransition.le_one _
  linarith [mul_le_of_le_one_right hu.1 hχ,hu.2]

lemma slide_shell (a : S.Side) {p : Point} (hp : 1 ≤ rad p) (hw : p ∈ S.patch a)
    {u : ℝ} (hu : u ∈ Ioo 0 (S.width / 2)) : S.slide a u p ∈ S.shell a := by
  refine ⟨?_, S.slide_patch a hp hw ⟨hu.1.le,hu.2⟩⟩
  rw [S.slide_height a hp hu.1.le]
  rcases hp.eq_or_lt with he|he
  · rw [← he,S.height_one,S.cutoff_one (by linarith [S.pos]),mul_one,zero_add]
    exact hu.1
  exact add_pos_of_pos_of_nonneg ((S.height_pos _).mpr he)
    (mul_nonneg hu.1.le (Real.smoothTransition.nonneg _))

lemma slide_axis (a : S.Side) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    S.ann a (S.slide a u (Polar.pol 1 t)) = S.rim a (t,u) := by
  rw [S.slide_pol a _ _ zero_lt_one,S.height_one,S.cutoff_one (by linarith [S.pos]),mul_one,
    S.ann_pol _ _ (add_pos_of_pos_of_nonneg one_pos (div_nonneg hu (S.radius_pos _).le))]
  simp only [height,add_sub_cancel_left,mul_div_cancel₀ _ (S.radius_pos a).ne']

end BKP.Tube.System
