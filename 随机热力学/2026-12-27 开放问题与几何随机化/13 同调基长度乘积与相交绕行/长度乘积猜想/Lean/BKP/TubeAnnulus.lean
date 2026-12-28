module
public import BKP.TubeRim
public import BKP.TubePolar

/-!
# 立体投影圆盘外环与切面领圈

半球用立体投影送到单位圆盘。其外侧环带映到切面领圈，极坐标
(ρ,t) 对应法向距离 R(ρ−1)，t 为以一圈计的弧长参数，R 是半球物理半径。
-/

@[expose] public noncomputable section
open scoped Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

def rad (p : Point) := Real.sqrt (Polar.sq p)

lemma rad_cont : Continuous rad := by unfold rad Polar.sq; fun_prop

@[simp] lemma rad_sq (p : Point) : rad p ^ 2 = Polar.sq p :=
  Real.sq_sqrt (Polar.sq_nonneg' _)

lemma rad_nonneg (p : Point) : 0 ≤ rad p := Real.sqrt_nonneg _

lemma rad_pol {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : rad (Polar.pol r t) = r := by
  unfold rad
  rw [Polar.sq_pol,Real.sqrt_sq hr]

lemma angle_exists (p : Point) :
    ∃ t ∈ Ico (0:ℝ) 1, Polar.pol (rad p) t = p := by
  rcases (rad_nonneg p).eq_or_lt with h | h
  · have hs : Polar.sq p = 0 := by rw [← rad_sq,← h]; ring
    unfold Polar.sq at hs
    have he : p = 0 := Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1])
    exact ⟨0,left_mem_Ico.mpr zero_lt_one,by rw [← h,Polar.pol_zero,he]⟩
  exact Polar.exists_pol h (rad_sq p).symm

def angle (p : Point) := (angle_exists p).choose

lemma angle_mem (p : Point) : angle p ∈ Ico (0:ℝ) 1 :=
  (angle_exists p).choose_spec.1

@[simp] lemma pol_angle (p : Point) : Polar.pol (rad p) (angle p) = p :=
  (angle_exists p).choose_spec.2

lemma polar_unique {r s t : ℝ} (hr : 0 < r) (he : Polar.pol r s = Polar.pol r t) :
    (s:Circle) = t := by
  let v := AddCircle.equivIco (1:ℝ) s (t:Circle)
  have hv : (v.val:Circle) = t := AddCircle.coe_equivIco
  have he' : Polar.pol r v.val = Polar.pol r t := by
    have h := congrArg (Polar.pol_periodic r).lift hv
    simpa only [Function.Periodic.lift_coe] using h
  have hs : s = v.val := Polar.eq_of_pol_eq hr (he.trans he'.symm)
    (by linarith [v.property.1]) (by linarith [v.property.2])
  rw [hs,hv]

lemma DiffeoAt.unpolar {U : Strip → M} {r t : ℝ} (hr : 0 < r)
    (h : DiffeoAt (U ∘ fun z : Point => Polar.pol z.1 z.2) (r,t)) :
    DiffeoAt U (Polar.pol r t) := by
  obtain ⟨e,hs,he,hi⟩ := Polar.regular_on r t hr
  have ht : Polar.pol r t ∈ e.target := by simpa only [he] using e.map_source hs
  have he' : e.symm (Polar.pol r t) = (r,t) := by simpa only [he] using e.left_inv hs
  let V := U ∘ (fun z : Point => Polar.pol z.1 z.2)
  have hf : DiffeoAt V (e.symm (Polar.pol r t)) := by rw [he']; exact h
  have hu : ContDiffAt ℝ ∞ e (e.symm (Polar.pol r t)) := by
    rw [he]; exact Polar.contDiff_pol.contDiffAt
  apply (DiffeoAt.compose e.symm hf ht (hi.contDiffAt (e.open_target.mem_nhds ht)) hu).congr
  filter_upwards [e.open_target.mem_nhds ht] with p hp
  change U p = U (Polar.pol (e.symm p).1 (e.symm p).2)
  have hl : e (e.symm p) = p := e.right_inv hp
  rw [he] at hl
  exact congrArg U hl.symm

namespace System
variable (S : System A)

def radius (a : S.Side) := S.circ a.val.1 / (2 * π)

def height (a : S.Side) (r : ℝ) := S.radius a * (r - 1)

def scale (a : S.Side) (z : Point) := (z.2,S.height a z.1)

@[simp] lemma height_one (a : S.Side) : S.height a 1 = 0 := by simp [height]

lemma scale_smooth (a : S.Side) : ContDiff ℝ ∞ (S.scale a) := by unfold scale height; fun_prop

lemma scale_deriv (a : S.Side) (z v : Point) :
    fderiv ℝ (S.scale a) z v = (v.2,S.radius a * v.1) := by
  have h := (hasFDerivAt_snd (p := z) (𝕜 := ℝ)).prodMk
    (((hasFDerivAt_fst (p := z) (𝕜 := ℝ)).sub_const 1).const_smul (S.radius a))
  rw [show fderiv ℝ (S.scale a) z = _ from h.fderiv]
  rfl

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

lemma radius_pos (a : S.Side) : 0 < S.radius a := div_pos (S.circ_pos _) (by positivity)

lemma height_pos (a : S.Side) {r : ℝ} : 0 < S.height a r ↔ 1 < r := by
  rw [height,mul_pos_iff_of_pos_left (S.radius_pos _),sub_pos]

lemma height_mono (a : S.Side) : StrictMono (S.height a) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (S.radius_pos _)

lemma scale_injective (a : S.Side) (z : Point) :
    Function.Injective (fderiv ℝ (S.scale a) z) := by
  intro v w h
  rw [S.scale_deriv,S.scale_deriv] at h
  exact Prod.ext (mul_left_cancel₀ (S.radius_pos a).ne' (congrArg Prod.snd h))
    (congrArg Prod.fst h)

def ann (a : S.Side) (p : Point) := S.rim a (angle p,S.height a (rad p))

lemma ann_pol (a : S.Side) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    S.ann a (Polar.pol r t) = S.rim a (t,S.height a r) := by
  have h := pol_angle (Polar.pol r t)
  rw [rad_pol hr.le] at h
  have he := polar_unique hr h
  have ht := congrArg (S.rim_periodic a (S.height a r)).lift he
  unfold ann
  rw [rad_pol hr.le]
  simpa only [Function.Periodic.lift_coe] using ht

lemma ann_diffeo_pol (a : S.Side) {r t : ℝ} (hr : 0 < r)
    (h : |S.height a r| < S.width) : DiffeoAt (S.ann a) (Polar.pol r t) := by
  apply DiffeoAt.unpolar hr
  have hd := S.rim_diffeo a (S.scale a (r,t)) h
  apply (hd.precomp (S.scale_smooth a).contDiffAt (S.scale_injective a _)).congr
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hr)] with z hz
  exact S.ann_pol a z.2 hz

lemma ann_diffeo (a : S.Side) {p : Point} (hr : 0 < rad p)
    (h : |S.height a (rad p)| < S.width) : DiffeoAt (S.ann a) p := by
  simpa only [pol_angle] using S.ann_diffeo_pol a (t := angle p) hr h

/-- 立体投影帽的共形因子。 -/
def conformal (a : S.Side) (p : Point) := 2 * S.radius a / (1 + Polar.sq p)

lemma conformal_pos (a : S.Side) (p : Point) : 0 < S.conformal a p :=
  div_pos (mul_pos (by norm_num) (S.radius_pos _)) (by linarith [Polar.sq_nonneg' p])

lemma ann_square_pol (h : S.Framed) (a : S.Side) (t : ℝ) (v : Point) :
    ‖mfderiv J₂ J₀ (S.ann a) (Polar.pol 1 t) v‖ ^ 2 = S.radius a ^ 2 * Polar.sq v := by
  let P := fun z : Point => Polar.pol z.1 z.2
  have hp : Function.Surjective (fderiv ℝ P (1,t)) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ P (1,t)).toLinearMap)).mp
      (Polar.injective_deriv_pol zero_lt_one)
  obtain ⟨w,rfl⟩ := hp v
  have hd : DiffeoAt (S.ann a) (P (1,t)) :=
    S.ann_diffeo_pol a zero_lt_one (by simpa using S.pos)
  have hg : DifferentiableAt ℝ P (1,t) := Polar.contDiff_pol.differentiable (by simp) _
  have he : S.ann a ∘ P =ᶠ[𝓝 (1,t)] S.rim a ∘ S.scale a := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds zero_lt_one)] with z hz
    exact S.ann_pol a z.2 hz
  have hn : ‖mfderiv J₂ J₀ (S.ann a ∘ P) (1,t) w‖ =
      ‖mfderiv J₂ J₀ (S.rim a ∘ S.scale a) (1,t) w‖ := by
    rw [he.mfderiv_eq]
    exact cast_norm he.self_of_nhds.symm (mfderiv J₂ J₀ (S.rim a ∘ S.scale a) (1,t) w)
  have he' : S.scale a (1,t) = (t,0) := by simp [scale]
  have hr : DiffeoAt (S.rim a) (S.scale a (1,t)) :=
    S.rim_diffeo a _ (by simpa [he'] using S.pos)
  rw [precomp_norm hg hd,precomp_norm ((S.scale_smooth a).differentiable (by simp) _) hr,
    he',S.scale_deriv] at hn
  change ‖mfderiv J₂ J₀ (S.ann a) (P (1,t)) (fderiv ℝ P (1,t) w)‖ ^ 2 = _
  rw [hn,S.rim_square h]
  have hv : Polar.sq (fderiv ℝ P (1,t) w) = w.1^2 + (1*(2*π)*w.2)^2 :=
    Polar.sq_deriv_pol _ _ _
  rw [hv,show S.circ a.val.1 = S.radius a * (2*π) from
    (div_mul_cancel₀ _ (by positivity : 2*π ≠ 0)).symm]
  ring

/-- 赤道上由原曲面的法向坐标拉回的度量，恰好等于半球坐标的度量。 -/
theorem ann_match (h : S.Framed) (a : S.Side) {p : Point} (hp : rad p = 1)
    (v : Point) : ‖mfderiv J₂ J₀ (S.ann a) p v‖ ^ 2 = S.conformal a p ^ 2 * Polar.sq v := by
  have he := S.ann_square_pol h a (angle p) v
  have hm := pol_angle p
  rw [hp] at hm
  rw [hm] at he
  rw [he,conformal,← rad_sq p,hp]
  ring

/-- 帽坐标域及其与切面内部的重合部分。 -/
def patch (a : S.Side) : Set Point := {p | S.height a (rad p) < S.width}

def shell (a : S.Side) : Set Point := {p | S.height a (rad p) ∈ Ioo 0 S.width}

lemma shell_eq (a : S.Side) : S.shell a = S.patch a ∩ {p | 1 < rad p} := by
  ext p
  simp [shell,patch,S.height_pos,and_comm]

omit [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)] in
lemma patch_open (a : S.Side) : IsOpen (S.patch a) :=
  isOpen_lt (continuous_const.mul (rad_cont.sub continuous_const)) continuous_const

lemma shell_open (a : S.Side) : IsOpen (S.shell a) := by
  rw [S.shell_eq]
  exact (S.patch_open _).inter (isOpen_lt continuous_const rad_cont)

lemma patch_mem (a : S.Side) {p : Point} (hp : rad p ≤ 1) : p ∈ S.patch a :=
  ((S.height_mono a).monotone hp).trans_lt ((S.height_one a).trans_lt S.pos)

lemma shell_regular (a : S.Side) {p : Point} (hp : p ∈ S.shell a) :
    DiffeoAt (S.ann a) p := by
  have hr := (S.height_pos _).mp hp.1
  exact S.ann_diffeo a (zero_lt_one.trans hr) ((abs_of_pos hp.1).trans_lt hp.2)

lemma shell_inside (a : S.Side) {p : Point} (hp : p ∈ S.shell a) :
    S.ann a p ∈ Seam.space A := S.rim_inside _ _ hp

lemma shell_unique {a b : S.Side} {p q : Point} (hp : p ∈ S.shell a) (hq : q ∈ S.shell b)
    (he : S.ann a p = S.ann b q) : a = b ∧ p = q := by
  have hs : |angle p - angle q| < 1 := by
    have h₁ := angle_mem p
    have h₂ := angle_mem q
    rw [abs_lt]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  obtain ⟨h₁,h₂,h₃⟩ := S.rim_unique_near hs hp hq he
  subst b
  have h₄ := (S.height_mono _).injective h₃
  exact ⟨rfl,by simpa only [pol_angle] using congrArg₂ Polar.pol h₄ h₂⟩

lemma shell_onto {i : ↥A} (hx : x ∈ S.zone i) (hi : x ∈ Seam.space A) :
    ∃ a : S.Side, a.val.1 = i ∧ ∃ p ∈ S.shell a, S.ann a p = x := by
  obtain ⟨⟨s,r⟩,hr,rfl⟩ := hx
  obtain ⟨a,ha,t,he⟩ := S.rim_onto s r (S.away hi)
  let ρ := 1 + |r| / S.radius a
  have hp : 0 < ρ := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (abs_nonneg _) (S.radius_pos _).le)
  have hv : S.height a ρ = |r| := by
    unfold height ρ
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (S.radius_pos a).ne']
  refine ⟨a,ha,Polar.pol ρ t,?_,by rw [S.ann_pol _ _ hp,hv,he]⟩
  change S.height a (rad (Polar.pol ρ t)) ∈ Ioo 0 S.width
  rw [rad_pol hp.le,hv]
  exact ⟨abs_pos.mpr (S.away hi),hr⟩

lemma shell_image_open (a : S.Side) {D : Set Point} (hD : IsOpen D) (hs : D ⊆ S.shell a) :
    IsOpen (S.ann a '' D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact (S.shell_regular a (hs hp)).image_mem (hD.mem_nhds hp)

end System
end BKP.Tube
