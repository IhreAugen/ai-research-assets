module
public import BKP.TubeSpeed

/-!
# 归一化弧长周期与领圈度量

以走完一圈为时间一，作光滑严格递增的弧长换元。对双倍覆盖的
边界分支，归一化速度相应翻倍。在中心处记录切向与法向的度量。
-/

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff RealInnerProductSpace Bundle
open MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

def phase (c : Seam.Loop M) (t : ℝ) :=
  (∫ u in (0:ℝ)..t, velocity (run c.path) u) / c.path.length.toReal

@[simp] lemma phase_zero (c : Seam.Loop M) : phase c 0 = 0 := by simp [phase]

variable [IsManifold J₀ ∞ M] [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

@[simp] lemma phase_one (c : Seam.Loop M) : phase c 1 = 1 := by
  unfold phase
  rw [← length_real,div_self (length_positive c).ne']

lemma phase_deriv (c : Seam.Loop M) (t : ℝ) :
    HasDerivAt (phase c) (velocity (run c.path) t / c.path.length.toReal) t := by
  have hc := (smooth_velocity c).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).div_const _

lemma phase_smooth (c : Seam.Loop M) : ContDiff ℝ ∞ (phase c) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (phase_deriv c t).differentiableAt,?_⟩
  rw [show deriv (phase c) = fun t => velocity (run c.path) t / c.path.length.toReal
    from funext (fun t => (phase_deriv c t).deriv)]
  exact (smooth_velocity c).div_const _

lemma phase_mono (c : Seam.Loop M) : StrictMono (phase c) :=
  strictMono_of_deriv_pos (fun t => (phase_deriv c t).deriv.symm ▸
    div_pos (velocity_pos c t) (length_positive c))

lemma phase_add (c : Seam.Loop M) (s : ℝ) : phase c (s+1) = phase c s + 1 := by
  let g := fun t => phase c (t+1) - phase c t
  have h (t : ℝ) : HasDerivAt g 0 t := by
    have hd := ((phase_deriv c (t+1)).comp t (h := fun t => t+1)
      ((hasDerivAt_id' t).add_const 1)).sub (phase_deriv c t)
    rw [velocity_periodic c t,mul_one,sub_self] at hd
    exact hd
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) s 0
  simpa [g,sub_eq_iff_eq_add',add_comm] using he

lemma phase_int (c : Seam.Loop M) (n : ℤ) : phase c n = n := by
  have hh : Function.Periodic (fun t => phase c t - t) 1 := by
    intro t
    simp [phase_add]
  have he := hh.int_mul n 0
  simpa [sub_eq_zero] using he

lemma phase_surj (c : Seam.Loop M) : Function.Surjective (phase c) := by
  intro y
  have hm : y ∈ Icc (phase c (⌊y⌋ : ℝ)) (phase c (⌈y⌉ : ℝ)) := by
    rw [phase_int,phase_int]
    exact ⟨Int.floor_le _,Int.le_ceil _⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc
    ((Int.floor_le y).trans (Int.le_ceil _)) (phase_smooth c).continuous.continuousOn hm
  exact ⟨t,ht⟩

def phaseIso (c : Seam.Loop M) : ℝ ≃o ℝ :=
  (phase_mono c).orderIsoOfSurjective _ (phase_surj c)

def clock (c : Seam.Loop M) : ℝ → ℝ := (phaseIso c).symm

@[simp] lemma phase_clock (c : Seam.Loop M) (t : ℝ) : phase c (clock c t) = t :=
  (phaseIso c).apply_symm_apply _

@[simp] lemma clock_phase (c : Seam.Loop M) (t : ℝ) : clock c (phase c t) = t :=
  (phaseIso c).symm_apply_apply _

@[simp] lemma clock_zero (c : Seam.Loop M) : clock c 0 = 0 := by
  apply (phase_mono c).injective
  simp

lemma clock_add (c : Seam.Loop M) (t : ℝ) : clock c (t+1) = clock c t + 1 := by
  apply (phase_mono c).injective
  rw [phase_clock,phase_add,phase_clock]

lemma clock_mono (c : Seam.Loop M) : StrictMono (clock c) := (phaseIso c).symm.strictMono

lemma phase_linear (c : Seam.Loop M) (s : ℝ) :
    ∃ L : ℝ ≃L[ℝ] ℝ, HasFDerivAt (phase c) (L : ℝ →L[ℝ] ℝ) s := by
  let d := velocity (run c.path) s / c.path.length.toReal
  have hd : d ≠ 0 := (div_pos (velocity_pos c s) (length_positive c)).ne'
  let A := ContinuousLinearMap.toSpanSingleton ℝ d
  have hi : Function.Injective A := by
    intro t u h
    exact mul_right_cancel₀ hd h
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),(phase_deriv c s).hasFDerivAt⟩

lemma clock_smooth (c : Seam.Loop M) : ContDiff ℝ ∞ (clock c) := by
  choose L hL using phase_linear c
  exact (phaseIso c).toHomeomorph.contDiff_symm (f₀' := L) hL (phase_smooth c)

lemma clock_deriv (c : Seam.Loop M) (s : ℝ) :
    HasDerivAt (clock c) (c.path.length.toReal / velocity (run c.path) (clock c s)) s := by
  let e := (phaseIso c).toHomeomorph.toOpenPartialHomeomorph
  have ht : s ∈ e.target := mem_univ _
  rw [← inv_div]
  exact e.hasDerivAt_symm ht
    (div_pos (velocity_pos c (clock c s)) (length_positive c)).ne' (phase_deriv c _)

namespace System
variable (S : System A)

/-- 以单位时间走完一个边界圆，对单侧切缝走原圈两周。 -/
def param (i : ↥A) (t : ℝ) := clock i.val (S.turns i * t)
def arg (i : ↥A) (t : ℝ) := S.param i t / S.turns i

omit [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsManifold J₀ ∞ M] [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)] in
def circ (i : ↥A) := i.val.path.length.toReal * S.turns i

lemma circ_pos (i : ↥A) : 0 < S.circ i := mul_pos (length_positive _) (S.turns_pos _)

lemma param_deriv (i : ↥A) (t : ℝ) :
    HasDerivAt (S.param i) (S.circ i / velocity (run i.val.path) (S.param i t)) t := by
  have hd := (clock_deriv i.val (S.turns i * t)).comp t (h := fun t => S.turns i * t)
    ((hasDerivAt_id' t).const_mul (S.turns i))
  rw [mul_one,div_mul_eq_mul_div] at hd
  exact hd

lemma param_smooth (i : ↥A) : ContDiff ℝ ∞ (S.param i) :=
  (clock_smooth i.val).comp (contDiff_const.mul contDiff_id)

lemma param_mono (i : ↥A) : StrictMono (S.param i) :=
  fun _ _ h => clock_mono _ (mul_lt_mul_of_pos_left h (S.turns_pos i))

lemma param_add (i : ↥A) (t : ℝ) : S.param i (t+1) = S.param i t + S.turns i := by
  unfold param
  rcases (S.band i).signs with h | h
  · rw [S.turns_one _ h,one_mul,one_mul,clock_add]
  rw [S.turns_two _ h,show 2 * (t+1) = 2*t + 1 + 1 by ring,clock_add,clock_add]
  ring

lemma arg_add (i : ↥A) (t : ℝ) : S.arg i (t+1) = S.arg i t + 1 := by
  unfold arg
  rw [param_add,add_div,div_self (S.turns_pos _).ne']

lemma arg_mono (i : ↥A) : StrictMono (S.arg i) :=
  fun _ _ h => div_lt_div_of_pos_right (S.param_mono i h) (S.turns_pos i)

lemma arg_surj (i : ↥A) : Function.Surjective (S.arg i) := by
  intro t
  refine ⟨phase i.val (t * S.turns i) / S.turns i,?_⟩
  unfold arg param
  rw [mul_div_cancel₀ _ (S.turns_pos i).ne',clock_phase,mul_div_cancel_right₀ _ (S.turns_pos i).ne']

end System

end BKP.Tube
