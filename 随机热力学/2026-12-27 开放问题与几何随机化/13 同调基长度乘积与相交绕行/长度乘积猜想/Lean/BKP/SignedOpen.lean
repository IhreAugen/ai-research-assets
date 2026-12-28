module
public import BKP.SignedForm
public import BKP.IntersectionSpan

/-!
# 开子集上整数读数的检验

同调无需有限生成。若整数泛函在每条光滑单圈上为零，模二生成定理允许将任一读数
再次除二，并且商仍是读数。取绝对值最小的非零读数即矛盾。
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
variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace M]
variable {U : Set M}

theorem halve_silent (hu : IsOpen U) (L : H1 ℤ ↥U →ₗ[ℤ] ℤ)
    (h : ∀ c : Rounding.SmoothSimple (Subtype.val : ↥U → M), L (loopClass ℤ c.path) = 0)
    (z : H1 ℤ ↥U) : ∃ w : H1 ℤ ↥U, 2 * L w = L z := by
  have lift (x : H1 F₂ ↥U) : ∃ y, fromInt F₂ y = x ∧ L y = 0 := by
    have hx : x ∈ Submodule.span F₂ (range
        (fun c : Rounding.SmoothSimple (Subtype.val : ↥U → M) => loopClass F₂ c.path)) :=
      (span_simple hu).ge Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨c,rfl⟩ := hx
      exact ⟨_,fromInt_loop F₂ c.path,h c⟩
    | zero => exact ⟨0,map_zero _,map_zero _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨u,rfl,hu⟩ := hx
      obtain ⟨v,rfl,hv⟩ := hy
      exact ⟨u+v,map_add _ _ _,by rw [map_add,hu,hv,add_zero]⟩
    | smul a x _ hx =>
      rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) a with ha|ha
      · rw [ha,zero_smul]
        exact ⟨0,map_zero _,map_zero _⟩
      rwa [ha,one_smul]
  obtain ⟨y,hy,h₀⟩ := lift (fromInt F₂ z)
  obtain ⟨w,hw⟩ := (fromInt_zero_iff 2 (z-y)).mp (by rw [map_sub,hy,sub_self])
  refine ⟨w,?_⟩
  have e := congrArg L hw
  simpa only [map_smul,map_sub,h₀,sub_zero,smul_eq_mul,Nat.cast_ofNat] using e

theorem zero_on_simple_int (hu : IsOpen U) (L : H1 ℤ ↥U →ₗ[ℤ] ℤ)
    (h : ∀ c : Rounding.SmoothSimple (Subtype.val : ↥U → M), L (loopClass ℤ c.path) = 0) :
    L = 0 := by
  ext z
  change L z = 0
  induction hz : (L z).natAbs using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    obtain ⟨w,hw⟩ := halve_silent hu L h z
    by_contra hn
    have := ih (L w).natAbs (by omega) w rfl
    omega

theorem ext_on_simple_int (hu : IsOpen U) (L R : H1 ℤ ↥U →ₗ[ℤ] ℤ)
    (h : ∀ c : Rounding.SmoothSimple (Subtype.val : ↥U → M),
      L (loopClass ℤ c.path) = R (loopClass ℤ c.path)) : L = R :=
  sub_eq_zero.mp (zero_on_simple_int hu (L-R) fun c => sub_eq_zero.mpr (h c))

end BKP.Intersection
