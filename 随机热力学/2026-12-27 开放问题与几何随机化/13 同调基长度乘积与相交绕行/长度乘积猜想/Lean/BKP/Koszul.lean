module
public import BKP.DistanceGerm
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# 从局部最短弧得到 Levi-Civita 测地线方程

取光滑速度延拓 X 与上一节的距离势 φ。沿曲线微分内积等式，
横向则微分函数 ‖X‖² − 2 dφ(X) 的局部极小值条件。
两式代入 Koszul 公式，由实函数上的李括号公式消去全部项。
-/

@[expose] public noncomputable section
namespace BKP.GeodesicODE
open Set Filter Manifold Bundle Function unitInterval
open scoped ContDiff Bundle Topology RealInnerProductSpace
local notation "J" => 𝓘(ℝ, Plane)
local notation "R₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]

open VectorField CovariantDerivative

theorem min_zero {f : M → ℝ} {x : M} (h : IsLocalMin f x) (v : TangentSpace J x) :
    mvfderiv J f x v = 0 := by
  let C := extChartAt J x
  have hm : IsLocalMin (f ∘ C.symm) (C x) := by
    change ∀ᶠ y in 𝓝 (C x), f (C.symm (C x)) ≤ f (C.symm y)
    have hh : ∀ᶠ z in 𝓝 (C.symm (C x)), f (C.symm (C x)) ≤ f z := by
      rw [C.left_inv (mem_extChartAt_source x)]
      exact h
    exact (continuousAt_extChartAt_symm x).eventually hh
  rw [ScalarBracket.chart_center,hm.fderiv_eq_zero]
  rfl

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

local notation "TM" => ModelWithCorners.prod J J
variable {X Y : ∀ z : M, TangentSpace J z} {x : M} {φ : M → ℝ}

theorem stationary {a : ℝ}
    (hX : MDifferentiableAt J TM (fun z => (X z : TangentBundle J M)) x)
    (hφ : ∀ᶠ y in 𝓝 x, ContMDiffAt J R₁ ∞ φ y) (hx : ‖X x‖ = a)
    (hl : ∀ y z, φ z - φ y ≤ a * dist y z)
    (he : ∀ v : TangentSpace J x, ⟪X x,v⟫ = mvfderiv J φ x v)
    (v : TangentSpace J x) :
    mvfderiv J (fun z => ⟪X z,X z⟫) x v =
      2 * mvfderiv J (fun z => mvfderiv J φ z (X z)) x v := by
  let f : M → ℝ := fun z => ⟪X z,X z⟫
  let g : M → ℝ := fun z => mvfderiv J φ z (X z)
  have hm : IsLocalMin (f - (2:ℝ) • g) x := by
    have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt J R₁ φ y :=
      hφ.mono (fun _ h => h.mdifferentiableAt (by simp))
    filter_upwards [hd] with y hy
    change f x - 2 * g x ≤ f y - 2 * g y
    have heq : g x = a^2 := (he (X x)).symm.trans (by rw [real_inner_self_eq_norm_sq,hx])
    have hle : g y ≤ a * ‖X y‖ := bound hy hl _
    dsimp only [f]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,heq]
    nlinarith [sq_nonneg (a - ‖X y‖)]
  have eg : MDifferentiableAt J R₁ g x :=
    ScalarBracket.direction_differentiable hX (hφ.self_of_nhds.of_le (by simp))
  have ef : MDifferentiableAt J R₁ f x :=
    MDifferentiableAt.inner_bundle (E := fun z : M => TangentSpace J z) hX hX
  have hz := min_zero hm v
  rw [mvfderiv_sub ef (eg.const_smul _),mvfderiv_const_smul] at hz
  exact sub_eq_zero.mp (show mvfderiv J f x v - 2 * mvfderiv J g x v = 0 from hz)

omit [IsRiemannianManifold J M] in
theorem along_field {u : ℝ → M} {t : ℝ}
    (hu : MDifferentiableAt R₁ J u t)
    (hX : MDifferentiableAt J TM (fun z => (X z : TangentBundle J M)) (u t))
    (hY : MDifferentiableAt J TM (fun z => (Y z : TangentBundle J M)) (u t))
    (hφ : ContMDiffAt J R₁ ∞ φ (u t)) (hx : X (u t) = mfderiv R₁ J u t 1)
    (he : ∀ᶠ s in 𝓝 t, ∀ w : TangentSpace J (u s), ⟪X (u s),w⟫ = mvfderiv J φ (u s) w) :
    mvfderiv J (fun z => ⟪X z,Y z⟫) (u t) (X (u t)) =
      mvfderiv J (fun z => mvfderiv J φ z (Y z)) (u t) (X (u t)) := by
  have hf : MDifferentiableAt J R₁ (fun z => ⟪X z,Y z⟫) (u t) :=
    MDifferentiableAt.inner_bundle (E := fun z : M => TangentSpace J z) hX hY
  have hg := ScalarBracket.direction_differentiable hY (hφ.of_le (by simp))
  rw [hx]
  apply (derivative hu hf).unique
  apply (derivative hu hg).congr_of_eventuallyEq
  exact he.mono (fun s h => h (Y (u s)))

omit [IsRiemannianManifold J M] in
local instance cOne :
    IsContMDiffRiemannianBundle J 1 Plane (fun x : M => TangentSpace J x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- 对沿曲线与速度相同的任意可微延拓，Levi-Civita 加速度都为零。 -/
theorem zero_acceleration (c : ClosedGeodesic M) (t : ℝ)
    (hX : MDifferentiableAt J TM (fun z => (X z : TangentBundle J M))
      (Rounding.run c.path t))
    (hx : ∀ᶠ s in 𝓝 t, X (Rounding.run c.path s) = mfderiv R₁ J (Rounding.run c.path) s 1) :
    leviCivitaConnection J M X (Rounding.run c.path t)
      (mfderiv R₁ J (Rounding.run c.path) t 1) = 0 := by
  let u := Rounding.run c.path
  obtain ⟨φ,hl,hφ,hcal⟩ := calibrated c t
  have he : ∀ᶠ s in 𝓝 t, ∀ w : TangentSpace J (u s),
      ⟪X (u s),w⟫ = mvfderiv J φ (u s) w := by
    filter_upwards [hx,hcal] with s hs hc
    rw [show X (u s) = _ from hs]
    exact hc
  have hw : ‖X (u t)‖ = c.len := by rw [show X (u t) = _ from hx.self_of_nhds,speed]
  rw [← hx.self_of_nhds]
  apply injective_inner_mdifferentiableAt_section J Plane (TangentSpace J) (u t)
  funext Y hY
  change ⟪leviCivitaConnection J M X (u t) (X (u t)),Y (u t)⟫ = ⟪(0:TangentSpace J (u t)),Y (u t)⟫
  have hK := (isLeviCivitaConnection_leviCivitaConnection J).apply_eq J hX hX hY
  have hs := stationary hX hφ hw hl he.self_of_nhds (Y (u t))
  have ht := along_field ((smooth c t).mdifferentiableAt (by simp)) hX hY
    hφ.self_of_nhds hx.self_of_nhds he
  have hb := ScalarBracket.mvfderiv_mlieBracket hX hY hφ.self_of_nhds
  have hxy : (fun z => ⟪Y z,X z⟫) = (fun z => ⟪X z,Y z⟫) :=
    funext fun _ => real_inner_comm _ _
  refine hK.trans ?_
  dsimp only
  rw [inner_zero_left,hxy,mlieBracket_self,Pi.zero_apply,inner_zero_right,
    mlieBracket_swap (V := Y) (W := X),Pi.neg_apply,inner_neg_right]
  rw [show ⟪X (u t),mlieBracket J X Y (u t)⟫ = _ from he.self_of_nhds _,hb,hs,ht]
  ring

/-- 存在光滑局部速度延拓，且其 Levi-Civita 加速度为零。 -/
theorem geodesic_equation (c : ClosedGeodesic M) (t : ℝ) :
    let u := Rounding.run c.path
    ∃ X : ∀ z : M, TangentSpace J z,
      ContMDiffAt J TM ∞ (fun z => (X z : TangentBundle J M)) (u t) ∧
      (∀ᶠ s in 𝓝 t, X (u s) = mfderiv R₁ J u s 1) ∧
      leviCivitaConnection J M X (u t) (mfderiv R₁ J u t 1) = 0 := by
  obtain ⟨X,hX,he⟩ := VelocityField.extend c t
  exact ⟨X,hX,he,zero_acceleration c t (hX.mdifferentiableAt (by simp)) he⟩

end BKP.GeodesicODE
