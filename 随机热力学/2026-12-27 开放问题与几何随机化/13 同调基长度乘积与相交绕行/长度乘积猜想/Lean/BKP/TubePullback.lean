module
public import BKP.TubeComparison
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Connected.HausdorffMeasure

/-!
# 封帽曲面上两个参考张量

原面和闭帽分别用原度量和立体投影度量。此处仅作逐点定义和正定性检验。
-/

@[expose] public noncomputable section
open scoped Classical Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open Topology BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000

namespace System
variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

variable [Nonempty M]

abbrev Form (y : S.Capped) := TangentSpace J₀ y →L[ℝ] TangentSpace J₀ y →L[ℝ] ℝ

def pullForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : S.Capped} (A : TangentSpace J₀ y →L[ℝ] E) : S.Form y := by
  change Plane →L[ℝ] E at A
  exact (innerSL ℝ).bilinearComp A A

lemma pullForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : S.Capped} (A : TangentSpace J₀ y →L[ℝ] E) (v w : TangentSpace J₀ y) :
    S.pullForm A v w = ⟪A v,A w⟫ := rfl

def bodyL (y : S.Capped) : S.Form y :=
  S.pullForm (mfderiv J₀ J₀ S.fromSurface.symm y)

def capL (a : S.Side) (y : S.Capped) : S.Form y :=
  (S.conformal a ((S.attach_chart a).symm y))^2 •
    S.pullForm (coordinates.symm.toContinuousLinearMap.comp
      (mfderiv J₀ J₂ (S.attach_chart a).symm y))

def reference (y : S.Capped) : S.Form y :=
  match y with
  | .base x => S.bodyL (.base x)
  | .disk a p => S.capL a (.disk a p)

section Cancel
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace E Y] [ChartedSpace H Z]
local notation "JE" => 𝓘(ℝ,E)
local notation "JH" => 𝓘(ℝ,H)

lemma deriv_cancel (e : OpenPartialHomeomorph Y Z)
    (h : ContMDiffOn JE JH ∞ e e.source)
    (h' : ContMDiffOn JH JE ∞ e.symm e.target) {y : Y} (hy : y ∈ e.source) :
    Function.LeftInverse (mfderiv JH JE e.symm (e y)) (mfderiv JE JH e y) := by
  have eq : e.symm ∘ e =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    exact e.left_inv hz
  have hf := (h.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hg := (h'.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt
    (by simp)
  intro v
  have he := congr($(mfderiv_comp y hg hf) v)
  rw [eq.mfderiv_eq,mfderiv_id] at he
  exact he.symm

end Cancel

lemma coordinates_sq (v : Point) : ‖coordinates.symm v‖ ^ 2 = Polar.sq v := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  rfl

lemma form_smul {y : S.Capped} (L : S.Form y) (r : ℝ) (v w : TangentSpace J₀ y) :
    (r • L) v w = r * L v w := rfl

lemma bodyL_apply (y : S.Capped) (v : TangentSpace J₀ y) :
    S.bodyL y v v = ‖mfderiv J₀ J₀ S.fromSurface.symm y v‖^2 := by
  rw [bodyL,pullForm_apply,real_inner_self_eq_norm_sq]

lemma capL_apply (a : S.Side) (y : S.Capped) (v : TangentSpace J₀ y) :
    S.capL a y v v = S.conformal a ((S.attach_chart a).symm y) ^ 2 *
      Polar.sq (mfderiv J₀ J₂ (S.attach_chart a).symm y v) := by
  simp only [capL,form_smul,pullForm_apply,
    real_inner_self_eq_norm_sq,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    coordinates_sq]
  rfl

lemma reference_symm (y : S.Capped) (v w : TangentSpace J₀ y) :
    S.reference y v w = S.reference y w v := by
  cases y <;> simp only [reference,bodyL,capL,form_smul,
    pullForm_apply] <;> rw [real_inner_comm]

lemma reference_on_body {y : S.Capped} (hy : y ∈ S.fromSurface.target) :
    S.reference y = S.bodyL y := by
  rw [S.from_surface_target] at hy
  obtain ⟨x,rfl⟩ := hy
  rfl

lemma reference_on_cap (a : S.Side) {p : Point} (hp : rad p ≤ 1) :
    S.reference (S.attach_chart a p) = S.capL a (S.attach_chart a p) := by
  rw [attach_chart_apply,S.attach_disk _ _ hp]
  rfl

lemma reference_pos (y : S.Capped) (v : TangentSpace J₀ y) (hv : v ≠ 0) :
    0 < S.reference y v v := by
  cases y with
  | base x =>
    have hx : Capped.base x ∈ S.fromSurface.target := by
      rw [S.from_surface_target]
      exact mem_range_self _
    have hi := (deriv_cancel S.fromSurface.symm S.surface_smooth_symm S.surface_smooth hx).injective
    rw [S.reference_on_body hx,S.bodyL_apply]
    apply sq_pos_of_pos
    exact norm_pos_iff.mpr (by intro h; exact hv (hi (h.trans (map_zero _).symm)))
  | disk a p =>
    have hi := (deriv_cancel (S.attach_chart a).symm (S.attach_smooth_symm a)
      (S.attach_smooth a) (S.disk_target a p)).injective
    let w : Point := mfderiv J₀ J₂ (S.attach_chart a).symm (Capped.disk a p) v
    have hn : w ≠ 0 := by intro h; exact hv (hi (h.trans (map_zero _).symm))
    have hp : 0 < Polar.sq w := by
      rw [← coordinates_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hn))
    change 0 < S.capL a (Capped.disk a p) v v
    rw [S.capL_apply]
    exact mul_pos (sq_pos_of_pos (S.conformal_pos _ _)) hp

lemma reference_body (x : M) (hx : x ∈ Seam.space A) (v : TangentSpace J₀ x) :
    let w := mfderiv J₀ J₀ S.fromSurface x v
    S.reference (S.fromSurface x) w w = ‖v‖ ^ 2 := by
  have hy : x ∈ S.fromSurface.source := S.from_surface_source.symm ▸ hx
  have he := deriv_cancel S.fromSurface S.surface_smooth S.surface_smooth_symm hy v
  dsimp only
  rw [S.reference_on_body (S.fromSurface.map_source hy),S.bodyL_apply,he]
  exact congrArg (fun t : ℝ => t^2) (cast_norm (S.fromSurface.left_inv hy).symm v)

lemma reference_cap (a : S.Side) (p : Point) (hp : rad p ≤ 1) (v : Point) :
    let w := mfderiv J₂ J₀ (S.attach a) p v
    S.reference (S.attach a p) w w = S.conformal a p ^ 2 * Polar.sq v := by
  have hy : p ∈ (S.attach_chart a).source := S.patch_mem a hp
  have he := deriv_cancel (S.attach_chart a) (S.attach_smooth a) (S.attach_smooth_symm a) hy v
  change S.reference (S.attach_chart a p) (mfderiv J₂ J₀ (S.attach_chart a) p v)
    (mfderiv J₂ J₀ (S.attach_chart a) p v) = _
  rw [S.reference_on_cap a hp,S.capL_apply,(S.attach_chart a).left_inv hy]
  exact congrArg (fun w : Point => S.conformal a p ^ 2 * Polar.sq w) he

end System
end BKP.Tube
