module
public import BKP.TubeMetric
public import BKP.IntersectionVolume
public import BKP.CoareaPolarPush

/-!
# 二形式的连续性与拉回

在二维中，最高次交替形式由一组标架上的值决定。检验向量丛截面的连续性时，
在每一点取一组局部标架即可。以下论证不需要光滑的体积形式。
-/
@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea BKP.Intersection
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Tube.Volume

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "A₂" => Plane [⋀^Fin 2]→L[ℝ] ℝ
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
abbrev V (x : X) := TangentSpace J x
abbrev Form (x : X) := V x [⋀^Fin 2]→L[ℝ] ℝ
abbrev TopForm (X : Type*) [TopologicalSpace X] [ChartedSpace Plane X] := ∀ x : X, Form x

variable [IsManifold J ∞ X]

def sectionOf (vol : TopForm X) (x : X) :=
  TotalSpace.mk' A₂ (E := fun y : X => V y [⋀^Fin 2]→L[ℝ] Bundle.Trivial X ℝ y) x (vol x)

abbrev tangent (x : X) := trivializationAt Plane (V (X := X)) x

def coord (vol : TopForm X) (x y : X) : A₂ :=
  ContinuousAlternatingMap.inCoordinates Plane ℝ (E₁ := V (X := X))
    (E₂ := Bundle.Trivial X ℝ) x y x y (vol y)

lemma coord_apply (vol : TopForm X) (x y : X) (z : Fin 2 → Plane) :
    coord vol x y z = vol y (fun i => (tangent x).symmL ℝ y (z i)) := by
  simp [coord,ContinuousAlternatingMap.inCoordinates,tangent,Function.comp_def]

def base : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

lemma coord_ne (vol : TopForm X) (x : X) (hn : vol x ≠ 0) : coord vol x x ≠ 0 := by
  have hx : x ∈ (tangent x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  intro h
  apply hn
  ext v
  have he := congrArg (fun L : A₂ => L (fun i => (tangent x).continuousLinearMapAt ℝ x (v i))) h
  change coord vol x x (fun i => (tangent x).continuousLinearMapAt ℝ x (v i)) = 0 at he
  rw [coord_apply] at he
  simp only [(tangent x).symmL_continuousLinearMapAt hx] at he
  exact he

lemma ratio (L K : A₂) (h : K base ≠ 0) : L = (L base / K base) • K := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have h' : (L.toAlternatingMap base) =
      (((L base / K base) • K).toAlternatingMap base) := by
    change L base = (L base / K base) * K base
    rw [div_mul_cancel₀ _ h]
  rw [L.toAlternatingMap.eq_smul_basis_det base,
    ((L base / K base) • K).toAlternatingMap.eq_smul_basis_det base,h']

lemma continuousAt_of_eval (vol : TopForm X) (x : X) (hn : vol x ≠ 0)
    (he : ∀ v : Fin 2 → ∀ y : X, V y,
      (∀ i, ContinuousAt (fun y => (⟨y,v i y⟩ : TangentBundle J X)) x) →
      ContinuousAt (fun y => vol y (fun i => v i y)) x) :
    ContinuousAt (sectionOf vol) x := by
  have hx : x ∈ (tangent x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let v : Fin 2 → ∀ y : X, V y := fun i y => (tangent x).symmL ℝ y (base i)
  have hv (i : Fin 2) : ContinuousAt (fun y => (⟨y,v i y⟩ : TangentBundle J X)) x := by
    have hy := (tangent x).open_baseSet.mem_nhds hx
    have hc := (tangent x).continuousOn_symm.continuousAt
      (prod_mem_nhds hy (univ_mem : (univ : Set Plane) ∈ 𝓝 (base i)))
    have ha : ContinuousAt (fun y : X => (y,base i)) x := by fun_prop
    apply (hc.comp (f := fun y : X => (y,base i)) ha).congr_of_eventuallyEq
    filter_upwards [hy] with y ht
    unfold v
    rw [(tangent x).symmL_apply ht]
    rfl
  have hd : ContinuousAt (fun y => coord vol x y base) x := by
    simp only [coord_apply]
    exact he v hv
  apply (continuousAt_continuousAlternatingMap_bundle (sectionOf vol)).mpr
  refine ⟨continuousAt_id,?_⟩
  have hz : coord vol x x base ≠ 0 := by
    exact ((coord vol x x).toAlternatingMap.map_basis_ne_zero_iff base).mpr
      (fun h => coord_ne _ _ hn (ContinuousAlternatingMap.toAlternatingMap_injective h))
  have hm := (hd.div continuousAt_const hz).smul
    (continuousAt_const (y := coord vol x x))
  apply hm.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => ratio (coord vol x y) _ hz

/-- 在随基点变化的两条切向量上连续求值。 -/
lemma continuousAt_eval {vol : TopForm X} (hc : Continuous (sectionOf vol))
    {Y : Type*} [TopologicalSpace Y] {u : Y → X} {y : Y}
    (v : Fin 2 → ∀ z : Y, V (u z))
    (hv : ∀ i, ContinuousAt (fun z => (⟨u z,v i z⟩ : TangentBundle J X)) y) :
    ContinuousAt (fun z => vol (u z) (fun i => v i z)) y := by
  have hu : ContinuousAt u y := ((FiberBundle.continuousAt_totalSpace Plane _).mp (hv 0)).1
  have h : ContinuousAt (fun z => coord vol (u y) (u z)) y :=
    ((continuousAt_continuousAlternatingMap_bundle (sectionOf vol ∘ u)).mp
      (hc.continuousAt.comp hu)).2
  let w (z : Y) (i : Fin 2) := ((tangent (u y)) ⟨u z,v i z⟩).2
  have hw : ContinuousAt w y :=
    continuousAt_pi.mpr (fun i => ((FiberBundle.continuousAt_totalSpace Plane _).mp (hv i)).2)
  have hx : u y ∈ (tangent (u y)).baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  apply (h.eval hw).congr_of_eventuallyEq
  filter_upwards [hu.preimage_mem_nhds ((tangent (u y)).open_baseSet.mem_nhds hx)] with z hz
  rw [coord_apply]
  apply congrArg (vol (u z))
  funext i
  rw [(tangent (u y)).symmL_apply hz]
  exact ((tangent (u y)).symm_apply_apply_mk hz (v i z)).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]

def pull (vol : TopForm X) (f : Y → X) : TopForm Y :=
  fun y => (vol (f y)).compContinuousLinearMap (mfderiv J J f y)

omit [IsManifold J ∞ X] in
lemma pull_on (vol : TopForm X) (e : OpenPartialHomeomorph X Y)
    (h : ContMDiffOn J J ∞ e e.source)
    (h' : ContMDiffOn J J ∞ e.symm e.target) {x : X} (hx : x ∈ e.source)
    (v : Fin 2 → V x) :
    pull vol e.symm (e x) (fun i => mfderiv J J e x (v i)) = vol x v := by
  have he := System.deriv_cancel e h h' hx
  change vol (e.symm (e x))
    (fun i => mfderiv J J e.symm (e x) (mfderiv J J e x (v i))) = _
  have hv : (fun i => mfderiv J J e.symm (e x) (mfderiv J J e x (v i))) =
      (fun i => tangentSpaceCast J x (e.symm (e x)) (v i)) := funext (fun i => he _)
  rw [hv,e.left_inv hx]
  rfl

omit [IsManifold J ∞ X] in
lemma pull_on_ne {vol : TopForm X} (hn : ∀ x, vol x ≠ 0)
    (e : OpenPartialHomeomorph X Y)
    (h : ContMDiffOn J J ∞ e e.source)
    (h' : ContMDiffOn J J ∞ e.symm e.target) {x : X} (hx : x ∈ e.source) :
    pull vol e.symm (e x) ≠ 0 := by
  intro h₀
  apply hn x
  ext v
  rw [← pull_on vol e h h' hx v,h₀]
  rfl

variable [IsManifold J ∞ Y]

lemma pull_continuousAt {vol : TopForm X} (hc : Continuous (sectionOf vol))
    {f : Y → X} {y : Y} (hf : ContMDiffAt J J ∞ f y) (hn : pull vol f y ≠ 0) :
    ContinuousAt (sectionOf (pull vol f)) y := by
  apply continuousAt_of_eval _ _ hn
  intro v hv
  let z (i : Fin 2) (x : Y) : TangentBundle J Y := ⟨x,v i x⟩
  apply continuousAt_eval hc (u := f) (v := fun i x => mfderiv J J f x (v i x))
  intro i
  exact (hf.continuousAt_tangentMap (x₀ := z i y) (by simp)).comp (f := z i) (hv i)

omit [IsManifold J ∞ X] [IsManifold J ∞ Y] in
lemma pull_congr {f g : Y → X} {y : Y} (vol : TopForm X) (h : f =ᶠ[𝓝 y] g) :
    pull vol f y = pull vol g y := by
  unfold pull
  rw [h.mfderiv_eq,h.self_of_nhds]
  rfl

abbrev Flat := Point [⋀^Fin 2]→L[ℝ] ℝ

def inPlane (vol : TopForm X) (U : Point → X) (p : Point) : Flat :=
  (vol (U p)).compContinuousLinearMap (mfderiv P J U p)

def fromPlane (W : Point → Flat) (f : Y → Point) : TopForm Y :=
  fun y => (W (f y)).compContinuousLinearMap (mfderiv J P f y)

omit [IsManifold J ∞ Y] in
lemma fromPlane_on (W : Point → Flat) (e : OpenPartialHomeomorph Point Y)
    (h : ContMDiffOn P J ∞ e e.source)
    (h' : ContMDiffOn J P ∞ e.symm e.target) {p : Point} (hp : p ∈ e.source)
    (v : Fin 2 → Point) :
    fromPlane W e.symm (e p) (fun i => mfderiv P J e p (v i)) = W p v := by
  have he := System.deriv_cancel e h h' hp
  change W (e.symm (e p))
    (fun i => mfderiv J P e.symm (e p) (mfderiv P J e p (v i))) = _
  have hv : (fun i => (mfderiv J P e.symm (e p) (mfderiv P J e p (v i)) : Point)) = v :=
    funext (fun _ => he _)
  rw [hv,e.left_inv hp]

omit [IsManifold J ∞ X] [IsManifold J ∞ Y] in
lemma pull_comp (vol : TopForm X) {U : Point → X} {f : Y → Point} {y : Y}
    (hU : ContMDiffAt P J ∞ U (f y)) (hf : ContMDiffAt J P ∞ f y) :
    pull vol (U ∘ f) y = fromPlane (inPlane vol U) f y := by
  unfold pull
  rw [mfderiv_comp y (hU.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  rfl

open AreaForm in
lemma plane_cont_of_axes {W : Point → Flat} {p : Point} (hn : W p axes ≠ 0)
    (hc : ContinuousAt (fun q => W q axes) p) : ContinuousAt W p := by
  have hd : Fintype.card (Fin 2) = Module.finrank ℝ Point := by simp [Point]
  let B := basisOfLinearIndependentOfCardEqFinrank axes_independent hd
  have he : ⇑B = axes := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  apply ((hc.div continuousAt_const hn).smul (continuousAt_const (y := W p))).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro q
  change W q = (W q axes / W p axes) • W p
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have h' : (W q).toAlternatingMap B =
      (((W q axes / W p axes) • W p).toAlternatingMap B) := by
    rw [he]
    change W q axes = (W q axes / W p axes) * W p axes
    rw [div_mul_cancel₀ _ hn]
  rw [(W q).toAlternatingMap.eq_smul_basis_det B,
    ((W q axes / W p axes) • W p).toAlternatingMap.eq_smul_basis_det B,h']

lemma fromPlane_continuousAt {W : Point → Flat} {f : Y → Point} {y : Y}
    (hf : ContMDiffAt J P ∞ f y) (hc : ContinuousAt W (f y))
    (hn : fromPlane W f y ≠ 0) :
    ContinuousAt (sectionOf (fromPlane W f)) y := by
  apply continuousAt_of_eval _ _ hn
  intro v hv
  let z (i : Fin 2) (x : Y) : TangentBundle J Y := ⟨x,v i x⟩
  let w (x : Y) (i : Fin 2) : Point := mfderiv J P f x (v i x)
  have h : ContinuousAt w y := by
    apply continuousAt_pi.mpr
    intro i
    have ht := (hf.continuousAt_tangentMap (x₀ := z i y) (by simp)).comp (f := z i) (hv i)
    have hw : Continuous (fun p : TangentBundle P Point => (p.snd : Point)) :=
      continuous_snd.comp (tangentBundleModelSpaceHomeomorph P).continuous
    exact hw.continuousAt.comp ht
  exact (hc.comp hf.continuousAt).eval h

end BKP.Tube.Volume
