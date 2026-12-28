module
public import BKP.SurfacePair

/-!
# 引理 23 对极小基中任意两个指标成立

从任意逐坐标严格递增的代价出发，先用两个等半径小割角得到唯一性。
最后在同一点提取线性无关的两根单位切向量。
-/
@[expose] public noncomputable section
namespace BKP.Pair
open Set Filter Function Manifold Bundle unitInterval Singular
open scoped ContDiff Bundle Topology ENNReal
local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X => TangentSpace J x)]
  [IsRiemannianManifold J X]

def UnitCrossing (c d : ClosedGeodesic X) (x : X) : Prop :=
  ∃ (s t : I) (v w : TangentSpace J x), c.path s = x ∧ d.path t = x ∧
    HasDerivAt (tangentCoordinates x ∘ run c s 1) v 0 ∧
    HasDerivAt (tangentCoordinates x ∘ run d t 1) w 0 ∧
    ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ LinearIndependent ℝ ![v,w]

theorem unit_of_singleton {c d : ClosedGeodesic X} {x : X}
    (hc : Simple c) (hd : Simple d) (hx : Trace c ∩ Trace d = {x}) :
    UnitCrossing c d x := by
  let _ := continuous_tensor (M := X)
  have hxy : x ∈ Trace c ∩ Trace d := by rw [hx]; exact Set.mem_singleton _
  obtain ⟨s,hs⟩ := hxy.1
  obtain ⟨t,ht⟩ := hxy.2
  let D := tangentCoordinates x
  have hu := local_upper x
  have hl := local_lower x
  obtain ⟨V,hV⟩ := (Diagonal.diagonal_C2 X).in_tangent_chart x
  obtain ⟨Q,hQ⟩ := hV.normal_form hl
  obtain ⟨v,hv,_⟩ := hQ c s hs
  obtain ⟨w,hw,_⟩ := hQ d t ht
  have nv := unit_of_run hu hl hs hv
  have nw := unit_of_run hu hl ht hw
  have hv' := direction_of_run hc s nv hv
  have hw' := direction_of_run hd t nw hw
  rw [hs] at hv'
  rw [ht] at hw'
  have hi := independent_at_crossing (hV.initial_data hu hl) hc hd hx hs hv' hw'
  exact ⟨s,t,v,w,hs,ht,hv,hw,nv,nw,hi⟩

variable [CompactSpace X] {ι : Type*} [Fintype ι]

theorem once_of_strict (B : Module.Basis ι F₂ (H1 F₂ X))
    (γ : ι → ClosedGeodesic X) (hγ : ∀ i, loopClass F₂ (γ i).path = B i)
    (cost : (ι → ℝ) → ℝ)
    (strict : ∀ a b, (∀ i, 0 < a i) → (∀ i, a i ≤ b i) → (∃ i, a i < b i) →
      cost a < cost b)
    (opt : ∀ (D : Module.Basis ι F₂ (H1 F₂ X))
      (base : ι → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      cost (fun i => (γ i).len) ≤ cost (fun i => (p i).length.toReal))
    {i j : ι} (hij : i ≠ j) (x : X) (hx : x ∈ Trace (γ i) ∩ Trace (γ j)) :
    Trace (γ i) ∩ Trace (γ j) = {x} ∧ UnitCrossing (γ i) (γ j) x := by
  let A : Family (loops X) ι := ⟨fun i => asLoop (γ i),B,hγ⟩
  have hp := protected_of_strict A cost strict (fun D => opt D.basis _
    (fun i => (D.curve i).p) (fun i => (D.curve i).finite) D.cls_eq)
  have sp (k : ι) : Speed (A.curve k).len (A.curve k).p := geodesic_speed (γ k)
  have hi : Intrinsic X := riemannian_intrinsic
  have simple (k : ι) : Simple (γ k) := (hp k).simple hi (sp k) (A.cls_ne k)
  have hn : (A.curve i).cls ≠ (A.curve j).cls := by
    intro h
    exact hij (A.basis.injective (((A.cls_eq i).symm.trans h).trans (A.cls_eq j)))
  obtain ⟨δ,hδ,hg⟩ := gap_of_charts (M := X) Plane
  let _ := continuous_tensor (M := X)
  have geo := germ_law_of_square (Diagonal.diagonal_C2 X)
  have hcross := (hp i).transverse (hp j) hi hδ hg geo (sp i) (sp j)
    (A.cls_ne i) (A.cls_ne j) hn hx
  have he : Trace (γ i) ∩ Trace (γ j) = {x} :=
    Set.Subset.antisymm (fun _ hy => (hp i).at_most_one (hp j) hi hδ hg
      (sp i) (sp j) hy hx hcross) (Set.singleton_subset_iff.mpr hx)
  exact ⟨he,unit_of_singleton (simple i) (simple j) he⟩

theorem product_basis_once (B : Module.Basis ι F₂ (H1 F₂ X))
    (γ : ι → ClosedGeodesic X) (hγ : ∀ i, loopClass F₂ (γ i).path = B i)
    (opt : ∀ (D : Module.Basis ι F₂ (H1 F₂ X))
      (base : ι → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      (∏ i, (γ i).len) ≤ ∏ i, (p i).length.toReal)
    {i j : ι} (hij : i ≠ j) (x : X) (hx : x ∈ Trace (γ i) ∩ Trace (γ j)) :
    Trace (γ i) ∩ Trace (γ j) = {x} ∧ UnitCrossing (γ i) (γ j) x := by
  refine once_of_strict B γ hγ (fun a => ∏ i, a i) ?_ opt hij x hx
  rintro a b ha hab ⟨k,hk⟩
  exact Finset.prod_lt_prod₀ (fun j _ => ha j) (fun j _ => hab j)
    ⟨k,Finset.mem_univ _,hk⟩

theorem sum_basis_once (B : Module.Basis ι F₂ (H1 F₂ X))
    (γ : ι → ClosedGeodesic X) (hγ : ∀ i, loopClass F₂ (γ i).path = B i)
    (opt : ∀ (D : Module.Basis ι F₂ (H1 F₂ X))
      (base : ι → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      (∑ i, (γ i).len) ≤ ∑ i, (p i).length.toReal)
    {i j : ι} (hij : i ≠ j) (x : X) (hx : x ∈ Trace (γ i) ∩ Trace (γ j)) :
    Trace (γ i) ∩ Trace (γ j) = {x} ∧ UnitCrossing (γ i) (γ j) x := by
  refine once_of_strict B γ hγ (fun a => ∑ i, a i) ?_ opt hij x hx
  rintro a b _ hab ⟨i,hi⟩
  exact Finset.sum_lt_sum (fun j _ => hab j) ⟨i,Finset.mem_univ _,hi⟩

end BKP.Pair
