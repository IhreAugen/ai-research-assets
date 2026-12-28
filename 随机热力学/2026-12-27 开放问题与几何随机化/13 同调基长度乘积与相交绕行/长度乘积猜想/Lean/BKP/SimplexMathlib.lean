module
public import BKP.SimplexFunctor
public import BKP.SimplexBounds

/-!
# 直接以 Mathlib 奇异同调函子为目标的长度定理

本文件中的 H 是 AlgebraicTopology.singularHomologyFunctor 在一阶的实际值。
loop 是由闭路对应的单个奇异一单形经过余积包含和同调投影得到的元素。
通过自然同构把原定理的同一组测地线送到这些类，不改变长度。
-/

@[expose] public noncomputable section
namespace BKP.Simplex.MathlibHomology
open CategoryTheory AlgebraicTopology Manifold Bundle Intersection
open scoped ContDiff Bundle
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000

/-- 非约化一阶奇异同调，取模范畴中的 R 作为系数对象。 -/
abbrev H (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :=
  ↥(((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj (TopCat.of X))

def loop (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {x : X}
    (p : Path x x) : H R X := MathlibChain.pathClass R (TopCat.of X) p

def betti (X : Type) [TopologicalSpace X] := Module.finrank (ZMod 2) (H (ZMod 2) X)

theorem betti_eq (X : Type) [TopologicalSpace X] :
    betti X = modTwoRank X := (mathlibEquiv (ZMod 2) X).finrank_eq.symm

theorem move_basis {R : Type} [CommRing R] {X : Type} [MetricSpace X] {b : ℕ}
    {γ : Fin b → ClosedGeodesic X}
    (h : ∃ B : Module.Basis (Fin b) R (Singular.H1 R X),
      ∀ i, B i = Singular.loopClass R (γ i).path) :
    ∃ B : Module.Basis (Fin b) R (H R X), ∀ i, B i = loop R (γ i).path := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B.map (mathlibEquiv R X),fun i => ?_⟩
  rw [Module.Basis.map_apply,hB]
  exact mathlibEquiv_loop R (γ i).path

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X] {b : ℕ}

theorem product_mod_two (hr : betti X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) X),
        ∀ i, B i = loop (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (surfaceArea X / b)^((b:ℝ)/2) := by
  obtain ⟨γ,hγ,hℓ⟩ := BKP.product_mod_two ((betti_eq X).symm.trans hr) hb
  exact ⟨γ,move_basis hγ,hℓ⟩

theorem product_integral (ho : SurfaceOrientable X) (hr : betti X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H ℤ X), ∀ i, B i = loop ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) X),
        ∀ i, B i = loop (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (surfaceArea X / b)^((b:ℝ)/2) := by
  obtain ⟨γ,hZ,hF,hℓ⟩ := BKP.product_integral ho ((betti_eq X).symm.trans hr) hb
  exact ⟨γ,move_basis hZ,move_basis hF,hℓ⟩

theorem bkp_product (hr : betti X = b) (hb : 2 ≤ b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) X),
        ∀ i, B i = loop (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log b)^b *
        (surfaceArea X / b)^((b:ℝ)/2) := by
  obtain ⟨γ,hγ,hℓ⟩ := BKP.bkp_product ((betti_eq X).symm.trans hr) hb
  exact ⟨γ,move_basis hγ,hℓ⟩

/-- 交形式仍由曲面上的有向局部计数给出，沿自然同构搬到 Mathlib 的同调模上。 -/
def intersection (V : SignedVolume X) : LinearMap.BilinForm ℤ (H ℤ X) :=
  V.form.comp (mathlibEquiv ℤ X).symm.toLinearMap (mathlibEquiv ℤ X).symm.toLinearMap

theorem intersection_loops (V : SignedVolume X) {x y : X} (p : Path x x) (q : Path y y) :
    intersection V (loop ℤ p) (loop ℤ q) =
      V.form (Singular.loopClass ℤ p) (Singular.loopClass ℤ q) := by
  change V.form ((mathlibEquiv ℤ X).symm (loop ℤ p))
    ((mathlibEquiv ℤ X).symm (loop ℤ q)) = _
  rw [loop,loop,← mathlibEquiv_loop,← mathlibEquiv_loop,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem bkp_signed_pair (V : SignedVolume X) {g : ℕ} (hg : 0 < g) (hr : betti X = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      Set.range c.path ∩ Set.range d.path = {x} ∧
      intersection V (loop ℤ c.path) (loop ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) := by
  have h : surfaceGenus X = g := by
    rw [surfaceGenus,← betti_eq,hr]
    omega
  obtain ⟨c,d,x,hc,hd,he,hi,hℓ⟩ := BKP.bkp_signed_pair V hg h
  exact ⟨c,d,x,hc,hd,he,by rwa [intersection_loops],hℓ⟩

end BKP.Simplex.MathlibHomology
