module
public import BKP.SimplexCoefficients
public import BKP.SurfaceBounds

/-!
# 按标准单形的一阶同调表述原曲面的长度定理

下文的 b 全部由重心坐标单形的标准商模计算。通过 comparison 的反向同构搬运基，
路径、参数、长度和数值常数都不变。整数交形式沿同一同构拉回。
-/

@[expose] public noncomputable section
namespace BKP.Simplex
open Manifold Bundle Intersection
open scoped ContDiff Bundle
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000

/-- 标准奇异单形的一维模二 Betti 数。 -/
def betti (X : Type*) [TopologicalSpace X] := Module.finrank (ZMod 2) (H1 (ZMod 2) X)

theorem betti_eq (X : Type*) [TopologicalSpace X] :
    betti X = modTwoRank X := (comparison (ZMod 2) X).finrank_eq

theorem move_basis {R : Type*} [CommRing R] {X : Type*} [MetricSpace X] {b : ℕ}
    {γ : Fin b → ClosedGeodesic X}
    (h : ∃ B : Module.Basis (Fin b) R (Singular.H1 R X),
      ∀ i, B i = Singular.loopClass R (γ i).path) :
    ∃ B : Module.Basis (Fin b) R (H1 R X), ∀ i, B i = loopClass R (γ i).path := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B.map (standard R X),fun i => by rw [Module.Basis.map_apply,hB,standard_loop]⟩

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X] {b : ℕ}

theorem product_mod_two (hr : betti X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (surfaceArea X / b)^((b:ℝ)/2) := by
  obtain ⟨γ,hγ,hℓ⟩ := BKP.product_mod_two ((betti_eq X).symm.trans hr) hb
  exact ⟨γ,move_basis hγ,hℓ⟩

/-- 同一族闭测地线，同时是标准奇异同调的整基和模二基。 -/
theorem product_integral (ho : SurfaceOrientable X) (hr : betti X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (surfaceArea X / b)^((b:ℝ)/2) := by
  obtain ⟨γ,hZ,hF,hℓ⟩ := BKP.product_integral ho ((betti_eq X).symm.trans hr) hb
  exact ⟨γ,move_basis hZ,move_basis hF,hℓ⟩

theorem bkp_product (hr : betti X = b) (hb : 2 ≤ b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log b)^b *
        (surfaceArea X / b)^((b:ℝ)/2) := by
  obtain ⟨γ,hγ,hℓ⟩ := BKP.bkp_product ((betti_eq X).symm.trans hr) hb
  exact ⟨γ,move_basis hγ,hℓ⟩

/-- 对任意定向按比较同构拉回整系数交数，保持两个变量的先后顺序。 -/
def intersection (V : SignedVolume X) : LinearMap.BilinForm ℤ (H1 ℤ X) :=
  V.form.comp (comparison ℤ X).toLinearMap (comparison ℤ X).toLinearMap

theorem intersection_loops (V : SignedVolume X) {x y : X} (p : Path x x) (q : Path y y) :
    intersection V (loopClass ℤ p) (loopClass ℤ q) =
      V.form (Singular.loopClass ℤ p) (Singular.loopClass ℤ q) := by
  change V.form (comparison ℤ X (loopClass ℤ p)) (comparison ℤ X (loopClass ℤ q)) = _
  rw [comparison_loop,comparison_loop]

theorem bkp_signed_pair (V : SignedVolume X) {g : ℕ} (hg : 0 < g) (hr : betti X = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      Set.range c.path ∩ Set.range d.path = {x} ∧
      intersection V (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) := by
  have h : surfaceGenus X = g := by
    rw [surfaceGenus,← betti_eq,hr]
    omega
  obtain ⟨c,d,x,hc,hd,he,hi,hℓ⟩ := BKP.bkp_signed_pair V hg h
  exact ⟨c,d,x,hc,hd,he,by rwa [intersection_loops],hℓ⟩

end BKP.Simplex
