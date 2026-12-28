import BKP.SurfaceBounds

/-!
# 外部读者用的最小核对文件

不导入项目总入口和审计脚本。直接写出环境、闭路、基和乘积。
在本目录执行 lake env lean Verify.lean。
-/

open BKP BKP.Singular Manifold Bundle MeasureTheory Set unitInterval
open scoped ContDiff Bundle ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

example {b : ℕ} (rank : Module.finrank (ZMod 2) (H1 (ZMod 2) X) = b)
    (hb : 2 ≤ b) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    ∃ (x : Fin b → X) (γ : ∀ i, Path (x i) (x i)),
      (∀ i, 0 < (γ i).length ∧ (γ i).length < ⊤ ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I,
          let u := min |(s : ℝ) - t| (1 - |(s : ℝ) - t|)
          u < δ → dist (γ i s) (γ i t) = (γ i).length.toReal * u) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i)) ∧
      (∏ i, (γ i).length.toReal) ≤ (185 * Real.log b) ^ b *
        ((Real.pi / 4) * (μH[2] (univ : Set X)).toReal / b) ^ ((b : ℝ) / 2) := by
  obtain ⟨c,hc,hℓ⟩ := bkp_product (X := X) rank hb
  exact ⟨fun i => (c i).base,fun i => (c i).path,
    fun i => ⟨(c i).positive,lt_top_iff_ne_top.mpr (c i).rectifiable,(c i).localMin⟩,hc,hℓ⟩

example (ho : SurfaceOrientable X) {g : ℕ} (hg : 0 < g)
    (hr : Module.finrank (ZMod 2) (H1 (ZMod 2) X) = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧
      Intersection.surfaceForm X (loopClass F₂ c.path) (loopClass F₂ d.path) = 1 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) := by
  obtain ⟨c,d,x,_,_,_,_,hc,hd,hj,hx,_,_,_,_,_,_,_,hl,_⟩ := bkp_pair ho hg hr
  exact ⟨c,d,x,hc,hd,hx,hj,hl⟩

#print axioms BKP.surface_mod_two
#print axioms BKP.bkp_product
#print axioms BKP.bkp_pair

/- 对可定向曲面，先选闭测地线，再分别检验两种基，最后对同一批闭路计长。 -/
example (ho : SurfaceOrientable X) {b : ℕ}
    (rank : Module.finrank (ZMod 2) (H1 (ZMod 2) X) = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).path.length.toReal) ≤ (64 * L b)^b *
        (surfaceArea X / b)^((b:ℝ)/2) :=
  product_integral ho rank hb

example (V : Intersection.SignedVolume X) {g : ℕ} (hg : 0 < g)
    (hr : modTwoRank X = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) :=
  bkp_signed_pair V hg (by unfold surfaceGenus; omega)

#print axioms BKP.surface_integer
#print axioms BKP.surface_full
#print axioms BKP.product_integral
#print axioms BKP.bkp_signed_pair
