module
public import BKP.SurfaceBasis

/-!
# 直接按长度乘积表述的模二结论

设 b 是模二第一 Betti 数。正秩时使用 log₂(2b)，在 b ≥ 2 时换成
自然对数和统一常数 185。指数 b/2 在实数中计算。
-/
@[expose] public noncomputable section
namespace BKP
open Singular Manifold Bundle
open scoped ContDiff Bundle

variable {M : Type*} [MetricSpace M] {b : ℕ} {C : ℝ}

theorem HasShortBasis.product {R : Type} [CommRing R] (h : HasShortBasis R M b C)
    (hb : 0 < b) (ha : 0 ≤ surfaceArea M) :
    ∃ γ : Fin b → ClosedGeodesic M,
      (∃ B : Module.Basis (Fin b) R (H1 R M), ∀ i, B i = loopClass R (γ i).path) ∧
      (∏ i, (γ i).len) ≤ C ^ b * (surfaceArea M / b) ^ ((b : ℝ) / 2) := by
  obtain ⟨γ,hγ,he⟩ := h
  refine ⟨γ,hγ,?_⟩
  have hp : 0 ≤ ∏ i, (γ i).len := Finset.prod_nonneg (fun i _ => (γ i).len_pos.le)
  have hx : 0 ≤ surfaceArea M / b := by positivity
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg hp _) he b
  rw [Real.rpow_inv_natCast_pow hp hb.ne',mul_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hx,show (1:ℝ) / 2 * b = (b:ℝ) / 2 by ring] at hu
  exact hu

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

theorem product_mod_two (hr : modTwoRank X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ X), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b) ^ b * (surfaceArea X / b) ^ ((b : ℝ) / 2) := by
  subst b
  exact (surface_mod_two X hb).product hb surfaceArea_pos.le

theorem bkp_product (hr : modTwoRank X = b) (hb : 2 ≤ b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log b) ^ b *
        (surfaceArea X / b) ^ ((b : ℝ) / 2) := by
  have hp : 0 < b := by omega
  obtain ⟨γ,hγ,hlen⟩ := product_mod_two hr hp
  refine ⟨γ,hγ,hlen.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (L_pos hp).le) (log_conversion hb).le _
  exact Real.rpow_nonneg (div_nonneg surfaceArea_pos.le (by positivity)) _

end BKP
