module
public import BKP.SurfaceFull

/-!
# 按原文核对长度、同一组整基与模二基、亏格和代数交数

在整数交形式上由反对称性和非退化性得到秩为偶数。
对单交点对，直接验证有向整数交数不为零。
-/
@[expose] public noncomputable section
namespace BKP
open Singular Manifold Bundle Intersection
open scoped ContDiff Bundle Matrix

/-- 字面上的 ln b 版本在 b=1 时会强迫正长度的乘积不超过零。 -/
theorem rank_one_obstruction {Y : Type*} [MetricSpace Y] (c : ℝ)
    (γ : Fin 1 → ClosedGeodesic Y) :
    ¬ (∏ i, (γ i).len) ≤ (c * Real.log (1:ℝ))^1 *
      (surfaceArea Y / 1)^((1:ℝ)/2) := by
  rw [Real.log_one,mul_zero,pow_one,zero_mul,not_le]
  exact Finset.prod_pos (fun i _ => (γ i).len_pos)

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

theorem oriented_rank_even (ho : SurfaceOrientable X) : Even (modTwoRank X) := by
  let V := SignedVolume.choose ho
  let b := surface_integral_basis ho
  let K := LinearMap.BilinForm.toMatrix b V.form
  have hn : K.det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp V.nondegenerate
  have h : Kᵀ = -K := by
    ext i j
    unfold K
    rw [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    exact V.skew (b j) (b i)
  by_contra hh
  have he := congrArg Matrix.det h
  rw [Matrix.det_transpose,Matrix.det_neg,Fintype.card_fin,
    (Nat.not_even_iff_odd.mp hh).neg_one_pow] at he
  omega

theorem product_integral (ho : SurfaceOrientable X) {b : ℕ}
    (hr : modTwoRank X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ X), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (surfaceArea X / b)^((b:ℝ)/2) := by
  subst b
  obtain ⟨γ,hZ,hF,hℓ⟩ := (surface_full X hb).2 ho
  refine ⟨γ,hZ,hF,?_⟩
  have hp : 0 ≤ ∏ i, (γ i).len := Finset.prod_nonneg fun i _ => (γ i).len_pos.le
  have hr : 0 < surfaceArea X := surfaceArea_pos
  have hx : 0 ≤ surfaceArea X / modTwoRank X := by positivity
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hℓ (modTwoRank X)
  rw [Real.rpow_inv_natCast_pow hp hb.ne',mul_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hx,show (1:ℝ) / 2 * modTwoRank X = (modTwoRank X:ℝ) / 2 by ring] at hu
  exact hu

/-- 亏格取模二第一 Betti 数的一半。 -/
def surfaceGenus (Y : Type*) [TopologicalSpace Y] := modTwoRank Y / 2

theorem twice_genus (ho : SurfaceOrientable X) : modTwoRank X = 2 * surfaceGenus X := by
  obtain ⟨k,hk⟩ := oriented_rank_even ho
  unfold surfaceGenus
  omega

/-- 3.9 中的非零代数交数，取任意给定定向。 -/
theorem bkp_signed_pair (V : SignedVolume X) {g : ℕ} (hg : 0 < g)
    (hr : surfaceGenus X = g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      Set.range c.path ∩ Set.range d.path = {x} ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) := by
  have hb := twice_genus V.orientable
  rw [hr] at hb
  obtain ⟨c,d,x,_,_,_,_,hc,hd,hj,hx,_,_,_,_,_,_,_,hl,_⟩ :=
    bkp_pair V.orientable hg hb
  refine ⟨c,d,x,hc,hd,hx,?_,hl⟩
  change surfaceForm X (loopClass F₂ c.path) (loopClass F₂ d.path) = 1 at hj
  have he := V.form_reduce (loopClass ℤ c.path) (loopClass ℤ d.path)
  rw [fromInt_loop,fromInt_loop,hj] at he
  intro h
  rw [h,Int.cast_zero] at he
  exact zero_ne_one he

end BKP
