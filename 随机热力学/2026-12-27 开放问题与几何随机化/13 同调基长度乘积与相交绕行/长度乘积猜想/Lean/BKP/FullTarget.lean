module

public import BKP.CoreIntegral
public import BKP.AreaPositive
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-!
# 定理 1 两个系数环的全部量词

可定向性由一个处处非零的连续最高次交替形式给出。定向情形要求同一批
闭测地线兼为整数基和模二基。本文件证明换系数和目标拆分，
SurfaceFull.lean 给出带度量上界的证明。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter unitInterval Singular Module Manifold Bundle
open scoped ENNReal Topology Bundle ContDiff NNReal
variable {X : Type*} [MetricSpace X]

/-- 光滑曲面可定向，当且仅当存在处处非零的连续二形式。这里以此为定义。 -/
def SurfaceOrientable (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M] : Prop :=
  ∃ vol : ∀ x : M, TangentSpace 𝓘(ℝ, Plane) x [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ x, vol x ≠ 0) ∧
    Continuous (fun x => TotalSpace.mk' (Plane [⋀^Fin 2]→L[ℝ] ℝ)
      (E := fun y : M => TangentSpace 𝓘(ℝ, Plane) y [⋀^Fin 2]→L[ℝ] Bundle.Trivial M ℝ y)
      x (vol x))

/-- 同一族在两种系数下都要求成基。 -/
def HasCommonBasis (X : Type*) [MetricSpace X] (b : ℕ) (C : ℝ) : Prop :=
  ∃ γ : Fin b → ClosedGeodesic X,
    (∃ B : Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
    (∃ B : Basis (Fin b) F₂ (H1 F₂ X), ∀ i, B i = loopClass F₂ (γ i).path) ∧
    (∏ i, (γ i).len) ^ ((b : ℝ)⁻¹) ≤ C * Real.sqrt (surfaceArea X / b)

theorem common_basis_iff [Nonempty X] (hi : Intrinsic X) {b : ℕ} {C : ℝ} :
    HasCommonBasis X b C ↔ HasShortBasis ℤ X b C := by
  constructor
  · rintro ⟨γ,hZ,_,hl⟩
    exact ⟨γ,hZ,hl⟩
  · rintro ⟨γ,⟨B,hB⟩,hl⟩
    obtain ⟨c,_⟩ := Represent.connectors hi (Classical.arbitrary X)
    obtain ⟨T,he,D,hD⟩ := CoreIntegral.change_coefficients c F₂ B
    refine ⟨γ,⟨B,hB⟩,⟨D,?_⟩,hl⟩
    intro i
    rw [hD,hB,he]

theorem HasCommonBasis.modTwo {b : ℕ} {C : ℝ} (h : HasCommonBasis X b C) :
    HasShortBasis F₂ X b C := by
  obtain ⟨γ,_,B,hl⟩ := h
  exact ⟨γ,B,hl⟩

/-- 定理 1 的可定向整数部分，证明见 BKP.surface_integer。 -/
def IntegralSurfaceClaim : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) M],
    0 < modTwoRank M → SurfaceOrientable M →
      HasShortBasis ℤ M (modTwoRank M) (64 * L (modTwoRank M))

/-- 定理 1 的两个断言。量词只涉及原黎曼曲面的条件。 -/
def FullSurfaceClaim : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) M],
    0 < modTwoRank M →
      HasShortBasis F₂ M (modTwoRank M) (64 * L (modTwoRank M)) ∧
      (SurfaceOrientable M → HasCommonBasis M (modTwoRank M) (64 * L (modTwoRank M)))

/-- 拆分目标没有丢掉“同一组闭测地线”的要求。 -/
theorem full_iff_two_claims : FullSurfaceClaim ↔ SurfaceClaim ∧ IntegralSurfaceClaim := by
  constructor
  · intro h
    constructor
    · intro M _ _ _ _ _ _ _ _ hb
      exact (h M hb).1
    · intro M _ _ _ _ _ _ _ _ hb ho
      exact (common_basis_iff riemannian_intrinsic).mp ((h M hb).2 ho)
  · rintro ⟨h₂,hZ⟩ M _ _ _ _ _ _ _ _ hb
    exact ⟨h₂ M hb, fun ho =>
      (common_basis_iff riemannian_intrinsic).mpr (hZ M hb ho)⟩

theorem full_implies_bkp (h : FullSurfaceClaim) : BKPClaim :=
  claim_implies_bkp (full_iff_two_claims.mp h).1

end BKP
