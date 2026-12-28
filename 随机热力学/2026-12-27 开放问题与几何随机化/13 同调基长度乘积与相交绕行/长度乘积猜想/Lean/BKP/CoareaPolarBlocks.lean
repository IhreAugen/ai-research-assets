module

public import BKP.CoareaPolarRows
public import BKP.CapRead

/-!
# 整数投影行与穿越读数的三块基

先用厚核、原缝和穿越圈计算交矩阵。只用厚核和横向读数两块的
行列式是单位，再以整数可逆矩阵换掉中间的原缝块。
允许厚核或缝块为空。
-/

@[expose] public noncomputable section

open MeasureTheory BKP.Singular BKP.Graph BKP.Lattice Matrix
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Classical ENNReal

namespace BKP.Coarea.Oriented

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k q b : ℕ} {S : Type*} [MetricSpace S]
  {ξ : Fin q → RingLoop S} {α β Γ : Fin k → RingLoop S} {fee : Fin k → ℝ}
  {w : H1 ℤ S →ₗ[ℤ] H1 ℤ S →ₗ[ℤ] ℤ}

/-- 仅记录厚核与原缝的交数。 -/
structure CorePair (w : H1 ℤ S →ₗ[ℤ] H1 ℤ S →ₗ[ℤ] ℤ)
    (ξ : Fin q → RingLoop S) (α : Fin k → RingLoop S) : Prop where
  skew : ∀ u v, w u v = -w v u
  core : IsUnit (intersections w (clsZ ∘ ξ)).det
  off : ∀ i j, w (clsZ (ξ i)) (clsZ (α j)) = 0
  seams : ∀ i j, w (clsZ (α i)) (clsZ (α j)) = 0

def crossTable (w : H1 ℤ S →ₗ[ℤ] H1 ℤ S →ₗ[ℤ] ℤ)
    (Γ α : Fin k → RingLoop S) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ w (clsZ (Γ i)) (clsZ (α j))

theorem CorePair.gram (H : CorePair w ξ α) (Γ : Fin k → RingLoop S)
    (hu : IsUnit (crossTable w Γ α)) :
    IsUnit (intersections w (Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ α)) (clsZ ∘ Γ))).det := by
  let C := crossTable w Γ α
  let B := Matrix.of fun i j ↦ w (clsZ (ξ i)) (clsZ (Γ j))
  have he : intersections w (Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ α)) (clsZ ∘ Γ)) =
      pairing (intersections w (clsZ ∘ ξ)) B (-Bᵀ) (-Cᵀ) C (intersections w (clsZ ∘ Γ)) := by
    ext i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j
    · rfl
    · exact H.off i j
    · rfl
    · exact (H.skew (clsZ (α i)) (clsZ (ξ j))).trans
        ((congrArg Neg.neg (H.off j i)).trans neg_zero)
    · exact H.seams i j
    · exact H.skew _ _
    · exact H.skew _ _
    · rfl
    · rfl
  rw [he]
  have hd : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hu
  apply pairing_det_unit H.core _ hd
  rw [Matrix.det_neg,Matrix.det_transpose]
  exact ((isUnit_one.neg).pow _).mul hd

theorem IntegralRows.change (H : IntegralRows α β fee)
    (B : Module.Basis (Index (Fin q) (Fin k)) ℤ (H1 ℤ S))
    (hb : ∀ i, B i = Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ α)) (clsZ ∘ Γ) i) :
    ∃ B' : Module.Basis (Blocks q 0 k) ℤ (H1 ℤ S),
      ∀ i, B' i = Sum.elim (clsZ ∘ ξ) (Sum.elim Fin.elim0 (Sum.elim (clsZ ∘ β) (clsZ ∘ Γ))) i := by
  let Y : Matrix (Index (Fin q) (Fin k)) (Index (Fin q) (Fin k)) ℤ := 1
  have hu : IsUnit (replaceSeams (Fin q) H.C * Y) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_mul,show Y = 1 from rfl,Matrix.det_one,mul_one,
      replaceSeams,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,Matrix.det_one,one_mul,mul_one]
    exact H.det
  obtain ⟨b,hb'⟩ := basis_of_unit _ hu
  have hrow (i) : B.equivFun.symm (Y.row i) = B i := by
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp [Y,Matrix.row,Matrix.one_apply]
  obtain ⟨hl,hm,hr⟩ := replaceSeams_rows Y H.C
  let D := b.map B.equivFun.symm
  refine ⟨D.reindex (threeOrder q k),three_to_blocks D _ _ _ ?_ ?_ ?_⟩
  · intro i
    change (b.map B.equivFun.symm) _ = clsZ (ξ i)
    rw [Module.Basis.map_apply,hb',hl,hrow,hb]
    rfl
  · intro i
    change (b.map B.equivFun.symm) _ = clsZ (β i)
    rw [Module.Basis.map_apply,hb',hm,map_sum,H.row]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul,hrow,hb]
    rfl
  intro i
  change (b.map B.equivFun.symm) _ = clsZ (Γ i)
  rw [Module.Basis.map_apply,hb',hr,hrow,hb]
  rfl

variable [Module.Free ℤ (H1 ℤ S)] [Module.Finite ℤ (H1 ℤ S)]

theorem IntegralRows.basis (H : IntegralRows α β fee) (G : CorePair w ξ α)
    (hu : IsUnit (crossTable w Γ α)) (hr : Module.finrank ℤ (H1 ℤ S) = q + 2 * k) :
    ∃ B' : Module.Basis (Blocks q 0 k) ℤ (H1 ℤ S),
      ∀ i, B' i = Sum.elim (clsZ ∘ ξ) (Sum.elim Fin.elim0 (Sum.elim (clsZ ∘ β) (clsZ ∘ Γ))) i := by
  let I := Index (Fin q) (Fin k)
  have hc : Module.finrank ℤ (H1 ℤ S) = Fintype.card I := by
    simp [hr,I,Index,two_mul,add_assoc]
  let B := (Module.finBasisOfFinrankEq ℤ (H1 ℤ S) hc).reindex (Fintype.equivFin I).symm
  let v := Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ α)) (clsZ ∘ Γ)
  let Y := Matrix.of fun i ↦ B.equivFun (v i)
  have he : Y * intersections w B * Yᵀ = intersections w v := intersections_eq B w v
  have hunit : IsUnit (Y * intersections w B * Yᵀ).det := by rw [he]; exact G.gram Γ hu
  rw [Matrix.det_mul,Matrix.det_mul] at hunit
  have hy : IsUnit Y := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hunit))
  obtain ⟨B',hB⟩ := basis_of_coordinates B v (basis_of_unit _ hy)
  exact H.change B' hB

end BKP.Coarea.Oriented
