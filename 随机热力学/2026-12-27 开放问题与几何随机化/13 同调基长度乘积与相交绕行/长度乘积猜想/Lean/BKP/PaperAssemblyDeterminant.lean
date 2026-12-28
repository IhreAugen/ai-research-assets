module

public import BKP.SignedCorridor
public import BKP.CoareaPolarBlocks

/-!
# 第 6 节的行列式等式

约定第一个交数变量放在行上。把已有的穿越圈读数换到原稿的行列次序，
再对所选投影圈直接展开三块行列式，不要求厚核块非空。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
open BKP.Intersection BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open BKP.Coarea.Oriented
open BKP.Lattice Matrix

namespace BKP.PaperAssembly

/-- 任意三个方块的展开。最后两个指标集相同，交换两列块。 -/
theorem pairing_abs {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (U V T : Matrix κ κ ℤ) :
    |(pairing J B C U V T).det| = |J.det| * |U.det| * |V.det| := by
  let swapTail : Equiv.Perm (Index ι κ) := (Equiv.sumAssoc ι κ κ).trans
    ((Equiv.sumCongr (Equiv.refl ι) (Equiv.sumComm κ κ)).trans (Equiv.sumAssoc ι κ κ).symm)
  have he : (pairing J B C U V T).submatrix id swapTail =
      Matrix.fromBlocks (Matrix.fromBlocks J B 0 U) 0 (Matrix.fromCols C T) V := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> rfl
  have ht := congrArg (fun M ↦ |Matrix.det M|) he
  simp only [Matrix.det_permute',abs_mul,abs_unit_intCast,one_mul,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁] at ht
  exact ht

/-- 按列写坐标时 K = Pᵀ K₀ P，因此取绝对值给出平方因子。 -/
theorem coordinate_abs {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis ι ℤ M) (w : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (v : ι → M) :
    let P := (Matrix.of fun i ↦ b.equivFun (v i))ᵀ
    intersections w v = Pᵀ * intersections w b * P ∧
    |(intersections w v).det| = |P.det| ^ 2 * |(intersections w b).det| := by
  intro P
  have he : intersections w v = Pᵀ * intersections w b * P := by
    unfold P
    rw [Matrix.transpose_transpose]
    exact (intersections_eq b w v).symm
  refine ⟨he, ?_⟩
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,abs_mul,abs_mul]
  ring

end BKP.PaperAssembly

namespace BKP.Coarea.Oriented

variable {k q : ℕ} {S : Type*} [MetricSpace S]
  {ξ : Fin q → RingLoop S} {α β : Fin k → RingLoop S} {fee : Fin k → ℝ}
  {w : H1 ℤ S →ₗ[ℤ] H1 ℤ S →ₗ[ℤ] ℤ}

/-- 原始缝上的正交关系逐项传到实际投影类。 -/
theorem CorePair.with_rows (H : CorePair w ξ α) (R : IntegralRows α β fee) : CorePair w ξ β := by
  refine ⟨H.skew,H.core,?_,?_⟩
  · intro i j
    simp only [R.row,map_sum,map_smul,H.off,smul_zero,Finset.sum_const_zero]
  intro i j
  simp only [R.row,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    H.seams,smul_zero,Finset.sum_const_zero]

/-- 直接在投影后的有向闭路上读出 K 的全部九个分块。 -/
theorem CorePair.paper_blocks (H : CorePair w ξ α) (R : IntegralRows α β fee)
    (Γ : Fin k → RingLoop S) :
    let B := Matrix.of fun i j ↦ w (clsZ (ξ i)) (clsZ (Γ j))
    let U := crossTable w β Γ
    intersections w (Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ β)) (clsZ ∘ Γ)) =
      pairing (intersections w (clsZ ∘ ξ)) B (-Bᵀ) U (-Uᵀ) (intersections w (clsZ ∘ Γ)) := by
  intro B U
  have h := H.with_rows R
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · rfl
  · exact h.off i j
  · rfl
  · exact (h.skew (clsZ (β i)) (clsZ (ξ j))).trans ((congrArg Neg.neg (h.off j i)).trans neg_zero)
  · exact h.seams i j
  · rfl
  · exact h.skew _ _
  · exact h.skew _ _
  · rfl

theorem CorePair.paper_abs (H : CorePair w ξ α) (R : IntegralRows α β fee)
    (Γ : Fin k → RingLoop S) :
    |(intersections w (Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ β)) (clsZ ∘ Γ))).det| =
      |(intersections w (clsZ ∘ ξ)).det| * |(crossTable w β Γ).det| ^ 2 := by
  rw [H.paper_blocks R Γ,PaperAssembly.pairing_abs,Matrix.det_neg,Matrix.det_transpose,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,pow_two,mul_assoc]

end BKP.Coarea.Oriented

namespace BKP.Tree.Paired

open BKP.Graph
local notation "J₀" => 𝓘(ℝ, Plane)
variable {k b : ℕ} {X M : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace M]
  [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [CompactSpace M] [Nonempty M]
  {ν : Measure X} {T : Terminals X (2*k)} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2*k)} {l : Fin k → ℝ}
  (Q : Output Z p n l) (V : SignedVolume M) (α : Fin k → RingLoop M)
  (sgn : Fin k → ℤ)

namespace SignedPassage
variable {Q V α sgn} {ε : ℝ} {Γ : Fin k → RingLoop M}
  (H : SignedPassage Q V α sgn b ε Γ)

include H
/-- 把穿越圈读数按原稿转置。交数反对称性给 E 的每个对角元一个共同的负号。 -/
theorem paper_U {β : Fin k → RingLoop M} {fee : Fin k → ℝ} (R : IntegralRows α β fee) :
    ∃ e : Fin k → ℤ, (∀ j, e j = 1 ∨ e j = -1) ∧
      crossMatrix V α Γ = Matrix.diagonal e * (chordInteger Q)ᵀ ∧
      crossMatrix V β Γ = R.C * Matrix.diagonal e * (chordInteger Q)ᵀ ∧
      IsUnit (crossMatrix V β Γ) := by
  refine ⟨fun i ↦ -sgn i, ?_, ?_, ?_, H.projected_reverse R⟩
  · intro i
    rcases H.sign_unit i with hd | hd <;> simp [hd]
  · rw [crossMatrix_skew,H.matrix_eq,Matrix.transpose_mul,Matrix.diagonal_transpose,
      ← Matrix.neg_mul, ← Matrix.diagonal_neg]
  rw [crossMatrix_skew,H.projected_eq R,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_mul,Matrix.diagonal_transpose,← Matrix.mul_neg,← Matrix.neg_mul,
    ← Matrix.diagonal_neg,Matrix.mul_assoc]

theorem paper_det {q : ℕ} {ξ : Fin q → RingLoop M} {β : Fin k → RingLoop M}
    {fee : Fin k → ℝ} (h : CorePair V.form ξ α) (R : IntegralRows α β fee) :
    |(intersections V.form (Sum.elim (Sum.elim (clsZ ∘ ξ) (clsZ ∘ β)) (clsZ ∘ Γ))).det| = 1 := by
  rw [h.paper_abs R Γ]
  have hu : IsUnit (crossTable V.form β Γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (H.projected_reverse R)
  rcases Int.isUnit_iff.mp hu with he | he <;>
    rcases Int.isUnit_iff.mp h.core with hx | hx <;> simp [he,hx]

end SignedPassage
end BKP.Tree.Paired
