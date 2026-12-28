module

public import BKP.CoareaPolarBlocks

/-!
# 有向三组闭路的归一化乘积

穿越圈由同一个消元证书实现，关联系数的整数矩阵等于弦坐标矩阵
乘以一个符号对角阵。厚核取第一组，替换后的投影圈取第二组，
穿越圈取第三组。长度预算和整基都适用于这些相同的代表。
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

section Paid

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {T : Terminals X (2*k)} {p n : Fin k → Fin (2*k)} {ν : Measure X}
    {W : ℝ} {F : Finset X} {Z : Construction T ν W F}
    {L : Fin k → ℝ} {sgn : Fin k → ℤ}
    (P : Output Z p n L)

theorem paid (H : IntegralRows α β (edgeCost Z L ∘ P.mark))
    (hr : BKP.Tree.Paired.Reads T p n L (readSeams w (clsZ ∘ α)) sgn)
    (hg : ∀ i, IsUnit (sgn i)) (hb : 0 < b) (hk : 2*k ≤ b)
    (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b:ℝ)) (hl : ∀ i, 0 < L i) (hs : ∀ i, L i ≤ 1) :
    ∃ Γ : Fin k → RingLoop S, IsUnit (crossTable w Γ α) ∧ (∀ i, (Γ i).2.length ≠ ⊤) ∧
      ∑ i, (β i).2.length.toReal * (Γ i).2.length.toReal ≤ 128 * (b:ℝ) * BKP.L b ^ 2 := by
  obtain ⟨Γ,hf,hread,hpay⟩ := read_from_corridors P _ _ hr hb hk hw hw' hl hs
    (ε := 1) zero_lt_one
  obtain ⟨C,hC,hcol,_⟩ := integral_and_triangular p n P
  have he : crossTable w Γ α = C * Matrix.diagonal sgn := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h : coefficient ℤ (P.cycle i) j = C i j :=
      Int.cast_injective (α := ℚ) ((coefficient_int (P.circuit i).signs j).trans (hcol i j).symm)
    exact (hread i j).trans (by rw [h])
  refine ⟨Γ,?_,fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf i),
    hpay _ (H.bound (fun _ ↦ edgeCost_nonneg Z hl _))⟩
  rw [he]
  exact hC.mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr hg))

end Paid

variable [CompactSpace S] [Module.Free ℤ (H1 ℤ S)] [Module.Finite ℤ (H1 ℤ S)] {D : ℝ}

/-- 空缝组也可使用，取两个空函数即可。 -/
theorem normalized (G : CorePair w ξ α) (H : IntegralRows α β fee)
    (hu : IsUnit (crossTable w Γ α)) (hi : Intrinsic S)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : S) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass ℤ u = 0)
    (hb : 0 < b) (hr : q + 2*k = b) (hrank : Module.finrank ℤ (H1 ℤ S) = b)
    (ha : surfaceArea S = b) (hx : ∀ i, (ξ i).2.length ≠ ⊤) (hg : ∀ i, (Γ i).2.length ≠ ⊤)
    (hD : 32 * D ≤ 40 * (b:ℝ))
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * D + q) * BKP.L b + b * BKP.L b)
    (hpay : ∑ i, (β i).2.length.toReal * (Γ i).2.length.toReal ≤
      128 * (b:ℝ) * BKP.L b ^ 2) :
    HasShortBasis ℤ S b (64 * BKP.L b) := by
  obtain ⟨B,hB⟩ := H.basis G hu (hrank.trans hr.symm)
  let u : Blocks q 0 k → RingLoop S := Sum.elim ξ (Sum.elim Fin.elim0 (Sum.elim β Γ))
  have hfin : ∀ i, (u i).2.length ≠ ⊤ := by
    rintro (i|i|i|i)
    · exact hx i
    · exact i.elim0
    · exact H.finite i
    · exact hg i
  have hclass : ∀ i, B i = loopClass ℤ (u i).2 := by
    intro i
    rw [hB]
    rcases i with i|i|i|i
    · rfl
    · exact i.elim0
    · rfl
    · rfl
  refine BKP.hasShortBasis_of_block_loops hi hloc hb (show q + 0 + 2*k = b by omega)
    (base := fun i ↦ (u i).1) (fun i ↦ (u i).2) hfin B hclass
    (Y := fun i ↦ (ξ i).2.length.toReal) (Z := Fin.elim0)
    (D := fun i ↦ (β i).2.length.toReal) (G := fun i ↦ (Γ i).2.length.toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun i ↦ i.elim0) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) (by simpa using hD) hcore (fun i ↦ i.elim0) hpay ?_
  intro i
  rw [ha,div_self (by positivity : (b:ℝ) ≠ 0),Real.sqrt_one,one_mul]
  rcases i with i|i|i|i
  · exact le_rfl
  · exact i.elim0
  · exact le_rfl
  · exact le_rfl

end BKP.Coarea.Oriented

namespace BKP.Coarea.Oriented

variable {k q b : ℕ} {S : Type*} [MetricSpace S]
  {ξ : Fin q → RingLoop S} {α β : Fin k → RingLoop S}
  {w : H1 ℤ S →ₗ[ℤ] H1 ℤ S →ₗ[ℤ] ℤ}
  [CompactSpace S] [Module.Free ℤ (H1 ℤ S)] [Module.Finite ℤ (H1 ℤ S)] {D : ℝ}

theorem normalized_empty (hk : k = 0) (G : CorePair w ξ α) (hi : Intrinsic S)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : S) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass ℤ u = 0)
    (hb : 0 < b) (hr : q + 2*k = b) (hrank : Module.finrank ℤ (H1 ℤ S) = b)
    (ha : surfaceArea S = b) (hx : ∀ i, (ξ i).2.length ≠ ⊤)
    (hD : 32 * D ≤ 40 * (b:ℝ))
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * D + q) * BKP.L b + b * BKP.L b) :
    HasShortBasis ℤ S b (64 * BKP.L b) := by
  subst k
  let H : IntegralRows α α (fun _ ↦ 0) := ⟨1,isUnit_one,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  have hu : IsUnit (crossTable w α α) := by
    rw [show crossTable w α α = 1 from Matrix.ext fun i _ ↦ i.elim0]
    exact isUnit_one
  apply normalized G H hu hi hloc hb hr hrank ha hx (fun i ↦ i.elim0) hD hcore
  rw [Fintype.sum_empty]
  positivity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {T : Terminals X (2*k)} {p n : Fin k → Fin (2*k)} {ν : Measure X}
    {W : ℝ} {F : Finset X} {Z : Construction T ν W F}
    {L : Fin k → ℝ} {sgn : Fin k → ℤ}

theorem normalized_reads (P : Output Z p n L) (G : CorePair w ξ α)
    (H : IntegralRows α β (edgeCost Z L ∘ P.mark))
    (hi : Intrinsic S)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : S) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass ℤ u = 0)
    (hb : 0 < b) (hr : q + 2*k = b) (hrank : Module.finrank ℤ (H1 ℤ S) = b)
    (ha : surfaceArea S = b) (hx : ∀ i, (ξ i).2.length ≠ ⊤)
    (hD : 32 * D ≤ 40 * (b:ℝ))
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * D + q) * BKP.L b + b * BKP.L b)
    (hl : ∀ i, 0 < L i) (hs : ∀ i, L i ≤ 1) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b:ℝ))
    (hrd : BKP.Tree.Paired.Reads T p n L (readSeams w (clsZ ∘ α)) sgn)
    (hg : ∀ i, IsUnit (sgn i)) :
    HasShortBasis ℤ S b (64 * BKP.L b) := by
  obtain ⟨Γ,hu,hfin,hpay⟩ := paid P H hrd hg hb (by omega) hw hw' hl hs
  exact normalized G H hu hi hloc hb hr hrank ha hx hfin hD hcore hpay

end BKP.Coarea.Oriented
