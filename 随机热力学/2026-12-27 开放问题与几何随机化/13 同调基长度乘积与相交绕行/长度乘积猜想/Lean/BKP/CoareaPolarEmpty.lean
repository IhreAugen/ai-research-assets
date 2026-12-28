module

public import BKP.CoareaPolarTree

/-!
# 没有双侧短缝时直接拼接厚核与单侧圈

此时不建立空终端树。基的独立性来自厚核与单侧圈的交矩阵直和，
基的秩、提升长度及最终常数仍使用和一般情形相同的公式。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Lattice BKP.Singular
open scoped ENNReal Classical

namespace BKP.Tree.Paired.Boundary

variable {M : Type*} [MetricSpace M] {q k l b : ℕ}
  {ω : H1 𝔽 M →ₗ[𝔽] H1 𝔽 M →ₗ[𝔽] 𝔽}
  {ξ : Fin q → RingLoop M} {ζ : Fin l → RingLoop M} {α : Fin k → RingLoop M}

/-- 无论双侧缝数目多少，前两块的交矩阵已给出线性无关性。 -/
theorem CoreFacts.first_independent (hf : CoreFacts ω ξ ζ α) :
    LinearIndependent 𝔽 (first ξ ζ) := by
  let F := LinearMap.pi fun j ↦ ω.flip (first ξ ζ j)
  apply LinearIndependent.of_comp F
  change LinearIndependent 𝔽 (intersections ω (first ξ ζ)).row
  rw [Matrix.linearIndependent_row_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    hf.base_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,mul_one]
  exact isUnit_iff_ne_zero.mpr hf.nonsingular

/-- 末两块为空时的自然重编号。 -/
def noPairIndex (q l k : ℕ) [IsEmpty (Fin k)] : (Fin q ⊕ Fin l) ≃ Blocks q l k where
  toFun := Sum.elim Sum.inl (fun i ↦ .inr (.inl i))
  invFun
    | .inl i => .inl i
    | .inr (.inl i) => .inr i
    | .inr (.inr (.inl i)) => isEmptyElim i
    | .inr (.inr (.inr i)) => isEmptyElim i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by
    rintro (i | i | i | i)
    · rfl
    · rfl
    · exact isEmptyElim i
    · exact isEmptyElim i

theorem CoreFacts.no_pair_basis (hf : CoreFacts ω ξ ζ α) (hk : k = 0) (hb : 0 < b)
    (hr : q + l + 2*k = b) (hrank : modTwoRank M = b) :
    ∃ B : Module.Basis (Blocks q l k) 𝔽 (H1 𝔽 M),
      ∀ j, B j = Sum.elim (cls ∘ ξ) (Sum.elim (cls ∘ ζ)
        (Sum.elim (cls ∘ α) (cls ∘ α))) j := by
  let _ : IsEmpty (Fin k) := Fin.isEmpty_iff.mpr hk
  let _ : Module.Finite 𝔽 (H1 𝔽 M) := Module.finite_of_finrank_pos
    (show 0 < modTwoRank M from hrank.symm ▸ hb)
  have hd : Fintype.card (Fin q ⊕ Fin l) = Module.finrank 𝔽 (H1 𝔽 M) := by
    change Fintype.card _ = modTwoRank M
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hrank]
    omega
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hf.first_independent hd
  have he : ⇑B = first ξ ζ := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨B.reindex (noPairIndex q l k),?_⟩
  intro j
  rw [Module.Basis.reindex_apply,he]
  rcases j with i | i | i | i
  · rfl
  · rfl
  · exact isEmptyElim i
  · exact isEmptyElim i

variable [CompactSpace M]

/-- 无双侧缝，仍使用原文四块指标及同一总长度估计。 -/
theorem CoreFacts.no_pairs (hf : CoreFacts ω ξ ζ α) (hk : k = 0)
    (hi : Intrinsic M)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : M) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass 𝔽 u = 0)
    (hb : 0 < b) (hr : q + l + 2*k = b) (hrank : modTwoRank M = b)
    (ha : surfaceArea M = b) {H : ℝ}
    (hH : 32 * H ≤ 40 * (b:ℝ) + 17 * l)
    (hx : ∀ i, (ξ i).2.length ≠ ⊤)
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * H + q) * BKP.L b + b * BKP.L b)
    (hside : ∀ i, (ζ i).2.length ≤ 1) :
    HasShortBasis 𝔽 M b (64 * BKP.L b) := by
  let _ : IsEmpty (Fin k) := Fin.isEmpty_iff.mpr hk
  obtain ⟨B,he⟩ := hf.no_pair_basis hk hb hr hrank
  exact normalized_from_selected ξ ζ α α B he hi hloc hb hr ha hx
    (fun i ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hside i))
    (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i) hH hcore
    (fun i ↦ (ENNReal.toReal_mono ENNReal.one_ne_top (hside i)).trans_eq ENNReal.toReal_one)
    (by rw [Fintype.sum_empty]; positivity)

end BKP.Tree.Paired.Boundary
