module

public import BKP.TreeSelection

/-!
# 引理 19 中选择分量之前的基与任意分解后的基

第三块只要求各有穷和等于指定的缝圈类。各行不必具有相同的项数。
原始基取单项分解，缝子空间的基由线性无关性及维数上界给出。
-/

@[expose] public noncomputable section

open MeasureTheory BKP.Singular BKP.Graph BKP.Lattice Matrix
open scoped Classical ENNReal

namespace BKP.Tree.Paired.Boundary

variable {k l q b : ℕ} {S : Type*} [MetricSpace S]

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {T : Terminals X (2 * k)} {ν : Measure X} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {ξ : Fin q → RingLoop S} {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)}
  {L : Fin k → ℝ} {ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}
  (A : Projected Z p n D w π) (P : Output Z p n L)
  (hcore : CoreFacts ω ξ ζ α)
  (hrank : modTwoRank S = q + l + 2 * k) [Module.Finite 𝔽 (H1 𝔽 S)]
  (Γ : Fin k → RingLoop S)
  (hinc : ∀ i e, ω (cls (Γ i)) (A.whole e) = if P.cycle i e = 0 then 0 else 1)

include hcore hrank hinc

/-- 第三块可以逐个作任意有限个同调类的加法分解，然后同时各选一项。 -/
theorem Projected.choose_finite {γ : Fin k → Type*} [∀ i, Fintype (γ i)]
    (β : ∀ i, γ i → H1 𝔽 S) (hsum : ∀ i, ∑ a, β i a = A.whole (P.mark i)) :
    ∃ (f : ∀ i, γ i) (B : Module.Basis (Blocks q l k) 𝔽 (H1 𝔽 S)),
      ∀ j, B j = Sum.elim (cls ∘ ξ) (Sum.elim (cls ∘ ζ)
        (Sum.elim (fun i ↦ β i (f i)) (cls ∘ Γ))) j := by
  have hcard : Module.finrank 𝔽 (H1 𝔽 S) = Fintype.card (Index (Fin q ⊕ Fin l) (Fin k)) :=
    hrank.trans ((card_blocks rfl).symm.trans (Fintype.card_congr (fourOrder q l k)).symm)
  let d := fun i ↦ ∑ a, β i a
  have hd : ∀ i, ∃ v : Fin k → 𝔽, d i = ∑ j, v j • cls (α j) :=
    fun i ↦ ⟨dualRow p n (P.mark i), (hsum i).trans (A.eq_row _)⟩
  have hpair (i j : Fin k) : rect ω d (cls ∘ Γ) i j =
      if P.cycle j (P.mark i) = 0 then 0 else 1 := by
    change ω (∑ a, β i a) (cls (Γ j)) = _
    rw [hsum, hcore.symmetric, hinc]
  have ht : (rect ω d (cls ∘ Γ))ᵀ.IsUpperTriangular := by
    intro i j hji
    rw [Matrix.transpose_apply, hpair, ite_eq_left (P.triangular j i hji)]
  have hdg : ∀ i, rect ω d (cls ∘ Γ) i i = 1 := by
    intro i
    rw [hpair, P.diag, ite_eq_right one_ne_zero]
  obtain ⟨f, B, hx, hy, hg, _⟩ := choose_seam_classes hcard ω (first ξ ζ) β (cls ∘ Γ)
    (hcore.glued_form d _ hd) hcore.nonsingular ht hdg
    (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ le_rfl)
  exact ⟨f, B.reindex (fourOrder q l k), four_to_blocks B _ _ _ _ hx hy hg⟩

/-- 选择之前，整条边界类同厚核、单侧缝和穿越圈已形成基。 -/
theorem Projected.blocks_basis :
    ∃ B : Module.Basis (Blocks q l k) 𝔽 (H1 𝔽 S),
      ∀ j, B j = Sum.elim (cls ∘ ξ) (Sum.elim (cls ∘ ζ)
        (Sum.elim (fun i ↦ A.whole (P.mark i)) (cls ∘ Γ))) j := by
  obtain ⟨_, B, hB⟩ := A.choose_finite P hcore hrank Γ hinc
    (fun i (_ : Unit) ↦ A.whole (P.mark i)) (by simp)
  exact ⟨B, hB⟩

/-- 未分解的标记行形成原始双侧缝所张子空间的一组基。 -/
theorem Projected.mark_basis :
    ∃ B : Module.Basis (Fin k) 𝔽 (Submodule.span 𝔽 (Set.range (cls ∘ α))),
      ∀ i, (B i).val = A.whole (P.mark i) := by
  obtain ⟨B, hB⟩ := A.blocks_basis P hcore hrank Γ hinc
  let idx : Fin k → Blocks q l k := fun i ↦ .inr (.inr (.inl i))
  let d := fun i ↦ A.whole (P.mark i)
  have he : d = B ∘ idx := funext fun i ↦ (hB (idx i)).symm
  have hi : LinearIndependent 𝔽 d := by
    rw [he]
    exact B.linearIndependent.comp idx (by intro i j hij; simpa [idx] using hij)
  have hsp : Submodule.span 𝔽 (Set.range d) = Submodule.span 𝔽 (Set.range (cls ∘ α)) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change A.whole (P.mark i) ∈ Submodule.span 𝔽 (Set.range (cls ∘ α))
      rw [A.eq_row]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (f := cls ∘ α) j))
    · rw [finrank_span_eq_card hi]
      exact finrank_range_le_card _
  refine ⟨(Module.Basis.span hi).map (LinearEquiv.ofEq _ _ hsp), ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

end BKP.Tree.Paired.Boundary
