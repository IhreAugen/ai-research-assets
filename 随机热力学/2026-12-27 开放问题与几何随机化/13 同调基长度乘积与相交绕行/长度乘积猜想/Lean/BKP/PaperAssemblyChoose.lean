module

public import BKP.PaperAssemblyCandidates

/-!
# 依原稿顺序先在模二基内选取候选，再证明整系数换基

从已选的完整模二基取出第三块。其坐标在模二线性无关，
层状性遂使整行列式为单位。这一步没有预先指定任何整数基。
-/

@[expose] public noncomputable section

open Set MeasureTheory Function BKP.Singular
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Oriented
open BKP.Lattice BKP.Coarea.Motion
open scoped Classical ENNReal

namespace BKP.Coarea.Motion.Geometry

variable {q r k : ℕ} {X S Y : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] [MetricSpace S] [TopologicalSpace Y]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X (2 * k)}
  {Z : Construction T ν W F} {G : Geometry Z} {ρ : X → S}
  {p n : Fin k → Fin (2 * k)} {l : Fin k → ℝ} {o : X} {α : Fin k → RingLoop S}
  {d : Fin k → Bool} {P : Output Z p n l} {hr : ContinuousOn ρ (F : Set X)ᶜ}
  (R : ∀ i, G.Candidates hr o p n α d l (P.mark i))

/-- 未用层状性时，模二无关性已能给出奇行列式。 -/
theorem chosen_odd (f : ∀ i, (R i).Idx)
    (h : LinearIndependent 𝔽 (fun i ↦ cls ((R i).β (f i)))) :
    Odd (signed (fun i ↦ (R i).D (f i)) (T.p ∘ p) (T.p ∘ n)).det := by
  let L : (Fin k → 𝔽) →ₗ[𝔽] H1 𝔽 S :=
    { toFun := fun u ↦ ∑ j, u j • cls (α j)
      map_add' := by intro u v; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a u; simp [Finset.smul_sum,mul_smul] }
  let A := signed (fun i ↦ (R i).D (f i)) (T.p ∘ p) (T.p ∘ n)
  have he : (fun i ↦ cls ((R i).β (f i))) = L ∘ (modTwo A).row :=
    funext fun i ↦ (R i).mod_two _
  rw [he] at h
  have hin := LinearIndependent.of_comp L h
  exact (modTwo_det_iff_odd A).mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hin)).ne_zero

variable [PreconnectedSpace X]

theorem chosen_laminar (ho : o ∈ F) (f : ∀ i, (R i).Idx) :
    Laminar (fun i ↦ (R i).D (f i)) := by
  apply G.inside_singletons ho
  intro i
  rcases (R i).origin (f i) with ⟨j,_,he,_⟩ | ⟨a,_,_,_,_,_,he,_⟩
  · exact Or.inr ⟨_,he⟩
  exact Or.inl ⟨a,he⟩

variable {ξ : Fin q → RingLoop S} {ζ : Fin r → RingLoop S}
  {D : PoleImages α ζ} {w : Fin r → X} {π₀ : C(Y,S)}
  {ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}

/-- 对原文引理 21 的完整候选表逐行各选一项。给出同一批闭路的两个结论。 -/
theorem chosen_bases [Module.Finite 𝔽 (H1 𝔽 S)] (ho : o ∈ F)
    (A : Projected Z p n D w π₀) (hcore : CoreFacts ω ξ ζ α)
    (hrank : modTwoRank S = q + r + 2 * k) (Γ : Fin k → RingLoop S)
    (hinc : ∀ i e, ω (cls (Γ i)) (A.whole e) = if P.cycle i e = 0 then 0 else 1) :
    ∃ (f : ∀ i, (R i).Idx) (B : Module.Basis (Blocks q r k) 𝔽 (H1 𝔽 S)),
      (∀ j, B j = Sum.elim (cls ∘ ξ) (Sum.elim (cls ∘ ζ)
        (Sum.elim (fun i ↦ cls ((R i).β (f i))) (cls ∘ Γ))) j) ∧
      Nonempty (IntegralRows α (fun i ↦ (R i).β (f i)) (edgeCost Z l ∘ P.mark)) := by
  obtain ⟨f, B, hB⟩ := A.choose_finite P hcore hrank Γ hinc
    (fun i j ↦ cls ((R i).β j)) (fun i ↦ (R i).total A)
  let idx : Fin k → Blocks q r k := fun i ↦ .inr (.inr (.inl i))
  have he : (fun i ↦ cls ((R i).β (f i))) = B ∘ idx :=
    funext fun i ↦ (hB (idx i)).symm
  have hi : LinearIndependent 𝔽 (fun i ↦ cls ((R i).β (f i))) := by
    rw [he]
    exact B.linearIndependent.comp idx (by intro i j hij; simpa [idx] using hij)
  have hu := laminar_det_of_odd (chosen_laminar R ho f) (chosen_odd R f hi)
  refine ⟨f,B,hB,⟨IntegralRows.of_signed (D := fun i ↦ (R i).D (f i))
    (u := T.p ∘ p) (v := T.p ∘ n) ?_ d (fun i ↦ (R i).row _) (fun i ↦ (R i).cost _)⟩⟩
  rcases hu with h | h <;> simp [h]

end BKP.Coarea.Motion.Geometry

namespace BKP.Coarea.Oriented

variable {k : ℕ} {S : Type*} [MetricSpace S]

/-- 投影类本身是原缝张成的整数子模的一组基。 -/
theorem IntegralRows.seam_basis {α β : Fin k → RingLoop S} {c : Fin k → ℝ}
    (R : IntegralRows α β c) (hα : LinearIndependent ℤ (clsZ ∘ α)) :
    ∃ B : Module.Basis (Fin k) ℤ (Submodule.span ℤ (range (clsZ ∘ α))),
      ∀ i, (B i).val = clsZ (β i) := by
  obtain ⟨b,hb⟩ := basis_of_unit _ R.unit
  refine ⟨b.map (Module.Basis.span hα).equivFun.symm, ?_⟩
  intro i
  rw [Module.Basis.map_apply,hb,Module.Basis.equivFun_symm_apply,R.row]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Module.Basis.span_apply]
  rfl

end BKP.Coarea.Oriented
