module

public import BKP.CoareaPolarResidue

/-!
# 双侧缝的有向极点差

两端小圈投影到同一条缝，各自有未定的整体符号。
先把整张曲面当作区域，边界为空。所有极点读数之和为零，
由缝的整数线性无关性可逐对推出两端符号相反。
整个推导不使用帽上人工指定的经纬参数方向。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour.Family.Split

open BKP.Lattice BKP.Coarea.Polar

variable {S : Type*} [MetricSpace S] {ρ : X → S} {k : ℕ}
  {u v : Fin k → X} {α : Fin k → RingLoop S}

def Differences (vol : TopForm X) (u v : Fin k → X) (ρ : X → S)
    (h : ContinuousOn ρ (range (Sum.elim u v))ᶜ) (α : Fin k → RingLoop S)
    (d : Fin k → Bool) : Prop :=
  ∀ (U : Set X) (H : Good vol U) (A : Family (frontier U))
    (he : frontier U ⊆ (range (Sum.elim u v))ᶜ),
    H.total A (h.mono he) =
      ∑ j, (bit U (u j) - bit U (v j)) • (sign (d j) • clsZ (α j))

theorem differences_of_balance {h : ContinuousOn ρ (range (Sum.elim u v))ᶜ}
    (hl : LinearIndependent ℤ (fun j ↦ clsZ (α j))) {b : Fin k ⊕ Fin k → Bool}
    (H : Reads vol (Sum.elim u v) ρ h
      (fun i ↦ sign (b i) • clsZ (Sum.elim α α i))) :
    Differences vol u v ρ h α (b ∘ Sum.inl) := by
  have he : ∑ j, (sign (b (.inl j)) + sign (b (.inr j))) • clsZ (α j) = 0 := by
    simp only [add_smul, Finset.sum_add_distrib]
    have hh := H.balance
    rw [Fintype.sum_sum_type] at hh
    exact hh
  have hop (j) : sign (b (.inr j)) = -sign (b (.inl j)) :=
    eq_neg_of_add_eq_zero_right (Fintype.linearIndependent_iff.mp hl _ he j)
  intro U G A ha
  rw [H U G A ha,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,hop,neg_smul]
  by_cases hu : u j ∈ U <;> by_cases hv : v j ∈ U <;> simp [bit,hu,hv]

variable [IsManifold J ∞ X] [CompactSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)] [ChartedSpace Plane S]

theorem differences (hv : Orientation vol) (hu : Injective (Sum.elim u v))
    (h : ContinuousOn ρ (range (Sum.elim u v))ᶜ)
    (hl : LinearIndependent ℤ (fun j ↦ clsZ (α j))) {a c : Fin k → RingLoop S}
    (ht : ∀ i, Traces ρ (u i) (a i)) (ht' : ∀ i, Traces ρ (v i) (c i))
    (hw : ∀ i, winds (a i) (α i)) (hw' : ∀ i, winds (c i) (α i)) :
    ∃ d : Fin k → Bool, Differences vol u v ρ h α d := by
  have h₁ (i) : Traces ρ (Sum.elim u v i) (Sum.elim a c i) := by
    cases i with
    | inl j => exact ht j
    | inr j => exact ht' j
  have h₂ (i) : winds (Sum.elim a c i) (Sum.elim α α i) := by
    cases i with
    | inl j => exact hw j
    | inr j => exact hw' j
  obtain ⟨b,hb⟩ := residues hv hu h h₁ h₂
  exact ⟨_,differences_of_balance hl hb⟩

end BKP.Coarea.Oriented
