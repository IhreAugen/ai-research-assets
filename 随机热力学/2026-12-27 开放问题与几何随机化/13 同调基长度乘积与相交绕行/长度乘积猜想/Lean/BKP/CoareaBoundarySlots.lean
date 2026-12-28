module

public import BKP.CoareaBoundaryProbes

/-!
# 模二边界中的等值槽配对

有限个带标签的位置，若每个标签的总重数在模二下为零，
则可把所有位置分成标签相等的二元组。另有一份预留的边界位置时，
先删去已预留的槽再配对，其余槽严格各用一次。
-/

@[expose] public noncomputable section

open Set Function BKP.Tree.Paired.Boundary
open scoped Classical

namespace BKP.Coarea.Contour

variable {A I J : Type*} [Fintype I] [Fintype J]

theorem even_fiber (p : J → A) (hz : ∑ j, Finsupp.single (p j) (1 : 𝔽) = 0) (a : A) :
    ∃ n : ℕ, Nonempty ((Fin n × Bool) ≃ {j // p j = a}) := by
  have e : (∑ j, if p j = a then (1:𝔽) else 0) = 0 := by
    have h := congrArg (FunLike.evalLinearMap 𝔽 (A →₀ 𝔽) a) hz
    simp only [map_sum,map_zero,FunLike.evalLinearMap_apply,Finsupp.single_apply] at h
    simpa only [eq_comm] using h
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at e
  obtain ⟨n,hn⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp e
  refine ⟨n,⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_subtype,hn,Nat.mul_comm]

theorem pair_slots (p : J → A) (hz : ∑ j, Finsupp.single (p j) (1 : 𝔽) = 0) :
    ∃ (n : ℕ) (e : Fin n × Bool ≃ J), ∀ i, p (e (i,true)) = p (e (i,false)) := by
  let Y := range p
  let _ : Fintype Y := (finite_range p).fintype
  let q : J → Y := fun j ↦ ⟨p j,mem_range_self j⟩
  have ht (y : Y) : ∃ n : ℕ, Nonempty ((Fin n × Bool) ≃ {j // q j = y}) := by
    obtain ⟨n,⟨e⟩⟩ := even_fiber p hz y.val
    exact ⟨n,⟨e.trans (Equiv.subtypeEquivRight
      (fun j ↦ (show p j = y.val ↔ q j = y from ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩)))⟩⟩
  choose n hn using ht
  let d := fun y ↦ Classical.choice (hn y)
  let e := (Equiv.sigmaProdDistrib (fun y ↦ Fin (n y)) Bool).trans
    ((Equiv.sigmaCongrRight d).trans (Equiv.sigmaFiberEquiv q))
  let b := (Fintype.equivFin ((y : Y) × Fin (n y))).symm
  refine ⟨_,(b.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  intro i
  have he (c : Bool) : q (e (b i,c)) = (b i).1 := (d (b i).1 ((b i).2,c)).property
  exact congrArg Subtype.val ((he true).trans (he false).symm)


theorem reserve_slots (p : J → A) (q : I → A) (r : I ↪ J)
    (hr : ∀ i, p (r i) = q i)
    (hz : ∑ j, Finsupp.single (p j) (1 : 𝔽) = ∑ i, Finsupp.single (q i) (1 : 𝔽)) :
    ∃ (n : ℕ) (e : (Fin n × Bool) ⊕ I ≃ J),
      (∀ i, p (e (.inl (i,true))) = p (e (.inl (i,false)))) ∧
      ∀ i, p (e (.inr i)) = q i := by
  let s := range r
  let d₀ : I ⊕ {j // j ∉ s} ≃ J :=
    ((Equiv.ofInjective r r.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (fun j ↦ j ∈ s))
  have he : ∑ j : {j // j ∉ s}, Finsupp.single (p j.val) (1 : 𝔽) = 0 := by
    have h := (d₀.sum_comp (fun j ↦ Finsupp.single (p j) (1 : 𝔽))).trans hz
    rw [Fintype.sum_sum_type] at h
    change (∑ i, Finsupp.single (p (r i)) (1 : 𝔽)) +
      (∑ j : {j // j ∉ s}, Finsupp.single (p j.val) (1 : 𝔽)) = _ at h
    simp only [hr] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  obtain ⟨n,e,h⟩ := pair_slots (fun j : {j // j ∉ s} ↦ p j.val) he
  let d := (Equiv.sumComm (Fin n × Bool) I).trans
    (((Equiv.ofInjective r r.injective).sumCongr e).trans (Equiv.sumCompl (fun j ↦ j ∈ s)))
  exact ⟨n,d,h,hr⟩

end BKP.Coarea.Contour
