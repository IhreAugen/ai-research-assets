module

public import BKP.CoareaBoundaryFamily

/-!
# 局部切除不改变投影边界总类

在相对链上用同一条源弧连接新旧两份分割表。每条保留弧所在的行与列
均只有一个非零候选项。不在共同区域中的弧则完全投进被忘掉的小邻域。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Singular BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Topology Classical

namespace BKP.Coarea.Contour

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace S]
  {K L E D : Set M} {ρ : M → S}

namespace Family.Split

variable {A : Family K} {B : Family L} (P : A.Split D) (Q : B.Split D)
  (h : ContinuousOn ρ K) (g : ContinuousOn ρ L) {V : Set S}

theorem vanish (ho : IsOpen E) (hv : MapsTo ρ (K \ E) V) (i : Index P)
    (hn : ¬ active D E (arc P i)) : value P h V i = 0 := by
  apply trace_zero 𝔽 V (asPath (mapped P h i))
  rintro _ ⟨t,rfl⟩
  exact hv ⟨subset P i (mem_range_self t),(clean P i).outside ho hn (mem_range_self t)⟩

theorem match_exists (H : Shared K L E D) (i : Index P)
    (hi : active D E (arc P i)) :
    ∃ j : Index Q, range (arc P i) = range (arc Q j) := by
  obtain ⟨x,hx,he⟩ := hi
  obtain ⟨j,hj⟩ := cover Q ((H.same x he).mp (subset P i hx.1))
  exact ⟨j,H.matching (clean P i) (clean Q j) (subset P i) (subset Q j)
    hx ⟨hj,hx.2⟩ he⟩

theorem row (H : Shared K L E D) (hv : MapsTo ρ (K \ E) V) (i : Index P) :
    value P h V i = ∑ j : Index Q,
      if range (arc P i) = range (arc Q j) then value P h V i else 0 := by
  by_cases h' : active D E (arc P i)
  · obtain ⟨j,hj⟩ := match_exists P Q H i h'
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hne
      apply ite_eq_right
      intro he
      obtain ⟨x,hx,_⟩ := h'
      exact hne (unique Q hx.2 (show x ∈ range (arc Q k) by rw [← he]; exact hx.1)
        (show x ∈ range (arc Q j) by rw [← hj]; exact hx.1))
    · simp
  simp [vanish P h H.opened hv i h']

include P Q in
theorem compare (H : Shared K L E D) (hv : MapsTo ρ (K \ E) V) (hw : MapsTo ρ (L \ E) V) :
    forgetAway 𝔽 V (A.total h) = forgetAway 𝔽 V (B.total g) := by
  rw [← total P,← total Q]
  conv_lhs => enter [2,i]; rw [row P Q h H hv i]
  conv_rhs => enter [2,j]; rw [row Q P g H.symm hw j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases he : range (arc P i) = range (arc Q j)
  · rw [ite_eq_left he,ite_eq_left he.symm]
    exact congrArg (away 𝔽 V).mkQ ((clean P i).edge_eq (clean Q j) he
      _ _ (pointwise P h i) (pointwise Q g j))
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]

end Family.Split


/-- 忘掉 V 上的路径后仍能唯一恢复一条闭链的同调类。 -/
theorem forget_injective {V : Set S}
    (hv : ∀ x : S, ∀ p : Path x x, range p ⊆ V → loopClass 𝔽 p = 0) :
    Injective (forgetAway 𝔽 V) := by
  intro a b he
  apply sub_eq_zero.mp
  exact vanishing V 𝔽 (LinearMap.id : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S) hv _
    ((map_sub (forgetAway 𝔽 V) a b).trans (sub_eq_zero.mpr he))

/-- 两份边界在 E 上一致，原边界只在有限多个点可能走出 E。
两份边界在 E 以外的部分只需投影到同一个零调邻域 V。 -/
theorem compare_total (A : Family K) (B : Family L) (h : ContinuousOn ρ K)
    (g : ContinuousOn ρ L) (hk : Line.Charts K) (hl : Line.Charts L)
    (ho : IsOpen E) (he : ∀ x ∈ E, x ∈ K ↔ x ∈ L)
    (hf : (K ∩ frontier E).Finite) {V : Set S} (hv : MapsTo ρ (K \ E) V)
    (hw : MapsTo ρ (L \ E) V)
    (hn : ∀ x : S, ∀ p : Path x x, range p ⊆ V → loopClass 𝔽 p = 0) :
    A.total h = B.total g := by
  let D := (K ∩ frontier E) ∪ (A.pins ∪ B.pins)
  have hd : D.Finite := hf.union (A.pins_finite.union B.pins_finite)
  have hc : IsClosed K := by
    conv => arg 1; rw [A.cover]
    exact isClosed_iUnion_of_finite (fun i ↦ (isCompact_range (A.p i).2.continuous).isClosed)
  have H : Shared K L E D := by
    refine ⟨hk,hl,hd,ho,he,K ∩ closure E,hc.inter isClosed_closure,?_⟩
    intro x hx
    constructor
    · intro hm
      exact ⟨hx.1.elim id ((he x hm).mpr),subset_closure hm⟩
    · intro hm
      by_contra h'
      exact hx.2 (Or.inl ⟨hm.1,by rw [ho.frontier_eq]; exact ⟨hm.2,h'⟩⟩)
  obtain ⟨P⟩ := A.split_exists hd (fun _ hx ↦ Or.inr (Or.inl hx))
  obtain ⟨Q⟩ := B.split_exists hd (fun _ hx ↦ Or.inr (Or.inr hx))
  exact forget_injective hn (Family.Split.compare P Q h g H hv hw)

end BKP.Coarea.Contour
