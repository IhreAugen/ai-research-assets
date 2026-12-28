module

public import BKP.CoareaBoundarySlots

/-!
# 从零同调类取得原拼接接口需要的奇异三角片

这里的三角片在目标上，是定义一维奇异同调时的连续奇异单形。
它们不构成源曲面的嵌入三角剖分。体现在接口中，投影取目标空间的
恒等映射，域的来源及其真实投影已经在边界同调定理中证明。
-/

@[expose] public noncomputable section

open Set Function unitInterval BKP.Singular
open BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Topology Classical

namespace BKP.Coarea.Contour

variable {S ι : Type*} [TopologicalSpace S]

/-- 模二张成中的每条一链都是有限个奇异三角形边界的和。 -/
theorem finite_faces {z : Edges 𝔽 S} (hz : z ∈ boundaries 𝔽 S) :
    ∃ (n : ℕ) (f : Fin n → C(Triangle,S)), ∑ i, face 𝔽 (f i) = z := by
  unfold boundaries at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨q,rfl⟩ := hz
    exact ⟨1,fun _ ↦ q,by simp⟩
  | zero => exact ⟨0,Fin.elim0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,p,rfl⟩ := hx
    obtain ⟨n,q,rfl⟩ := hy
    let e := (Fintype.equivFin (Fin m ⊕ Fin n)).symm
    refine ⟨_,Sum.elim p q ∘ e,?_⟩
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun i ↦ face 𝔽 (Sum.elim p q i)),Fintype.sum_sum_type]
    rfl
  | smul a x _ h =>
    have ha : a = 0 ∨ a = 1 := by clear h; revert a; decide
    rcases ha with rfl|rfl
    · rw [zero_smul]
      exact ⟨0,Fin.elim0,by simp⟩
    rwa [one_smul]

variable [Fintype ι]

theorem chain_of_zero (rim : ι → RingLoop S) (h : ∑ i, cls (rim i) = 0) :
    ∃ (n : ℕ) (f : Fin n → C(Triangle,S)), ∑ i, face 𝔽 (f i) =
      ∑ i, generator 𝔽 (rim i).2.toContinuousMap := by
  apply finite_faces
  have hh := congrArg (cyclesMod 𝔽 S).subtype h
  rw [map_sum,map_zero] at hh
  change ∑ i, (boundaries 𝔽 S).mkQ (generator 𝔽 (rim i).2.toContinuousMap) = 0 at hh
  rwa [← map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hh


def slotSum (f : C(Triangle,S)) := ∑ i : Fin 3, generator 𝔽 (f.comp (corner i))

theorem slotSum_eq (f : C(Triangle,S)) : slotSum f = face 𝔽 f := by
  have h₀ : corner 0 = front := by simp [corner]
  have h₁ : corner 1 = back := by simp [corner]
  have h₂ : corner 2 = diag := by simp [corner]
  rw [slotSum,Fin.sum_univ_three,h₀,h₁,h₂,face,sub_eq_add_neg,neg_self]

/-- 这是一片压在线上的退化奇异三角形，其第一条边恰为指定的参数化。 -/
def flat (q : RingLoop S) : C(Triangle,S) :=
  ⟨fun z ↦ q.2 z.val.2,by fun_prop⟩

/-- 同一条闭路允许在不同位置多次出现。给每一项补上一对相同三角片，
保持整条链不变，同时保证每次出现都有独立的边槽可用。 -/
theorem enough_slots (rim : ι → RingLoop S) (h : ∑ i, cls (rim i) = 0) :
    ∃ (n : ℕ) (f : Fin n → C(Triangle,S)) (r : ι ↪ Fin n × Fin 3),
      (∀ i, piece (.id S) f (r i) = (rim i).2.toContinuousMap) ∧
      ∑ j, generator 𝔽 (piece (.id S) f j) =
        ∑ i, generator 𝔽 (rim i).2.toContinuousMap := by
  obtain ⟨m,g,hg⟩ := chain_of_zero rim h
  let J := Fin m ⊕ (ι × Bool)
  let e := Fintype.equivFin J
  let F : J → C(Triangle,S) := Sum.elim g (fun i ↦ flat (rim i.1))
  let f := F ∘ e.symm
  let r : ι ↪ Fin (Fintype.card J) × Fin 3 :=
    ⟨fun i ↦ (e (.inr (i,true)),0),by
      intro i j h'
      exact congrArg Prod.fst (Sum.inr.inj (e.injective (congrArg Prod.fst h')))⟩
  refine ⟨_,f,r,?_,?_⟩
  · intro i
    change (F (e.symm (e (.inr (i,true))))).comp (corner 0) = _
    rw [e.symm_apply_apply]
    have h₀ : corner 0 = front := by simp [corner]
    rw [h₀]
    rfl
  · rw [Fintype.sum_prod_type]
    change ∑ j, slotSum (f j) = _
    simp only [slotSum_eq]
    change ∑ j, face 𝔽 (F (e.symm j)) = _
    rw [Equiv.sum_comp e.symm (fun j ↦ face 𝔽 (F j)),Fintype.sum_sum_type]
    change (∑ i, face 𝔽 (g i)) + (∑ j : ι × Bool, face 𝔽 (flat (rim j.1))) = _
    rw [hg,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,twice_zero,Finset.sum_const_zero,add_zero]


/-- 以恒等映射读取目标上的奇异填充。各外圈无需再细分。 -/
theorem filled_of_zero (rim : ι → RingLoop S) (h : ∑ i, cls (rim i) = 0) :
    Filled (.id S) rim := by
  obtain ⟨n,f,r,hr,he⟩ := enough_slots rim h
  obtain ⟨m,e,hi,ho⟩ := reserve_slots (piece (.id S) f) (fun i ↦ (rim i).2.toContinuousMap) r hr he
  let b : ((i : ι) × Fin 1) ≃ ι :=
    ⟨fun a ↦ a.1,fun i ↦ ⟨i,0⟩,by rintro ⟨i,j⟩; simp [Subsingleton.elim j 0],fun _ ↦ rfl⟩
  let t := fun (_ : ι) (j : ℕ) ↦ if j = 0 then (0:I) else 1
  refine ⟨n,m,f,fun _ ↦ 1,t,((Equiv.refl _).sumCongr b).trans e,
    fun _ ↦ rfl,fun _ ↦ rfl,fun j ↦ Or.inl (hi j),?_⟩
  intro i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  left
  change piece (.id S) f (e (.inr i)) = ((rim i).2.subpath 0 1).toContinuousMap
  rw [ho i,Path.subpath_zero_one]
  rfl

end BKP.Coarea.Contour
