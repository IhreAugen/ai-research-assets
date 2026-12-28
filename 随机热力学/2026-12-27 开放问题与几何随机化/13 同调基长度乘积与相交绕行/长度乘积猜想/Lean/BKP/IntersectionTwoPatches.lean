module

public import BKP.IntersectionTwoMatrix

/-!
# 闭覆盖的有向公共边

只使用三重交点处的关系。每块的内部拓扑以及公共边是否由多个分支构成均无须指定。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

open scoped Classical

namespace Mosaic


variable {X ι Λ V : Type*} [TopologicalSpace X] [Fintype ι] [LinearOrder ι]
  [AddCommGroup V]

def ordered (K : ι → Set X) (x : X) (t : ι × ι × ι) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ x ∈ K t.1 ∧ x ∈ K t.2.1 ∧ x ∈ K t.2.2

def triple (K : ι → Set X) := {x | ∃ t, ordered K x t}

/-- 四块不能在一点共存。每条公共边上的标签局部常值，能将三重交点分到至多两个一组。 -/
structure Patches (X ι Λ : Type*) [TopologicalSpace X] [Fintype ι] [LinearOrder ι] where
  K : ι → Set X
  closed : ∀ i, IsClosed (K i)
  cover : ∀ x, ∃ i, x ∈ K i
  unique : ∀ x a b, ordered K x a → ordered K x b → a = b
  finite : (triple K).Finite
  label : ι → ι → X → Λ
  local_tag : ∀ i j, i < j → ∀ x ∈ K i ∩ K j,
    ∀ᶠ y in 𝓝[K i ∩ K j] x, label i j y = label i j x
  at_most_two : ∀ i j, i < j → ∀ l : Λ,
    Set.ncard {x | x ∈ triple K ∧ x ∈ K i ∧ x ∈ K j ∧ label i j x = l} ≤ 2

namespace Patches

variable (D : Patches X ι Λ) (g : ι → X → V)

instance : Fintype ↥(triple D.K) := D.finite.fintype

def tags (x : ↥(triple D.K)) : ι × ι × ι := x.property.choose

theorem sorted (x : ↥(triple D.K)) : ordered D.K x.val (D.tags x) := x.property.choose_spec

/-- 在公共边上同时记录两块标号、局部分支标签和原函数差。 -/
def key (i j : ι) (x : X) : ι × ι × Λ × V :=
  (i,j,D.label i j x,g i x - g j x)

def side (i j : ι) (x : X) := Finsupp.single (D.key g i j x) (1:ℤ)

def rel (x : ↥(triple D.K)) : (ι × ι × Λ × V) →₀ ℤ :=
  let t := D.tags x
  D.side g t.1 t.2.1 x + D.side g t.2.1 t.2.2 x - D.side g t.1 t.2.2 x

theorem value (x : ↥(triple D.K)) (e : ι × ι × Λ × V) :
    let t := D.tags x
    (e = D.key g t.1 t.2.1 x ∧ D.rel g x e = 1) ∨
    (e = D.key g t.2.1 t.2.2 x ∧ D.rel g x e = 1) ∨
    (e = D.key g t.1 t.2.2 x ∧ D.rel g x e = -1) ∨ D.rel g x e = 0 := by
  dsimp only
  obtain ⟨h₁,h₂,_⟩ := D.sorted x
  simp only [rel,side,key,sub_apply,add_apply,Finsupp.single_apply]
  grind


theorem support (e : ι × ι × Λ × V) (x : ↥(triple D.K)) (h : D.rel g x e ≠ 0) :
    e.1 < e.2.1 ∧ x.val ∈ D.K e.1 ∧ x.val ∈ D.K e.2.1 ∧
      D.label e.1 e.2.1 x.val = e.2.2.1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := D.sorted x
  rcases D.value g x e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|he
  · exact ⟨h₁,h₃,h₄,rfl⟩
  · exact ⟨h₂,h₄,h₅,rfl⟩
  · exact ⟨h₁.trans h₂,h₃,h₅,rfl⟩
  exact (h he).elim

theorem signed : Signed (D.rel g) := by
  constructor
  · intro x e
    rcases D.value g x e with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|h
    · exact .inr (.inl h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    exact .inl h
  intro e
  by_cases he : ∃ x, D.rel g x e ≠ 0
  · obtain ⟨y,hy⟩ := he
    have hl := (D.support g e y hy).1
    have h := D.at_most_two _ _ hl e.2.2.1
    rw [← Set.ncard_coe_finset]
    apply le_trans _ h
    refine Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      (D.finite.subset (fun _ hx => hx.1))
    intro x hx
    exact ⟨x.property,(D.support g e x (Finset.mem_filter.mp hx).2).2⟩
  push Not at he
  simp [he]

abbrev Labels := ((ι × ι × Λ × V) →₀ ℤ) ⧸ Submodule.span ℤ (range (D.rel g))

def project : ((ι × ι × Λ × V) →₀ ℤ) →ₗ[ℤ] D.Labels g :=
  (Submodule.span ℤ (range (D.rel g))).mkQ

def diff (i j : ι) (x : X) : D.Labels g :=
  if i < j then D.project g (D.side g i j x)
  else if j < i then -D.project g (D.side g j i x)
  else 0

theorem diff_flip (i j : ι) (x : X) : D.diff g i j x = -D.diff g j i x := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [diff,h,h.not_gt]
  · simp [diff]
  · simp [diff,h,h.not_gt]

theorem diff_diag (i : ι) (x : X) : D.diff g i i x = 0 := by simp [diff]

theorem ordered_step {i j k : ι} {x : X} (h : ordered D.K x (i,j,k)) :
    D.diff g i j x + D.diff g j k x = D.diff g i k x := by
  let y : ↥(triple D.K) := ⟨x,⟨(i,j,k),h⟩⟩
  have he : D.tags y = (i,j,k) := D.unique x _ _ (D.sorted y) h
  have hz : D.project g (D.rel g y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self y))
  rw [rel,he] at hz
  simp only [map_sub,map_add,sub_eq_zero] at hz
  have h₁ : i < j := h.1
  have h₂ : j < k := h.2.1
  simpa only [diff,ite_eq_left h₁,ite_eq_left h₂,ite_eq_left (h₁.trans h₂)] using hz


theorem step {i j k : ι} {x : X} (hi : x ∈ D.K i) (hj : x ∈ D.K j) (hk : x ∈ D.K k) :
    D.diff g i j x + D.diff g j k x = D.diff g i k x := by
  rcases lt_trichotomy i j with h₁|rfl|h₁
  · rcases lt_trichotomy j k with h₂|rfl|h₂
    · exact D.ordered_step g ⟨h₁,h₂,hi,hj,hk⟩
    · rw [D.diff_diag,add_zero]
    rcases lt_trichotomy i k with h₃|rfl|h₃
    · rw [← D.ordered_step g (i := i) (j := k) (k := j) ⟨h₃,h₂,hi,hk,hj⟩,
        D.diff_flip g j k,add_neg_cancel_right]
    · rw [D.diff_diag,D.diff_flip g j i,add_neg_cancel]
    rw [D.diff_flip g j k,← D.ordered_step g (i := k) (j := i) (k := j)
      ⟨h₃,h₁,hk,hi,hj⟩,D.diff_flip g i k]
    abel
  · rw [D.diff_diag,zero_add]
  rcases lt_trichotomy i k with h₂|rfl|h₂
  · rw [← D.ordered_step g (i := j) (j := i) (k := k) ⟨h₁,h₂,hj,hi,hk⟩,D.diff_flip g i j]
    abel
  · rw [D.diff_diag,D.diff_flip g j i,add_neg_cancel]
  rcases lt_trichotomy j k with h₃|rfl|h₃
  · rw [D.diff_flip g i j,← D.ordered_step g (i := j) (j := k) (k := i)
      ⟨h₃,h₂,hj,hk,hi⟩,D.diff_flip g i k]
    abel
  · rw [D.diff_diag,add_zero]
  rw [D.diff_flip g i k,← D.ordered_step g (i := k) (j := j) (k := i)
    ⟨h₃,h₁,hk,hj,hi⟩,D.diff_flip g i j,D.diff_flip g j k]
  abel

def total : ((ι × ι × Λ × V) →₀ ℤ) →ₗ[ℤ] V :=
  Finsupp.linearCombination ℤ (fun e => e.2.2.2)

theorem total_side (i j : ι) (x : X) :
    total (D.side g i j x) = g i x - g j x := by
  rw [total,side,Finsupp.linearCombination_single,one_smul]
  rfl

def restore : D.Labels g →ₗ[ℤ] V := by
  refine (Submodule.span ℤ (range (D.rel g))).liftQ total (Submodule.span_le.mpr ?_)
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [rel]
  simp only [map_add,map_sub,D.total_side]
  abel

theorem restore_diff (i j : ι) (x : X) :
    D.restore g (D.diff g i j x) = g i x - g j x := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [diff,ite_eq_left h]
    exact D.total_side g i j x
  · rw [D.diff_diag,map_zero,sub_self]
  rw [D.diff_flip g i j,diff,ite_eq_left h,map_neg,← neg_sub (g j x) (g i x)]
  exact congrArg Neg.neg (D.total_side g j i x)


/-- 光滑性在此不必使用。两块上原函数之差只需在重叠处局部常值。 -/
def Coherent : Prop :=
  ∀ i j x, x ∈ D.K i → x ∈ D.K j → ∀ᶠ y in 𝓝 x, g i y - g j y = g i x - g j x

theorem locally_same (h : D.Coherent g) {x : X} {i j : ι}
    (hi : x ∈ D.K i) (hj : x ∈ D.K j) :
    ∀ᶠ y in 𝓝 x, y ∈ D.K i → y ∈ D.K j → D.diff g i j x = D.diff g i j y := by
  have hlt (a b : ι) (hab : a < b) (ha : x ∈ D.K a) (hb : x ∈ D.K b) :
      ∀ᶠ y in 𝓝 x, y ∈ D.K a → y ∈ D.K b → D.diff g a b x = D.diff g a b y := by
    have ht := eventually_nhdsWithin_iff.mp (D.local_tag a b hab x ⟨ha,hb⟩)
    filter_upwards [ht,h a b x ha hb] with y hy he
    intro h₁ h₂
    simp only [diff,ite_eq_left hab,side,key,hy ⟨h₁,h₂⟩,he]
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact hlt _ _ hl hi hj
  · simp [diff_diag]
  filter_upwards [hlt _ _ hl hj hi] with y he
  intro h₁ h₂
  rw [D.diff_flip g i j x,D.diff_flip g i j y,he h₂ h₁]

end Patches

end Mosaic
end BKP.Intersection
