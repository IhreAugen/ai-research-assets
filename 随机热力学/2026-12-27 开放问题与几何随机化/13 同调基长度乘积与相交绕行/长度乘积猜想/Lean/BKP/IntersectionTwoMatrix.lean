module

public import BKP.IntersectionFreeRank

/-!
# 每列至多两个非零项的带符号关系

将三重交点视为关系，公共边视为生成元。每条公共边遇到的三重交点至多两个，
每次的系数为正负一。从整除的对称取整公式直接推出关系模的挠元被二消去。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

open scoped Classical

namespace Mosaic


/-- 对称取整的分子对 a 为奇函数，误差是余数之差。 -/
def adjust (n a : ℤ) := a/n - (-a)/n

theorem adjust_sign (n a b : ℤ) (h : b = 0 ∨ b = 1 ∨ b = -1) :
    adjust n a * b = adjust n (a*b) := by
  rcases h with rfl|rfl|rfl <;> simp [adjust]

theorem adjust_pair (n a b : ℤ) (h : n ∣ a + b) :
    n * (adjust n a + adjust n b) = 2 * (a+b) := by
  have h₁ : -a ≡ b [ZMOD n] := Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add,add_comm]; exact h)
  have h₂ : a ≡ -b [ZMOD n] := by simpa only [neg_neg] using h₁.neg
  change (-a) % n = b % n at h₁
  change a % n = (-b) % n at h₂
  unfold adjust
  linear_combination Int.mul_ediv_add_emod a n - Int.mul_ediv_add_emod (-a) n +
    Int.mul_ediv_add_emod b n - Int.mul_ediv_add_emod (-b) n + h₁ - h₂

variable {ι E : Type*}

theorem adjust_sum (s : Finset ι) (f : ι → ℤ) (hs : s.card ≤ 2) (n : ℤ)
    (h : n ∣ ∑ i ∈ s, f i) :
    n * (∑ i ∈ s, adjust n (f i)) = 2 * (∑ i ∈ s, f i) := by
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h₀|h₁|h₂
  · rw [Finset.card_eq_zero.mp h₀]
    simp
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h₁
    simp only [Finset.sum_singleton] at *
    simpa [adjust] using adjust_pair n (f a) 0 (by simpa using h)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h₂
    simp only [Finset.sum_pair hab] at *
    exact adjust_pair n _ _ h


variable [Fintype ι]

/-- 可由带符号图的邻接关系逐列检验。 -/
structure Signed (r : ι → E →₀ ℤ) : Prop where
  sign : ∀ i e, r i e = 0 ∨ r i e = 1 ∨ r i e = -1
  size : ∀ e, (Finset.univ.filter (fun i => r i e ≠ 0)).card ≤ 2

variable {r : ι → E →₀ ℤ}

theorem column (a : ι → ℤ) (e : E) :
    (∑ i, a i • r i) e = ∑ i ∈ Finset.univ.filter (fun i => r i e ≠ 0), a i * r i e := by
  rw [Finset.sum_filter_of_ne (fun i _ h => right_ne_zero_of_mul h)]
  simp only [sum_apply,smul_apply,smul_eq_mul]

theorem Signed.twice (h : Signed r) {n : ℤ} (hn : n ≠ 0)
    {u : E →₀ ℤ} (hu : n • u ∈ Submodule.span ℤ (range r)) :
    (2:ℤ) • u ∈ Submodule.span ℤ (range r) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨fun i => adjust n (a i),?_⟩
  ext e
  have he := DFunLike.congr_fun ha e
  rw [column,smul_apply,smul_eq_mul] at he
  rw [column,smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ hn
  simp_rw [fun i => adjust_sign n (a i) (r i e) (h.sign i e)]
  rw [adjust_sum _ _ (h.size e) n ⟨u e,he⟩,he,mul_left_comm]

theorem Signed.quotient (h : Signed r) {n : ℤ} (hn : n ≠ 0)
    {u : (E →₀ ℤ) ⧸ Submodule.span ℤ (range r)} (hu : n • u = 0) : (2:ℤ) • u = 0 := by
  obtain ⟨x,rfl⟩ := (Submodule.span ℤ (range r)).mkQ_surjective u
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hu ⊢
  exact h.twice hn hu

end Mosaic
end BKP.Intersection
