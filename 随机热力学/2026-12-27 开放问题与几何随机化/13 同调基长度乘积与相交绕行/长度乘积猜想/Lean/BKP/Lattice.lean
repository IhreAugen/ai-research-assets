module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# 长度乘积证明中的同调线性代数（第 5、6 节）

上游把每条双侧缝的两极记为 p j 与 m j，给定公共基点一侧之外的极点集 D i。
这里只用集合的层状性，不假定整数基、行列式界或变换后各列的稀疏性。
全幺模定理允许行列指标与极点类型无限，每个方形子式单独在有限指标上处理。

先证明有符号集合矩阵全幺模。依照原文，从每个母集合减去极大真子集，
并验证方向相反的包含矩阵把互不相交的剩余集合重新相加。
再给出逐列选择与同调交矩阵合并的接口。曲线的分离性及交数等式由几何部分提供。
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Classical

namespace BKP.Lattice

variable {α ι κ : Type*}

/-- 共点的集合必可按包含关系比较，包括重复集合。 -/
def Laminar (D : ι → Set α) : Prop :=
  ∀ i k x, x ∈ D i → x ∈ D k → D i ⊆ D k ∨ D k ⊆ D i

/-- 每个点至多属于一行。 -/
def Separated (D : ι → Set α) : Prop :=
  ∀ i k x, x ∈ D i → x ∈ D k → i = k

/-- 取值为零或一的整数指标。 -/
def bit (s : Set α) (x : α) : ℤ := if x ∈ s then 1 else 0

/-- 选出的缝的坐标矩阵。每列对应有方向的一对极点。 -/
def signed (D : ι → Set α) (p m : κ → α) : Matrix ι κ ℤ :=
  Matrix.of fun i j => bit (D i) (p j) - bit (D i) (m j)

@[simp] theorem signed_apply (D : ι → Set α) (p m : κ → α) (i : ι) (j : κ) :
    signed D p m i j = bit (D i) (p j) - bit (D i) (m j) := rfl

/-- 剩余集合含恰由这一行最小地覆盖的点。 -/
def residual (D : ι → Set α) (i : ι) : Set α :=
  {x | x ∈ D i ∧ ∀ k, x ∈ D k → D i ⊆ D k}

/-- 严格小的行在原集合中被减掉。 -/
theorem mem_residual_iff {D : ι → Set α} (h : Laminar D) (i : ι) (x : α) :
    x ∈ residual D i ↔ x ∈ D i ∧ ∀ k, D k ⊂ D i → x ∉ D k := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, fun k hk hmem => hk.2 (hmin k hmem)⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun k hk => ?_⟩
    rcases h i k x hx hk with hik | hki
    · exact hik
    · by_contra hnot
      exact hn k ⟨hki, hnot⟩ hk

theorem residual_separated {D : ι → Set α} (hi : Function.Injective D) :
    Separated (residual D) := by
  intro i k x hx hy
  exact hi (Set.Subset.antisymm (hx.2 k hy.1) (hy.2 i hx.1))

theorem residual_covers [Fintype ι] {D : ι → Set α} (h : Laminar D)
    {x : α} (hx : ∃ i, x ∈ D i) : ∃ i, x ∈ residual D i := by
  let s := Finset.univ.filter fun i => x ∈ D i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_minimalFor D s hs
  have hxi := (Finset.mem_filter.mp hi).2
  refine ⟨i, hxi, fun k hk => ?_⟩
  exact (h i k x hxi hk).elim id fun hki =>
    hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) hki

/-- 包含矩阵。按包含排序后它是下幺三角矩阵。 -/
def inclusion (D : ι → Set α) : Matrix ι ι ℤ :=
  Matrix.of fun i k => if D k ⊆ D i then 1 else 0

@[simp] theorem inclusion_apply (D : ι → Set α) (i k : ι) :
    inclusion D i k = if D k ⊆ D i then 1 else 0 := rfl

/-- 有限置换不可能把每个集合都送到超集且至少一次严格增大。
在一个固定点上对所有指标求和即可，不需要数极点的个数。 -/
private theorem perm_inclusions [Fintype ι] (D : ι → Set α) (σ : Equiv.Perm ι)
    (h : ∀ i, D i ⊆ D (σ i)) (i : ι) : D (σ i) = D i := by
  refine Set.Subset.antisymm ?_ (h i)
  intro x hx
  by_contra hn
  let f : ι → ℕ := fun j => if x ∈ D j then 1 else 0
  have hlt : (∑ j, f j) < ∑ j, f (σ j) := by
    refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, ?_⟩
    · intro j _
      by_cases hj : x ∈ D j
      · simp [f, hj, h j hj]
      · simp [f, hj]
    · simp [f, hn, hx]
  rw [Equiv.sum_comp σ f] at hlt
  exact (lt_irrefl _ hlt)

/-- 只沿包含关系出现非零元且对角为一时，Leibniz 展开仅恒等置换有贡献。 -/
private theorem det_supported [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (hi : Function.Injective D) (A : Matrix ι ι ℤ) (hd : ∀ i, A i i = 1)
    (hs : ∀ i k, ¬ D k ⊆ D i → A i k = 0) : A.det = 1 := by
  rw [Matrix.det_apply', Fintype.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hd]
  · intro σ hσ
    have hf : ¬ ∀ i, D i ⊆ D (σ i) := by
      intro hall
      exact hσ (Equiv.ext fun i => hi (perm_inclusions D σ hall i))
    obtain ⟨i, hnot⟩ := not_forall.mp hf
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by exact hs _ _ hnot), mul_zero]

theorem det_inclusion [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (hi : Function.Injective D) : (inclusion D).det = 1 := by
  apply det_supported hi
  · simp
  · intro i k h
    simp [h]

private theorem recover_bit [Fintype ι] {D : ι → Set α} (h : Laminar D)
    (hi : Function.Injective D) (i : ι) (x : α) :
    (∑ k, inclusion D i k * bit (residual D k) x) = bit (D i) x := by
  by_cases hx : ∃ k, x ∈ D k
  · obtain ⟨r, hr⟩ := residual_covers h hx
    rw [Fintype.sum_eq_single r]
    · have hiff : D r ⊆ D i ↔ x ∈ D i :=
        ⟨fun hri => hri hr.1, fun hxi => hr.2 i hxi⟩
      simp [bit, hr, hiff]
    · intro k hk
      have hnot : x ∉ residual D k :=
        fun hmem => hk (residual_separated hi k r x hmem hr)
      simp [bit, hnot]
  · have hn : ∀ k, x ∉ D k := fun k hmem => hx ⟨k, hmem⟩
    have hn' : ∀ k, x ∉ residual D k := fun k hmem => hn k hmem.1
    simp [bit, hn, hn']

theorem signed_factor [Fintype ι] {D : ι → Set α} (h : Laminar D)
    (hi : Function.Injective D) (p m : κ → α) :
    signed D p m = inclusion D * signed (residual D) p m := by
  ext i j
  simp only [Matrix.mul_apply, signed_apply, mul_sub, Finset.sum_sub_distrib,
    recover_bit h hi]



/-! ## 原文逐行相减的方向

所有子行的判定都针对原始集合。对每个点而言，如果它在某一真子集中，
就在唯一一个极大真子集中，故按极大真子集减法恰好得到 residual。
-/

/-- j 是 i 的一个极大真子集。 -/
def Immediate (D : ι → Set α) (i j : ι) : Prop :=
  D j ⊂ D i ∧ ∀ k, D k ⊂ D i → D j ⊆ D k → D k ⊆ D j

/-- 逐行减去原来的直接子行。 -/
def clearing [DecidableEq ι] (D : ι → Set α) : Matrix ι ι ℤ :=
  1 - Matrix.of fun i j => if Immediate D i j then 1 else 0

theorem subtract_bit [Fintype ι] {D : ι → Set α} (h : Laminar D)
    (hi : Function.Injective D) (i : ι) (x : α) :
    bit (residual D i) x = bit (D i) x -
      ∑ k, (if Immediate D i k then (1 : ℤ) else 0) * bit (D k) x := by
  by_cases hex : ∃ j, D j ⊂ D i ∧ x ∈ D j
  · let s := univ.filter (fun k => D k ⊂ D i ∧ x ∈ D k)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_maximalFor D s hs
    obtain ⟨hji, hx⟩ := (mem_filter.mp hj).2
    have him : Immediate D i j := ⟨hji, fun k hk hjk =>
      hmax (mem_filter.mpr ⟨mem_univ _, hk, hjk hx⟩) hjk⟩
    have hn : x ∉ residual D i := fun hr => hji.2 (hr.2 j hx)
    rw [Fintype.sum_eq_single j]
    · simp [bit, hji.1 hx, hx, hn, him]
    · intro k hkj
      by_cases hk : Immediate D i k
      · have hnot : x ∉ D k := by
          intro hmem
          apply hkj
          apply hi
          rcases h k j x hmem hx with hkj' | hjk'
          · exact Set.Subset.antisymm hkj' (hk.2 j hji hkj')
          · exact Set.Subset.antisymm (him.2 k hk.1 hjk') hjk'
        simp [bit, hnot]
      · simp [hk]
  · have hmem : x ∈ residual D i ↔ x ∈ D i :=
      ⟨fun hx => hx.1, fun hx => (mem_residual_iff h i x).mpr
        ⟨hx, fun k hk hmem => hex ⟨k, hk, hmem⟩⟩⟩
    rw [Finset.sum_eq_zero]
    · simp [bit, hmem]
    · intro k _
      by_cases hk : Immediate D i k
      · have hnot : x ∉ D k := fun hx => hex ⟨k, hk.1, hx⟩
        simp [bit, hnot]
      · simp [hk]

theorem subtract_rows [Fintype ι] [DecidableEq ι] {D : ι → Set α} (h : Laminar D)
    (hi : Function.Injective D) (p m : κ → α) :
    clearing D * signed D p m = signed (residual D) p m := by
  rw [clearing, Matrix.sub_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, signed_apply,
    mul_sub, Finset.sum_sub_distrib, subtract_bit h hi]
  exact sub_sub_sub_comm _ _ _ _

theorem det_clearing [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (hi : Function.Injective D) : (clearing D).det = 1 := by
  apply det_supported hi
  · simp [clearing, Immediate]
  · intro i k h
    have hne : i ≠ k := by
      intro heq
      exact h (by rw [heq])
    have hn : ¬ Immediate D i k := fun him => h him.1.1
    simp [clearing, hne, hn]

/-! ## 互不相交的剩余集合对应有向关联矩阵 -/

/-- 三种可能的整数行列式。 -/
def Small (z : ℤ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

private theorem small_mul {a b : ℤ} (ha : Small a) (hb : Small b) : Small (a * b) := by
  rcases ha with h | h | h <;> rcases hb with g | g | g <;> simp [Small, h, g]

private theorem small_sign (n : ℕ) : Small ((-1 : ℤ) ^ n) := by
  induction n with
  | zero => simp [Small]
  | succ n ih =>
    rw [pow_succ]
    exact small_mul ih (by simp [Small])

private theorem small_entry (D : ι → Set α) (p m : κ → α) (i : ι) (j : κ) :
    Small (signed D p m i j) := by
  by_cases hp : p j ∈ D i <;> by_cases hm : m j ∈ D i <;>
    simp [Small, bit, hp, hm]

theorem Separated.sum_bit [Fintype ι] {D : ι → Set α} (h : Separated D)
    {x : α} (hx : ∃ i, x ∈ D i) : (∑ i, bit (D i) x) = 1 := by
  obtain ⟨i, hi⟩ := hx
  rw [Fintype.sum_eq_single i]
  · simp [bit, hi]
  · intro k hk
    have hn : x ∉ D k := fun hmem => hk (h k i x hmem hi)
    simp [bit, hn]

private theorem Separated.support [Nonempty ι] {D : ι → Set α} (h : Separated D) (x : α) :
    ∃ i, ∀ k, k ≠ i → x ∉ D k := by
  by_cases hx : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, fun k hk hmem => hk (h k i x hmem hi)⟩
  · exact ⟨Classical.arbitrary ι, fun k _ hmem => hx ⟨k, hmem⟩⟩

private theorem sparse_of_missing [Nonempty ι] {D : ι → Set α} (h : Separated D)
    (p m : κ → α) (j : κ)
    (hj : ¬ ((∃ i, p j ∈ D i) ∧ (∃ i, m j ∈ D i))) :
    ∃ i, ∀ k, k ≠ i → signed D p m k j = 0 := by
  by_cases hp : ∃ i, p j ∈ D i
  · obtain ⟨i, hi⟩ := h.support (p j)
    refine ⟨i, fun k hk => ?_⟩
    have hm : m j ∉ D k := fun hmem => hj ⟨hp, k, hmem⟩
    simp [bit, hi k hk, hm]
  · obtain ⟨i, hi⟩ := h.support (m j)
    refine ⟨i, fun k hk => ?_⟩
    have hn : p j ∉ D k := fun hmem => hp ⟨k, hmem⟩
    simp [bit, hi k hk, hn]

/-- 每一列和为零时，以所有行之和替换任意一行。 -/
private theorem det_zero_of_balanced [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℤ) (h : ∀ j, (∑ i, A i j) = 0) : A.det = 0 := by
  let r := Classical.arbitrary ι
  have H := Matrix.det_updateRow_sum A r (fun _ => 1)
  simp only [one_smul] at H
  rw [← H]
  apply Matrix.det_eq_zero_of_row_eq_zero r
  intro j
  rw [Matrix.updateRow_self]
  exact (Finset.sum_apply _ _ (fun i l => A i l)).trans (h j)

/-- 如果每列的两极都落在剩余集合中，列和为零。否则沿稀疏列展开。 -/
theorem separated_small_fin (n : ℕ) (D : Fin n → Set α) (p m : Fin n → α)
    (h : Separated D) : Small (signed D p m).det := by
  induction n with
  | zero => simp [Small]
  | succ n ih =>
    by_cases hc : ∀ j, (∃ i, p j ∈ D i) ∧ (∃ i, m j ∈ D i)
    · have hz : (signed D p m).det = 0 := by
        apply det_zero_of_balanced
        intro j
        simp only [signed_apply, Finset.sum_sub_distrib, h.sum_bit (hc j).1,
          h.sum_bit (hc j).2, sub_self]
      exact Or.inl hz
    · obtain ⟨j, hj⟩ := not_forall.mp hc
      obtain ⟨i, hi⟩ := sparse_of_missing h p m j hj
      rw [Matrix.det_succ_column _ j, Fintype.sum_eq_single i]
      · refine small_mul (small_mul (small_sign _) (small_entry D p m i j)) ?_
        have hres : Separated (D ∘ i.succAbove) := by
          intro a b x ha hb
          exact Fin.succAbove_right_injective (h (i.succAbove a) (i.succAbove b) x ha hb)
        exact ih (D ∘ i.succAbove) (p ∘ j.succAbove) (m ∘ j.succAbove) hres
      · intro k hk
        rw [hi k hk, mul_zero, zero_mul]

theorem separated_small [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (h : Separated D) (p m : ι → α) : Small (signed D p m).det := by
  let e := (Fintype.equivFin ι).symm
  rw [← Matrix.det_submatrix_equiv_self e (signed D p m)]
  have h' : Separated (D ∘ e) := by
    intro i k x hx hy
    exact e.injective (h _ _ x hx hy)
  exact separated_small_fin _ (D ∘ e) (p ∘ e) (m ∘ e) h'

/-- 第 6 节的整数提升。重复集合给出相同行，因此不必把集合互异当作假设。 -/
theorem laminar_small [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (h : Laminar D) (p m : ι → α) : Small (signed D p m).det := by
  by_cases hi : Function.Injective D
  · have ht := separated_small (residual_separated hi) p m
    rw [← subtract_rows h hi, Matrix.det_mul, det_clearing hi, one_mul] at ht
    exact ht
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hi
    left
    apply Matrix.det_zero_of_row_eq hne
    funext j
    simp [hik]

/-- 任意行、列数下，所有方形子式的绝对值都不超过一。 -/
theorem laminar_totallyUnimodular {D : ι → Set α}
    (h : Laminar D) (p m : κ → α) : (signed D p m).IsTotallyUnimodular := by
  intro n f g _ _
  have hsub : Laminar (D ∘ f) := fun i k x => h (f i) (f k) x
  have hz : Small ((signed D p m).submatrix f g).det :=
    laminar_small hsub (p ∘ g) (m ∘ g)
  rcases hz with hz | hz | hz
  · exact ⟨0, by simp [hz]⟩
  · exact ⟨1, by simp [hz]⟩
  · exact ⟨-1, by simp [hz]⟩

theorem laminar_det_of_ne_zero [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (h : Laminar D) {p m : ι → α} (hne : (signed D p m).det ≠ 0) :
    (signed D p m).det = 1 ∨ (signed D p m).det = -1 :=
  (laminar_small h p m).resolve_left hne

theorem laminar_det_of_odd [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (h : Laminar D) {p m : ι → α} (ho : Odd (signed D p m).det) :
    (signed D p m).det = 1 ∨ (signed D p m).det = -1 := by
  apply laminar_det_of_ne_zero h
  intro hz
  rw [hz] at ho
  simp at ho


/-! ## 从模二独立到整数基 -/

variable {R : Type*} [CommRing R]

/-- 把可逆坐标矩阵的行直接组织成自由模的基。 -/
theorem basis_of_unit [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (hu : IsUnit A) :
    ∃ b : Module.Basis ι R (ι → R), ∀ i, b i = A.row i := by
  have hb : Function.Bijective A.vecMulLinear :=
    ⟨Matrix.vecMul_injective_of_isUnit hu, Matrix.vecMul_surjective_iff_isUnit.mpr hu⟩
  let e := LinearEquiv.ofBijective A.vecMulLinear hb
  refine ⟨(Pi.basisFun R ι).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact Matrix.single_one_vecMul i A

def modTwo (A : Matrix ι κ ℤ) : Matrix ι κ (ZMod 2) :=
  A.map fun x => (x : ZMod 2)

theorem modTwo_det_iff_odd [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (modTwo A).det ≠ 0 ↔ Odd A.det := by
  have h : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := by decide
  unfold modTwo
  rw [← Int.cast_det, h, ZMod.intCast_eq_one_iff_odd]

theorem laminar_unit_of_modTwo [Fintype ι] [DecidableEq ι] {D : ι → Set α}
    (h : Laminar D) {p m : ι → α} (hdet : (modTwo (signed D p m)).det ≠ 0) :
    IsUnit (signed D p m) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  rcases laminar_det_of_odd h ((modTwo_det_iff_odd _).mp hdet) with hz | hz <;> simp [hz]

/-- 输入模二缝坐标的独立性，输出整数坐标中的一组真正的整基。 -/
theorem integral_basis_of_modTwo_independent [Fintype ι] [DecidableEq ι]
    {D : ι → Set α} (h : Laminar D) {p m : ι → α}
    (hlin : LinearIndependent (ZMod 2) (modTwo (signed D p m)).row) :
    ∃ b : Module.Basis ι ℤ (ι → ℤ), ∀ i, b i = (signed D p m).row i := by
  apply basis_of_unit
  apply laminar_unit_of_modTwo h
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hlin)).ne_zero



/-! ## 厚核的整数提升

图上森林外的边给 ι，封帽面给 κ。两个索引集无需预设同样大。
A 的行是图上基本圈在封帽面同调中的坐标，D 的列是横截对偶。
-/


/-- 厚核删边。C 是删边前的圈空间，H 为取曲面同调类的线性映射。
按删边次序编号，区域边界 b j 在此前已删的边上系数全为零。
将任意给定类的代表逐次减去相应的边界，保持同调类并清空所有指定坐标。 -/
theorem clear_boundaries {E M : Type*} [AddCommGroup M] [Module R M] [LinearOrder ι]
    (C : Submodule R (E → R)) (H : (E → R) →ₗ[R] M) (e : ι → E)
    (b : ι → E → R) (hb : ∀ j, b j ∈ C) (hzero : ∀ j, H (b j) = 0)
    (hone : ∀ j, b j (e j) = 1) (hprev : ∀ i j, i < j → b j (e i) = 0)
    (s : Finset ι) (v : M) (hv : ∃ x ∈ C, H x = v) :
    ∃ x ∈ C, H x = v ∧ ∀ i ∈ s, x (e i) = 0 := by
  induction s using Finset.induction_on_max with
  | empty =>
    obtain ⟨x, hx, heq⟩ := hv
    exact ⟨x, hx, heq, by simp⟩
  | insert j s hj ih =>
    obtain ⟨x, hx, heq, hclear⟩ := ih
    refine ⟨x - x (e j) • b j, C.sub_mem hx (C.smul_mem _ (hb j)), ?_, ?_⟩
    · simp [hzero, heq]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hone]
      · simp [hprev i j (hj _ hi), hclear i hi]

/-- 横截对偶也说明原缝生成的整格为本原子格。
对任意整数向量 x，只要非零整数倍落在行空间中，则 x 也落在其中。 -/
theorem primitive_of_duals [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι κ ℤ} {D : Matrix κ ι ℤ} (hsplit : A * D = 1) :
    Function.Injective A.vecMul ∧
      ∀ (x : κ → ℤ) (n : ℤ), n ≠ 0 → n • x ∈ Set.range A.vecMul → x ∈ Set.range A.vecMul := by
  have hl : Function.LeftInverse D.vecMul A.vecMul := fun x => by
    change x ᵥ* A ᵥ* D = x
    rw [Matrix.vecMul_vecMul, hsplit, Matrix.vecMul_one]
  refine ⟨hl.injective, ?_⟩
  rintro x n hn ⟨y, hy⟩
  change y ᵥ* A = n • x at hy
  refine ⟨x ᵥ* D, ?_⟩
  have hmul : n • (x ᵥ* D ᵥ* A) = n • x := by
    rw [← Matrix.smul_vecMul, ← Matrix.smul_vecMul, ← hy,
      Matrix.vecMul_vecMul y, hsplit, Matrix.vecMul_one]
  funext j
  exact mul_left_cancel₀ hn (congrFun hmul j)

/-- 整数对偶给出分裂单射。模二满射再迫使两侧秩相等，因而对偶也给出反向恒等式。 -/
theorem core_inverse [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℤ} {D : Matrix κ ι ℤ}
    (hsplit : A * D = 1) (honto : Function.Surjective (modTwo A).vecMul) :
    Fintype.card ι = Fintype.card κ ∧ D * A = 1 := by
  have hinv : Function.Surjective D.vecMul :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.mpr ⟨A, hsplit⟩
  have hrank : Fintype.card ι = Fintype.card κ :=
    le_antisymm (card_le_of_surjective ℤ D.vecMulLinear hinv)
      (card_le_of_surjective (ZMod 2) (modTwo A).vecMulLinear honto)
  exact ⟨hrank, (Matrix.mul_eq_one_comm_of_card_eq ι κ ℤ hrank).mp hsplit⟩

/-- 厚核的基本圈给整数基。允许 ι 与 κ 使用不同编号。 -/
theorem core_basis [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℤ} {D : Matrix κ ι ℤ}
    (hsplit : A * D = 1) (honto : Function.Surjective (modTwo A).vecMul) :
    ∃ b : Module.Basis ι ℤ (κ → ℤ), ∀ i, b i = A.row i := by
  have hinj : Function.LeftInverse D.vecMul A.vecMul := fun x => by
    change x ᵥ* A ᵥ* D = x
    rw [Matrix.vecMul_vecMul, hsplit, Matrix.vecMul_one]
  have hb : Function.Bijective A.vecMulLinear :=
    ⟨hinj.injective, Matrix.vecMul_surjective_iff_exists_left_inverse.mpr
      ⟨D, (core_inverse hsplit honto).2⟩⟩
  let e := LinearEquiv.ofBijective A.vecMulLinear hb
  refine ⟨(Pi.basisFun ℤ ι).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact Matrix.single_one_vecMul i A

/-- 用封帽面上已知的交形式和图的横截对偶导出拼接所需的 J 块可逆性。 -/
theorem core_pairing_unit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℤ} {D : Matrix κ ι ℤ} {Ω : Matrix κ κ ℤ}
    (hsplit : A * D = 1) (honto : Function.Surjective (modTwo A).vecMul)
    (hΩ : IsUnit Ω) : IsUnit (A * Ω * Aᵀ).det := by
  obtain ⟨W, hw⟩ := isUnit_iff_exists_inv.mp hΩ
  have hright : A * Ω * Aᵀ * (Dᵀ * W * D) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (A * Ω) Aᵀ, ← Matrix.transpose_mul, (core_inverse hsplit honto).2,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc A Ω W, hw,
      Matrix.mul_one, hsplit]
  exact Matrix.isUnit_det_of_right_inverse hright

/-! ## 逐列选择

每一列有一个有限候选类型，不同列的候选数可不同。
不参与选择的核心、单侧缝和穿越圈可以用 Unit 型表示。
-/

/-- 多线性展开。若总和矩阵的行列式非零，则有一项行列式非零。 -/
theorem select_rows [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (v : ∀ i, γ i → (ι → R))
    (hn : (Matrix.of fun i => ∑ c, v i c).det ≠ 0) :
    ∃ f : ∀ i, γ i, (Matrix.of fun i => v i (f i)).det ≠ 0 := by
  have hexp : (Matrix.of fun i => ∑ c, v i c).det =
      ∑ f : ∀ i, γ i, (Matrix.of fun i => v i (f i)).det :=
    (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap.map_sum v
  by_contra hno
  apply hn
  rw [hexp]
  apply Finset.sum_eq_zero
  intro f _
  by_contra hf
  exact hno ⟨f, hf⟩

theorem select_columns [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (v : ∀ i, γ i → (ι → R))
    (hn : (Matrix.of fun i j => (∑ c, v j c) i).det ≠ 0) :
    ∃ f : ∀ i, γ i, (Matrix.of fun i j => v j (f j) i).det ≠ 0 := by
  have hr : (Matrix.of fun i => ∑ c, v i c).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact hn
  obtain ⟨f, hf⟩ := select_rows v hr
  refine ⟨f, ?_⟩
  rw [← Matrix.det_transpose]
  exact hf

/-- 每个候选都满足的边代价控制在选择后逐项保留。 -/
theorem select_columns_bounded [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (v : ∀ i, γ i → (ι → R))
    {δ : Type*} [LE δ] (cost : ∀ i, γ i → δ) (budget : ι → δ)
    (hc : ∀ i c, cost i c ≤ budget i)
    (hn : (Matrix.of fun i j => (∑ c, v j c) i).det ≠ 0) :
    ∃ f : ∀ i, γ i, (Matrix.of fun i j => v j (f j) i).det ≠ 0 ∧
      ∀ i, cost i (f i) ≤ budget i := by
  obtain ⟨f, hf⟩ := select_columns v hn
  exact ⟨f, hf, fun i => hc i _⟩

/-- 每行的一组选项模二相加给可逆矩阵。
来自不同行的任意选项只要满足层状条件，就能同时选出整基。
同一行内部的候选之间无需可比。 -/
theorem select_laminar_basis [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (s : ∀ i, γ i → Set α) (p m : ι → α)
    (hl : ∀ f : ∀ i, γ i, Laminar (fun i => s i (f i)))
    (hn : (Matrix.of fun i => ∑ c, fun j =>
      ((bit (s i c) (p j) - bit (s i c) (m j) : ℤ) : ZMod 2)).det ≠ 0) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis ι ℤ (ι → ℤ)),
      ∀ i, b i = (signed (fun k => s k (f k)) p m).row i := by
  let v : ∀ i, γ i → (ι → ZMod 2) := fun i c j =>
    ((bit (s i c) (p j) - bit (s i c) (m j) : ℤ) : ZMod 2)
  obtain ⟨f, hf⟩ := select_rows v hn
  refine ⟨f, ?_⟩
  apply basis_of_unit
  exact laminar_unit_of_modTwo (hl f) hf


/-! ## 同调交矩阵的拼接

令第一组为厚核与单侧圈，第二组为选中的缝，第三组为穿越圈。
交换后两组的列后，交矩阵成为分块三角形。允许任何一组为空。
-/

abbrev Index (ι κ : Type*) := (ι ⊕ κ) ⊕ κ

def pairing (J : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (U V T : Matrix κ κ R) : Matrix (Index ι κ) (Index ι κ) R :=
  Matrix.fromBlocks (Matrix.fromBlocks J 0 0 (0 : Matrix κ κ R))
    (Matrix.fromRows B U) (Matrix.fromCols C V) T

private def exchange (ι κ : Type*) : Equiv.Perm (Index ι κ) :=
  (Equiv.sumAssoc ι κ κ).trans
    ((Equiv.sumCongr (Equiv.refl ι) (Equiv.sumComm κ κ)).trans (Equiv.sumAssoc ι κ κ).symm)

private theorem pairing_exchange (J : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (U V T : Matrix κ κ R) :
    (pairing J B C U V T).submatrix id (exchange ι κ) =
      Matrix.fromBlocks (Matrix.fromBlocks J B 0 U) 0 (Matrix.fromCols C T) V := by
  apply Matrix.ext
  rintro ((i | i) | i) ((j | j) | j) <;> rfl

theorem pairing_det_unit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix ι ι R} {B : Matrix ι κ R} {C : Matrix κ ι R} {U V T : Matrix κ κ R}
    (hj : IsUnit J.det) (hu : IsUnit U.det) (hv : IsUnit V.det) :
    IsUnit (pairing J B C U V T).det := by
  have ha : IsUnit ((pairing J B C U V T).submatrix id (exchange ι κ)).det := by
    rw [pairing_exchange, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
    exact (hj.mul hu).mul hv
  rw [Matrix.det_permute'] at ha
  exact isUnit_of_mul_isUnit_right ha

/-- 交数按 X 的行记录。几何给定交矩阵的零块和三个非退化的配对。
结论是坐标矩阵在底环上可逆，无须先假定交形式已标准化。 -/
theorem coordinates_unit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix ι ι R} {B : Matrix ι κ R} {C : Matrix κ ι R} {U V T : Matrix κ κ R}
    (X Ω : Matrix (Index ι κ) (Index ι κ) R)
    (hform : X * Ω * Xᵀ = pairing J B C U V T)
    (hj : IsUnit J.det) (hu : IsUnit U.det) (hv : IsUnit V.det) :
    IsUnit X := by
  have hd : IsUnit (X * Ω * Xᵀ).det := by
    rw [hform]
    exact pairing_det_unit hj hu hv
  rw [Matrix.det_mul, Matrix.det_mul] at hd
  exact (Matrix.isUnit_iff_isUnit_det X).mpr
    (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hd))

variable {σ : Type*}

/-- 模二四组类。J 是封帽面原交矩阵，单侧圈的交矩阵为单位阵。
U 是缝与穿越圈的交数矩阵，图消元给出它的转置为单位上三角。 -/
theorem four_block_basis [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [LinearOrder κ]
    {J : Matrix ι ι (ZMod 2)} {B : Matrix (ι ⊕ σ) κ (ZMod 2)}
    {U T : Matrix κ κ (ZMod 2)}
    (X Ω : Matrix (Index (ι ⊕ σ) κ) (Index (ι ⊕ σ) κ) (ZMod 2))
    (hform : X * Ω * Xᵀ =
      pairing (Matrix.fromBlocks J 0 0 (1 : Matrix σ σ (ZMod 2))) B Bᵀ U Uᵀ T)
    (hj : J.det ≠ 0) (ht : Uᵀ.IsUpperTriangular) (hd : ∀ i, U i i = 1) :
    ∃ b : Module.Basis (Index (ι ⊕ σ) κ) (ZMod 2) (Index (ι ⊕ σ) κ → ZMod 2),
      ∀ i, b i = X.row i := by
  have hu : Uᵀ.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  have hv : U.det = 1 := (Matrix.det_transpose U).symm.trans hu
  apply basis_of_unit
  apply coordinates_unit X Ω hform
  · rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr hj
  · rw [hv]
    exact isUnit_one
  · rw [hu]
    exact isUnit_one


/-- 用全部候选之和验证三角条件，再为每一行选择一个代表。
原文第三块以外的固定行以单元素类型为候选即可。
结论不要求选择以后交矩阵仍三角。 -/
theorem four_block_choice [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [LinearOrder κ] {γ : Index (ι ⊕ σ) κ → Type*}
    [∀ i, Fintype (γ i)]
    {J : Matrix ι ι (ZMod 2)} {B : Matrix (ι ⊕ σ) κ (ZMod 2)}
    {U T : Matrix κ κ (ZMod 2)}
    (v : ∀ i, γ i → Index (ι ⊕ σ) κ → ZMod 2)
    (Ω : Matrix (Index (ι ⊕ σ) κ) (Index (ι ⊕ σ) κ) (ZMod 2))
    (hform : let X := Matrix.of fun i => ∑ c, v i c
             X * Ω * Xᵀ =
               pairing (Matrix.fromBlocks J 0 0 (1 : Matrix σ σ (ZMod 2))) B Bᵀ U Uᵀ T)
    (hj : J.det ≠ 0) (ht : Uᵀ.IsUpperTriangular) (hd : ∀ i, U i i = 1) :
    ∃ (f : ∀ i, γ i)
      (b : Module.Basis (Index (ι ⊕ σ) κ) (ZMod 2) (Index (ι ⊕ σ) κ → ZMod 2)),
        ∀ i, b i = v i (f i) := by
  let X := Matrix.of fun i => ∑ c, v i c
  obtain ⟨b, hb⟩ := four_block_basis X Ω hform hj ht hd
  have hu : IsUnit X := by
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    rw [← funext hb]
    exact b.linearIndependent
  obtain ⟨f, hf⟩ := select_rows v ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  exact ⟨f, basis_of_unit (Matrix.of fun i => v i (f i))
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hf))⟩

/-- 带符号的换基公式 U=V diag(ε) Cᵀ。V 来自选中的缝，C 为图圈的弦坐标。 -/
theorem seam_pairing_unit [Fintype κ] [DecidableEq κ]
    {V C : Matrix κ κ ℤ} (hv : IsUnit V) (hc : IsUnit C)
    (sgn : κ → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1) :
    IsUnit (V * Matrix.diagonal sgn * Cᵀ).det := by
  have hdiag : IsUnit (Matrix.diagonal sgn) := by
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro i
    rcases hs i with h | h <;> simp [h]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact (((Matrix.isUnit_iff_isUnit_det _).mp hv).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp hdiag)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hc)


/-- 图消元接口。给定在弦 j 上为一、其余弦为零的基本圈，
将它们按图的整数展开性质展开。系数给出弦坐标矩阵的整数左逆。
这里的 whole、span 分别对应 Graph.Whole 与 Graph.Certificate.lattice 的存在部分。
只在弦坐标上需要检查整性。 -/
theorem chord_unit_of_integral_cycles {E : Type*} [Fintype κ] [DecidableEq κ]
    (flow : (E → ℚ) → Prop) (cycle : κ → E → ℚ) (chord : κ → E)
    (whole : ∀ i j, ∃ z : ℤ, (z : ℚ) = cycle i (chord j))
    (span : ∀ x, flow x → (∀ e, ∃ n : ℤ, (n : ℚ) = x e) →
      ∃ z : κ → ℤ, (∑ i, (z i : ℚ) • cycle i) = x)
    (fundamental : ∀ i, ∃ x, flow x ∧ (∀ e, ∃ n : ℤ, (n : ℚ) = x e) ∧
      ∀ j, x (chord j) = if i = j then 1 else 0) :
    ∃ C : Matrix κ κ ℤ, IsUnit C ∧ ∀ i j, (C i j : ℚ) = cycle i (chord j) := by
  choose c hc using whole
  choose x hx hxint hxch using fundamental
  choose z hz using fun i => span (x i) (hx i) (hxint i)
  have hleft : (Matrix.of z : Matrix κ κ ℤ) * Matrix.of c = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    apply Int.cast_injective (α := ℚ)
    have hcoord := congrFun (hz i) (chord j)
    rw [hxch] at hcoord
    simpa only [Matrix.of_apply, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one,
      Int.cast_zero, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoord
  exact ⟨Matrix.of c, (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse hleft), hc⟩

/-- 选缝、弦坐标与厚核三件数据拼在一起得到曲面的整数基。
交形式的混合块 B 与穿越圈自配对块 T 均任意。 -/
theorem integral_assembly [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix ι ι ℤ} {B : Matrix ι κ ℤ} {C T : Matrix κ κ ℤ}
    {D : κ → Set α} {p m : κ → α}
    (h : Laminar D) (hdet : (modTwo (signed D p m)).det ≠ 0)
    (hc : IsUnit C) (sgn : κ → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hj : IsUnit J.det) (X Ω : Matrix (Index ι κ) (Index ι κ) ℤ)
    (hform : let U := signed D p m * Matrix.diagonal sgn * Cᵀ
             X * Ω * Xᵀ = pairing J B (-Bᵀ) U (-Uᵀ) T) :
    ∃ b : Module.Basis (Index ι κ) ℤ (Index ι κ → ℤ), ∀ i, b i = X.row i := by
  have hu := seam_pairing_unit (laminar_unit_of_modTwo h hdet) hc sgn hs
  apply basis_of_unit
  dsimp only at hform
  apply coordinates_unit X Ω hform hj hu
  rw [Matrix.det_neg, Matrix.det_transpose]
  exact (isUnit_neg_one.pow _).mul hu



/-! ## 两极、割与候选列表 -/

/-- 来自公共基点的侧集若已层状，任意抽取其中的集合或补入单点集都保持层状。
这里不要求抽取不同的集合。 -/
theorem laminar_with_singletons {D : ι → Set α} (h : Laminar D) (F : κ → Set α)
    (hf : ∀ i, (∃ j, F i = D j) ∨ ∃ x, F i = {x}) : Laminar F := by
  intro i j x hi hj
  rcases hf i with ⟨u, hu⟩ | ⟨y, hy⟩
  · rcases hf j with ⟨v, hv⟩ | ⟨z, hz⟩
    · rw [hu] at hi
      rw [hv] at hj
      rw [hu, hv]
      exact h u v x hi hj
    · right
      rw [hz] at hj ⊢
      rw [← Set.mem_singleton_iff.mp hj]
      exact Set.singleton_subset_iff.mpr hi
  · left
    rw [hy] at hi ⊢
    rw [← Set.mem_singleton_iff.mp hi]
    exact Set.singleton_subset_iff.mpr hj

/-- 正负两极有且只有一极落在割的一边。 -/
def splitBy (s : Set α) (x y : α) : Prop :=
  (x ∈ s ∧ y ∉ s) ∨ (x ∉ s ∧ y ∈ s)

def seamCode (s : Set α) (p m : κ → α) : κ → ZMod 2 :=
  fun j => ((bit s (p j) - bit s (m j) : ℤ) : ZMod 2)

theorem code_split (s : Set α) (x y : α) :
    ((bit s x - bit s y : ℤ) : ZMod 2) = if splitBy s x y then 1 else 0 := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [bit, splitBy, hx, hy, ZMod.neg_eq_self_mod_two]

/-- 正极单点的坐标是原缝的单位向量。 -/
theorem singleton_code [DecidableEq κ] {p m : κ → α} (hp : Function.Injective p)
    (hm : ∀ j k, m j ≠ p k) (i j : κ) :
    seamCode {p i} p m j = if i = j then 1 else 0 := by
  simp [seamCode, bit, hm, hp.eq_iff, eq_comm]

/-- 代价至少为一的树边可以直接用分开的原缝作为候选。
它们的坐标和就是割的坐标，允许列表为空。 -/
theorem split_list_sum [Fintype κ] [DecidableEq κ] {p m : κ → α}
    (hp : Function.Injective p) (hm : ∀ j k, m j ≠ p k) (s : Set α) :
    (∑ i ∈ univ.filter (fun i => splitBy s (p i) (m i)), seamCode {p i} p m) =
      seamCode s p m := by
  funext j
  simp only [Finset.sum_apply, singleton_code hp hm]
  unfold seamCode
  rw [code_split]
  simp


/-- 取图上守恒等式的模二投影。x 为整数流，实用时取 ±1、0 的圈。
上游 Graph.Multi.balance 的 φ 取割的整数指标再嵌入有理数即可。 -/
theorem balance_mod_two {E : Type*} [Fintype E] (src dst : E → α)
    (x : E → ℤ) (s : Set α)
    (hb : ∑ a, (x a : ℚ) * ((bit s (src a) : ℚ) - (bit s (dst a) : ℚ)) = 0) :
    ∑ a, (x a : ZMod 2) * seamCode s src dst a = 0 := by
  have hi : ∑ a, x a * (bit s (src a) - bit s (dst a)) = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_zero] using hb
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero, seamCode] using
    congrArg (fun n : ℤ => (n : ZMod 2)) hi

/-- 跨越树边割的唯一一条非弦边是 e。
将割的总流分解成 e 上的流和弦流之和，推出原文的模二交数公式。
只用守恒性，不要求圈没有重边或重复顶点。 -/
theorem tree_cut_incidence {E : Type*} [Fintype E] [Fintype κ]
    (src dst : E → α) (chord : κ → E) (hc : Function.Injective chord)
    (x : E → ℤ) (s : Set α) (e : E) (hne : e ∉ Set.range chord)
    (he : splitBy s (src e) (dst e))
    (hrest : ∀ a, a ≠ e → a ∉ Set.range chord → ¬ splitBy s (src a) (dst a))
    (hb : ∑ a, (x a : ZMod 2) * seamCode s src dst a = 0) :
    ∑ j, (x (chord j) : ZMod 2) * seamCode s (src ∘ chord) (dst ∘ chord) j =
      (x e : ZMod 2) := by
  let t := seamCode s src dst
  have hparts : ∀ a, t a =
      (if e = a then 1 else 0) + ∑ j, if chord j = a then t (chord j) else 0 := by
    intro a
    by_cases ha : a ∈ Set.range chord
    · obtain ⟨j, rfl⟩ := ha
      have hj : e ≠ chord j := fun h => hne ⟨j, h.symm⟩
      simp [hj, hc.eq_iff]
    · have hx : ∀ j, chord j ≠ a := fun j hj => ha ⟨j, hj⟩
      by_cases h : a = e
      · subst a
        simp only [t, seamCode, code_split, he, hx, ↓reduceIte]
        simp
      · simp only [t, seamCode, code_split, hrest a h ha, Ne.symm h,
          hx, ↓reduceIte]
        simp
  have hsum : (x e : ZMod 2) +
      ∑ j, (x (chord j) : ZMod 2) * t (chord j) = 0 := by
    calc
      _ = ∑ a, (x a : ZMod 2) * ((if e = a then 1 else 0) +
            ∑ j, if chord j = a then t (chord j) else 0) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := (univ : Finset E)) (t := (univ : Finset κ))]
        simp [mul_ite]
      _ = ∑ a, (x a : ZMod 2) * t a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← hparts a]
      _ = 0 := hb
  exact (eq_neg_of_add_eq_zero_right hsum).trans (ZMod.neg_eq_self_mod_two _)


/-- 标记的弦给出单位行，标记的树边给出割在弦端点上的坐标。
这里只记号化割的局部几何数据，不把任何圈的配对当作输入。 -/
def MarkCode {E : Type*} [DecidableEq κ] (src dst : E → α) (chord : κ → E)
    (e : E) (d : κ → ZMod 2) : Prop :=
  (∃ j, e = chord j ∧ ∀ k, d k = if j = k then 1 else 0) ∨
  (∃ s : Set α, e ∉ Set.range chord ∧ splitBy s (src e) (dst e) ∧
    (∀ a, a ≠ e → a ∉ Set.range chord → ¬ splitBy s (src a) (dst a)) ∧
    d = seamCode s (src ∘ chord) (dst ∘ chord))

/-- 图消元的标记和守恒律推出模二单位上三角性。
cycle、mark、diag、tri 分别对接 Graph.Certificate 的同名数据或 triangular。
C 来自 chord_unit_of_integral_cycles，D 可以直接取 sumSigned。
标记树边的候选和来自割的几何边界，昂贵树边可用 split_list_sum。
-/
theorem triangular_of_marks {E : Type*} [Fintype E] [Fintype κ] [LinearOrder κ]
    (src dst : E → α) (chord : κ → E) (hc : Function.Injective chord)
    (cycle : κ → E → ℚ) (mark : κ → E)
    (whole : ∀ i a, ∃ z : ℤ, (z : ℚ) = cycle i a)
    (balance : ∀ i (φ : α → ℚ), ∑ a, cycle i a * (φ (src a) - φ (dst a)) = 0)
    (diag : ∀ i, cycle i (mark i) = 1)
    (tri : ∀ i j, i < j → cycle j (mark i) = 0)
    (C : Matrix κ κ ℤ) (hC : ∀ i j, (C i j : ℚ) = cycle i (chord j))
    (D : Matrix κ κ (ZMod 2)) (hD : ∀ j, MarkCode src dst chord (mark j) (D.row j)) :
    (modTwo C * Dᵀ).IsUpperTriangular ∧ ∀ i, (modTwo C * Dᵀ) i i = 1 := by
  choose z hz using whole
  have hzC : ∀ i j, C i j = z i (chord j) := fun i j =>
    Int.cast_injective (α := ℚ) ((hC i j).trans (hz _ _).symm)
  have hpair : ∀ i j, (modTwo C * Dᵀ) i j = (z i (mark j) : ZMod 2) := by
    intro i j
    rw [Matrix.mul_apply]
    change ∑ k, (C i k : ZMod 2) * D.row j k = _
    simp only [hzC]
    rcases hD j with ⟨r, hr, hd⟩ | ⟨s, hne, he, hrest, hd⟩
    · simp only [hr, hd]
      simp [mul_ite]
    · rw [hd]
      apply tree_cut_incidence src dst chord hc _ s _ hne he hrest
      apply balance_mod_two
      simp only [hz]
      exact balance i (fun a => (bit s a : ℚ))
  constructor
  · intro i j hji
    have h0 : z i (mark j) = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [hz, tri j i hji, Int.cast_zero]
    rw [hpair, h0, Int.cast_zero]
  · intro i
    have h1 : z i (mark i) = 1 := by
      apply Int.cast_injective (α := ℚ)
      rw [hz, diag, Int.cast_one]
    rw [hpair, h1, Int.cast_one]


/-! ## 整数换缝

保持厚核和穿越圈的坐标不动，只在缝的块上做行运算。
这一步容许任意换缝矩阵，尚未知道其行独立。 -/

def replaceSeams (ι : Type*) [DecidableEq ι] [DecidableEq κ] (V : Matrix κ κ R) :
    Matrix (Index ι κ) (Index ι κ) R :=
  Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix ι ι R) 0 0 V)
    0 0 (1 : Matrix κ κ R)

theorem replaceSeams_rows [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Y : Matrix (Index ι κ) (Index ι κ) R) (V : Matrix κ κ R) :
    (∀ i, (replaceSeams ι V * Y).row (.inl (.inl i)) = Y.row (.inl (.inl i))) ∧
    (∀ i, (replaceSeams ι V * Y).row (.inl (.inr i)) =
      ∑ j, V i j • Y.row (.inl (.inr j))) ∧
    (∀ i, (replaceSeams ι V * Y).row (.inr i) = Y.row (.inr i)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> funext j <;>
    simp [Matrix.mul_apply, replaceSeams, Fintype.sum_sum_type, Matrix.one_apply,
      Finset.sum_apply, ite_mul]

theorem replaceSeams_form [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix ι ι R} {B : Matrix ι κ R} {U T : Matrix κ κ R}
    (Y Ω : Matrix (Index ι κ) (Index ι κ) R) (V : Matrix κ κ R)
    (hform : Y * Ω * Yᵀ = pairing J B (-Bᵀ) U (-Uᵀ) T) :
    (replaceSeams ι V * Y) * Ω * (replaceSeams ι V * Y)ᵀ =
      pairing J B (-Bᵀ) (V * U) (-(V * U)ᵀ) T := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc _ Y Ω, ← Matrix.mul_assoc _ Yᵀ,
    Matrix.mul_assoc _ (Y * Ω) Yᵀ, hform]
  simp [replaceSeams, pairing, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_mul]

/-! ## 从上游的三角配对直接选择有长度控制的整数基 -/

/-- 一行是同一候选列表的有符号坐标之和，系数取模二。 -/
def sumSigned {γ : κ → Type*} [∀ i, Fintype (γ i)]
    (s : ∀ i, γ i → Set α) (p m : κ → α) : Matrix κ κ (ZMod 2) :=
  Matrix.of fun i => ∑ c, fun j =>
    ((bit (s i c) (p j) - bit (s i c) (m j) : ℤ) : ZMod 2)

/-- 上游图消元确定「穿越圈 × 候选列表总和」的单位上三角配对。
因此模二独立性由三角性导出，无须逐项检验所有选择。
这里 W 可以直接取弦坐标矩阵取模二后的结果。 -/
theorem select_from_triangular [Fintype κ] [LinearOrder κ]
    {γ : κ → Type*} [∀ i, Fintype (γ i)]
    (s : ∀ i, γ i → Set α) (p m : κ → α) (W : Matrix κ κ (ZMod 2))
    (ht : (W * (sumSigned s p m)ᵀ).IsUpperTriangular)
    (hd : ∀ i, (W * (sumSigned s p m)ᵀ) i i = 1) :
    ∃ f : ∀ i, γ i, (modTwo (signed (fun k => s k (f k)) p m)).det ≠ 0 := by
  have hone : (W * (sumSigned s p m)ᵀ).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  rw [Matrix.det_mul, Matrix.det_transpose] at hone
  have hn : (sumSigned s p m).det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hone
    exact zero_ne_one hone
  exact select_rows (fun i c j =>
    ((bit (s i c) (p j) - bit (s i c) (m j) : ℤ) : ZMod 2)) hn

/-- 第 6 节的选择与拼接。上游提供厚核交形式、弦坐标、每行的有限候选、
候选总和的三角配对和几何交数等式。输出同一选择的逐项长度界和整数基。
角块 T 与混合块 B 都不须可逆。 -/
theorem select_integral_assembly [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ]
    {γ : κ → Type*} [∀ i, Fintype (γ i)]
    {J : Matrix ι ι ℤ} {B : Matrix ι κ ℤ} {C T : Matrix κ κ ℤ}
    (s : ∀ i, γ i → Set α) (p m : κ → α)
    (hl : ∀ f : ∀ i, γ i, Laminar (fun i => s i (f i)))
    (ht : (modTwo C * (sumSigned s p m)ᵀ).IsUpperTriangular)
    (hd : ∀ i, (modTwo C * (sumSigned s p m)ᵀ) i i = 1)
    (hc : IsUnit C) (sgn : κ → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hj : IsUnit J.det) (X : (∀ i, γ i) → Matrix (Index ι κ) (Index ι κ) ℤ)
    (Ω : Matrix (Index ι κ) (Index ι κ) ℤ)
    (hform : ∀ f, let U := signed (fun k => s k (f k)) p m * Matrix.diagonal sgn * Cᵀ
                  X f * Ω * (X f)ᵀ = pairing J B (-Bᵀ) U (-Uᵀ) T)
    {δ : Type*} [LE δ] (cost : ∀ i, γ i → δ) (budget : κ → δ)
    (hcost : ∀ i c, cost i c ≤ budget i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index ι κ) ℤ (Index ι κ → ℤ)),
      (∀ i, b i = (X f).row i) ∧ ∀ i, cost i (f i) ≤ budget i := by
  obtain ⟨f, hf⟩ := select_from_triangular s p m (modTwo C) ht hd
  obtain ⟨b, hb⟩ := integral_assembly (hl f) hf hc sgn hs hj (X f) Ω (hform f)
  exact ⟨f, b, hb, fun i => hcost i _⟩


/-- 从图的圈与标记直接选出整基。

输入四组独立来源的数据。
* 图上的整数展开与基本圈、守恒式、图消元输出的三角支撑。
* 按弦、树边两种情形给出的候选列表总和及侧集层状性。
* 原始缝与穿越圈的逐项交数和其余几何交数块，厚核给出非退化整配对。
* 各候选的长度预算。

这里既不假定弦坐标幺模，也不假定候选交矩阵模二非退化。
输出基中的厚核和穿越圈保持原样，只有缝替换成所选的单个代表。
-/
theorem integral_basis_from_graph {E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [LinearOrder κ] {γ : κ → Type*} [∀ i, Fintype (γ i)]
    (src dst : E → α) (chord : κ → E) (hc : Function.Injective chord)
    (flow : (E → ℚ) → Prop) (cycle : κ → E → ℚ) (mark : κ → E)
    (whole : ∀ i a, ∃ z : ℤ, (z : ℚ) = cycle i a)
    (span : ∀ x, flow x → (∀ e, ∃ n : ℤ, (n : ℚ) = x e) →
      ∃ z : κ → ℤ, (∑ i, (z i : ℚ) • cycle i) = x)
    (fundamental : ∀ i, ∃ x, flow x ∧ (∀ e, ∃ n : ℤ, (n : ℚ) = x e) ∧
      ∀ j, x (chord j) = if i = j then 1 else 0)
    (balance : ∀ i (φ : α → ℚ), ∑ a, cycle i a * (φ (src a) - φ (dst a)) = 0)
    (diag : ∀ i, cycle i (mark i) = 1)
    (tri : ∀ i j, i < j → cycle j (mark i) = 0)
    (s : ∀ i, γ i → Set α) (p m : κ → α)
    (hl : ∀ f : ∀ i, γ i, Laminar (fun i => s i (f i)))
    (hmark : ∀ j, MarkCode src dst chord (mark j) ((sumSigned s p m).row j))
    {J : Matrix ι ι ℤ} {B : Matrix ι κ ℤ} {U T : Matrix κ κ ℤ}
    (sgn : κ → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hu : ∀ i j, (U j i : ℚ) = (sgn j : ℚ) * cycle i (chord j))
    (hj : IsUnit J.det) (Y Ω : Matrix (Index ι κ) (Index ι κ) ℤ)
    (hform : Y * Ω * Yᵀ = pairing J B (-Bᵀ) U (-Uᵀ) T)
    {δ : Type*} [LE δ] (cost : ∀ i, γ i → δ) (budget : κ → δ)
    (hcost : ∀ i c, cost i c ≤ budget i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index ι κ) ℤ (Index ι κ → ℤ)),
      (∀ i, b (.inl (.inl i)) = Y.row (.inl (.inl i))) ∧
      (∀ i, b (.inl (.inr i)) =
        ∑ j, (bit (s i (f i)) (p j) - bit (s i (f i)) (m j)) • Y.row (.inl (.inr j))) ∧
      (∀ i, b (.inr i) = Y.row (.inr i)) ∧ ∀ i, cost i (f i) ≤ budget i := by
  obtain ⟨C, hcunit, hC⟩ := chord_unit_of_integral_cycles flow cycle chord
    (fun i j => whole i (chord j)) span fundamental
  obtain ⟨ht, hd⟩ := triangular_of_marks src dst chord hc cycle mark whole balance diag tri C
    hC (sumSigned s p m) hmark
  have hU : U = Matrix.diagonal sgn * Cᵀ := by
    ext j i
    rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    apply Int.cast_injective (α := ℚ)
    rw [hu, Int.cast_mul, hC]
  let V := fun f : ∀ i, γ i => signed (fun k => s k (f k)) p m
  let X := fun f => replaceSeams ι (V f) * Y
  have hx : ∀ f,
      let A := V f * Matrix.diagonal sgn * Cᵀ
      X f * Ω * (X f)ᵀ = pairing J B (-Bᵀ) A (-Aᵀ) T := by
    intro f
    dsimp only
    rw [Matrix.mul_assoc (V f), ← hU]
    exact replaceSeams_form Y Ω (V f) hform
  obtain ⟨f, b, hb, hcst⟩ :=
    select_integral_assembly s p m hl ht hd hcunit sgn hs hj X Ω hx cost budget hcost
  obtain ⟨hb₁, hb₂, hb₃⟩ := replaceSeams_rows Y (V f)
  exact ⟨f, b, fun i => (hb _).trans (hb₁ i), fun i => (hb _).trans (hb₂ i),
    fun i => (hb _).trans (hb₃ i), hcst⟩


/-! ## 回到实际同调模

令 M 为几何部分给出的第一同调模，例如 BKP.Singular.H1 (ZMod 2) X。
只需要给出秩、交数双线性形式和候选在该模中的类。
任取的辅助坐标基在结论中完全消去，也不需要预先给出短基。
-/

section Classes

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- 交数双线性形式在指定类上的矩阵。 -/
def intersections (ω : M →ₗ[R] M →ₗ[R] R) (v : ι → M) : Matrix ι ι R :=
  Matrix.of fun i j => ω (v i) (v j)

/-- 双线性直接给出 Gram 矩阵分解。 -/
theorem intersections_eq [Fintype ι] (b : Module.Basis ι R M)
    (ω : M →ₗ[R] M →ₗ[R] R) (v : ι → M) :
    let X := Matrix.of fun i => b.equivFun (v i)
    X * intersections ω b * Xᵀ = intersections ω v := by
  have hleft : ∀ x y, ω x y = ∑ k, b.repr x k * ω (b k) y := by
    intro x y
    calc
      _ = ω (∑ k, b.repr x k • b k) y := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum, LinearMap.sum_apply]
        simp
  have hright : ∀ x y, ω x y = ∑ k, b.repr y k * ω x (b k) := by
    intro x y
    calc
      _ = ω x (∑ k, b.repr y k • b k) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        simp
  dsimp only
  ext i j
  rw [Matrix.mul_apply]
  change _ = ω (v i) (v j)
  rw [hright]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_apply, mul_comm, Matrix.mul_apply, hleft]
  simp [intersections, Module.Basis.equivFun_apply]

/-- 坐标基还原为原模中的基。 -/
theorem basis_of_coordinates [Fintype ι] (b : Module.Basis ι R M) (v : ι → M)
    (h : ∃ c : Module.Basis ι R (ι → R), ∀ i, c i = b.equivFun (v i)) :
    ∃ c : Module.Basis ι R M, ∀ i, c i = v i := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.map b.equivFun.symm, fun i => ?_⟩
  rw [Module.Basis.map_apply, hc, LinearEquiv.symm_apply_apply]

/-- 将分块编号换成从零起的连续编号，便于和长度乘积的 Fin b 结论配合。 -/
theorem reindex_basis [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n)
    (v : ι → M) (h : ∃ b : Module.Basis ι R M, ∀ i, b i = v i) :
    ∃ b : Module.Basis (Fin n) R M, ∀ i, b i = v ((Fintype.equivFinOfCardEq hn).symm i) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hn), fun i =>
    (Module.Basis.reindex_apply _ _ _).trans (hb _)⟩

end Classes

/-- 第 5 节在实际模二同调中的结论。只要求维数正确及总列表的交数等式。
输出每行各选一项得到的基，及同一批代表的逐项长度控制。 -/
theorem four_block_classes [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [LinearOrder κ] {γ : Index (ι ⊕ σ) κ → Type*} [∀ i, Fintype (γ i)]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    (hr : Module.finrank (ZMod 2) M = Fintype.card (Index (ι ⊕ σ) κ))
    (ω : M →ₗ[ZMod 2] M →ₗ[ZMod 2] ZMod 2) (v : ∀ i, γ i → M)
    {J : Matrix ι ι (ZMod 2)} {B : Matrix (ι ⊕ σ) κ (ZMod 2)}
    {U T : Matrix κ κ (ZMod 2)}
    (hform : intersections ω (fun i => ∑ c, v i c) =
      pairing (Matrix.fromBlocks J 0 0 (1 : Matrix σ σ (ZMod 2))) B Bᵀ U Uᵀ T)
    (hj : J.det ≠ 0) (ht : Uᵀ.IsUpperTriangular) (hd : ∀ i, U i i = 1)
    {δ : Type*} [LE δ] (cost : ∀ i, γ i → δ) (budget : Index (ι ⊕ σ) κ → δ)
    (hcost : ∀ i c, cost i c ≤ budget i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index (ι ⊕ σ) κ) (ZMod 2) M),
      (∀ i, b i = v i (f i)) ∧ ∀ i, cost i (f i) ≤ budget i := by
  let b := (Module.finBasisOfFinrankEq (ZMod 2) M hr).reindex
    (Fintype.equivFin (Index (ι ⊕ σ) κ)).symm
  have he := (intersections_eq b ω (fun i => ∑ c, v i c)).trans hform
  simp only [map_sum] at he
  obtain ⟨f, c, hc⟩ := four_block_choice (fun i a => b.equivFun (v i a))
    (intersections ω b) he hj ht hd
  obtain ⟨u, hu⟩ := basis_of_coordinates b (fun i => v i (f i)) ⟨c, hc⟩
  exact ⟨f, u, hu, fun i => hcost i _⟩


/-- 第 6 节在实际自由整同调模中的结论。图、切割与配对的输入与
integral_basis_from_graph 相同。通过任意辅助坐标选缝，最后把结果运回原模。 -/
theorem integral_classes_from_graph {E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [LinearOrder κ] {γ : κ → Type*} [∀ i, Fintype (γ i)]
    (src dst : E → α) (chord : κ → E) (hc : Function.Injective chord)
    (flow : (E → ℚ) → Prop) (cycle : κ → E → ℚ) (mark : κ → E)
    (whole : ∀ i a, ∃ z : ℤ, (z : ℚ) = cycle i a)
    (span : ∀ x, flow x → (∀ e, ∃ n : ℤ, (n : ℚ) = x e) →
      ∃ z : κ → ℤ, (∑ i, (z i : ℚ) • cycle i) = x)
    (fundamental : ∀ i, ∃ x, flow x ∧ (∀ e, ∃ n : ℤ, (n : ℚ) = x e) ∧
      ∀ j, x (chord j) = if i = j then 1 else 0)
    (balance : ∀ i (φ : α → ℚ), ∑ a, cycle i a * (φ (src a) - φ (dst a)) = 0)
    (diag : ∀ i, cycle i (mark i) = 1)
    (tri : ∀ i j, i < j → cycle j (mark i) = 0)
    (s : ∀ i, γ i → Set α) (p m : κ → α)
    (hl : ∀ f : ∀ i, γ i, Laminar (fun i => s i (f i)))
    (hmark : ∀ j, MarkCode src dst chord (mark j) ((sumSigned s p m).row j))
    {J : Matrix ι ι ℤ} {B : Matrix ι κ ℤ} {U T : Matrix κ κ ℤ}
    (sgn : κ → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hu : ∀ i j, (U j i : ℚ) = (sgn j : ℚ) * cycle i (chord j))
    (hj : IsUnit J.det)
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hr : Module.finrank ℤ M = Fintype.card (Index ι κ))
    (ω : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (v : Index ι κ → M)
    (hform : intersections ω v = pairing J B (-Bᵀ) U (-Uᵀ) T)
    {δ : Type*} [LE δ] (cost : ∀ i, γ i → δ) (budget : κ → δ)
    (hcost : ∀ i c, cost i c ≤ budget i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index ι κ) ℤ M),
      (∀ i, b (.inl (.inl i)) = v (.inl (.inl i))) ∧
      (∀ i, b (.inl (.inr i)) =
        ∑ j, (bit (s i (f i)) (p j) - bit (s i (f i)) (m j)) • v (.inl (.inr j))) ∧
      (∀ i, b (.inr i) = v (.inr i)) ∧ ∀ i, cost i (f i) ≤ budget i := by
  let b := (Module.finBasisOfFinrankEq ℤ M hr).reindex (Fintype.equivFin (Index ι κ)).symm
  let Y := Matrix.of fun i => b.equivFun (v i)
  have he := (intersections_eq b ω v).trans hform
  obtain ⟨f, c, hc₁, hc₂, hc₃, hcst⟩ := integral_basis_from_graph src dst chord hc flow
    cycle mark whole span fundamental balance diag tri s p m hl hmark sgn hs hu hj
    Y (intersections ω b) he cost budget hcost
  have hrow : ∀ i, b.equivFun.symm (Y.row i) = v i := fun i =>
    b.equivFun.symm_apply_apply (v i)
  refine ⟨f, c.map b.equivFun.symm, ?_, ?_, ?_, hcst⟩
  · intro i
    rw [Module.Basis.map_apply, hc₁, hrow]
  · intro i
    rw [Module.Basis.map_apply, hc₂, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul, hrow]
  · intro i
    rw [Module.Basis.map_apply, hc₃, hrow]

/-! ## 论文第 6 节中层状性不能删除的反例 -/

/-- 两极用第二坐标 true、false 分别标识。 -/
def crossingSets : Fin 3 → Set (Fin 3 × Bool) :=
  ![{(0,true), (1,true)}, {(1,true), (2,true)}, {(0,true), (1,false), (2,true)}]

def crossingMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  signed crossingSets (fun j => (j,true)) (fun j => (j,false))

theorem crossingMatrix_entries : crossingMatrix = !![1,1,0; 0,1,1; 1,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [crossingMatrix, bit, crossingSets]

theorem crossingMatrix_det : crossingMatrix.det = 3 := by
  rw [crossingMatrix_entries, Matrix.det_fin_three]
  norm_num

theorem not_laminar_crossingSets : ¬ Laminar crossingSets := by
  intro h
  have ht : Small crossingMatrix.det :=
    laminar_small h (fun j => (j,true)) (fun j => (j,false))
  norm_num [crossingMatrix_det, Small] at ht

theorem odd_not_integral_basis : Odd crossingMatrix.det ∧ ¬ IsUnit crossingMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, crossingMatrix_det, Int.isUnit_iff]
  norm_num
  exact ⟨1, rfl⟩


/-- 同一反例的模二行向量构成基，整数行向量不能成为基。 -/
theorem crossing_basis_obstruction :
    (∃ b : Module.Basis (Fin 3) (ZMod 2) (Fin 3 → ZMod 2),
      ∀ i, b i = (modTwo crossingMatrix).row i) ∧
    ¬ ∃ b : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ), ∀ i, b i = crossingMatrix.row i := by
  constructor
  · apply basis_of_unit
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, modTwo_det_iff_odd]
    exact odd_not_integral_basis.1
  · rintro ⟨b, hb⟩
    apply odd_not_integral_basis.2
    apply Matrix.vecMul_surjective_iff_isUnit.mp
    intro x
    refine ⟨fun i => b.repr x i, ?_⟩
    have h := b.sum_repr x
    simp only [hb] at h
    change (fun i => b.repr x i) ᵥ* crossingMatrix = x
    rw [Matrix.vecMul_eq_sum]
    exact h

end BKP.Lattice
