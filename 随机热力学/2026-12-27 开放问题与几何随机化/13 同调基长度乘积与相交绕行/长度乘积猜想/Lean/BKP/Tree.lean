module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# 第三节：共用排列的分区、树度量和加权周长

标签由 `Fin m` 表示，排列把标签送到它在搜索中的位置。尺度下标从粗到细。
把面积测度留作参数，以便对光滑面和避开有限奇点的可积权函数使用同一结论。

建议从 `tree_from_surface_data` 开始阅读。它是本节的条件定理。
用 `Approximation` 给出单函数的局部分析输入，`Construction` 统一记录所得参数。
- `mean_firstPay`、`pointwise_fee_bound` 处理排列对称性、秩与半开带。
- `frontier_card_le_two`、`levelPerim_le` 在真实拓扑边界上控制细分的重数。
- `unique_ancestor`、`leafDist_eq_path` 把树表示为完整标签历史组成的有限层族。
- `MovingArcs.perimeter_tendsto` 和 `choose_common_offsets` 处理分析极限与 Fubini。
- `Construction.distance`、`Construction.budget_measure` 给出两条主要不等式。

局部的光滑近似、共面积公式、Sard 临界值条件和移动弧坐标仍须另外提供。
没有从光滑曲面的定义证明每个闭包都是带角点的子曲面。
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace BKP.Tree

variable {m : ℕ}

/-- 均匀排列的样本数。 -/
def orderCount (m : ℕ) : ℝ := Fintype.card (Equiv.Perm (Fin m))

theorem orderCount_pos (m : ℕ) : 0 < orderCount m := by
  unfold orderCount
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin m)))

/-- 在候选集合中，标签 `i` 先于其他所有标签。下文仅在 `i ∈ s` 时使用。 -/
def firstIn (s : Finset (Fin m)) (i : Fin m) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ j ∈ s, σ i ≤ σ j

/-- 只计排列中最早出现的候选标签。 -/
def firstPay (s : Finset (Fin m)) (i : Fin m) (w : ℝ)
    (σ : Equiv.Perm (Fin m)) : ℝ :=
  if firstIn s i σ then w else 0

private theorem swap_mem {s : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ s) (hj : j ∈ s) (k : Fin m) (hk : k ∈ s) :
    Equiv.swap i j k ∈ s := by
  by_cases h : k = i
  · simpa [h] using hj
  by_cases h' : k = j
  · simpa [h'] using hi
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

/-- 交换两个候选标签，给出“最先出现”事件之间的保权双射。 -/
theorem firstPay_sum_eq {s : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ s) (hj : j ∈ s) (w : ℝ) :
    (∑ σ, firstPay s i w σ) = ∑ σ, firstPay s j w σ := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
  intro σ
  have h : firstIn s i σ ↔ firstIn s j (σ * Equiv.swap i j) := by
    constructor
    · intro h k hk
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using
        h (Equiv.swap i j k) (swap_mem hi hj k hk)
    · intro h k hk
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_self] using
        h (Equiv.swap i j k) (swap_mem hi hj k hk)
  change firstPay s i w σ = firstPay s j w (σ * Equiv.swap i j)
  simp only [firstPay, h]

/-- 固定排列时，非空集合中恰有一个冠军。 -/
theorem firstPay_total {s : Finset (Fin m)} (hs : s.Nonempty)
    (w : ℝ) (σ : Equiv.Perm (Fin m)) :
    ∑ i ∈ s, firstPay s i w σ = w := by
  obtain ⟨u, hu, hmin⟩ := s.exists_min_image σ hs
  rw [Finset.sum_eq_single_of_mem u hu]
  · exact ite_eq_left (show firstIn s u σ from hmin)
  · intro j hj hne
    exact ite_eq_right (fun h : firstIn s j σ ↦
      hne (σ.injective (le_antisymm (h u hu) (hmin j hj))))

/-- 秩倒数引理。对任意实权给出等式，因而也适用于非负的暴露弧收费。 -/
theorem mean_firstPay {s : Finset (Fin m)} {i : Fin m} (hi : i ∈ s) (w : ℝ) :
    (∑ σ, firstPay s i w σ) / orderCount m = w / s.card := by
  have sc : (0 : ℝ) < s.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
  apply (div_eq_div_iff (orderCount_pos m).ne' sc.ne').mpr
  calc
    (∑ σ, firstPay s i w σ) * (s.card : ℝ)
        = ∑ _j ∈ s, ∑ σ, firstPay s i w σ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ j ∈ s, ∑ σ, firstPay s j w σ :=
      Finset.sum_congr rfl fun _ hj ↦ firstPay_sum_eq hi hj w
    _ = ∑ _σ : Equiv.Perm (Fin m), w := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ ↦ firstPay_total ⟨i, hi⟩ w σ
    _ = w * orderCount m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      rfl

/-- 面上一点处，严格比当前标签近的所有标签。 -/
def closer (f : Fin m → ℝ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ f j < f i

/-- 当前标签也加入候选集合。候选数即从一开始计的秩。 -/
def rivals (f : Fin m → ℝ) (i : Fin m) := insert i (closer f i)

theorem mem_rivals (f : Fin m → ℝ) (i : Fin m) : i ∈ rivals f i := by
  simp [rivals]

theorem card_rivals (f : Fin m → ℝ) (i : Fin m) :
    (rivals f i).card = (closer f i).card + 1 := by
  exact Finset.card_insert_of_notMem (by simp [closer] : i ∉ closer f i)

/-- 暴露弧需先于所有严格更近者。 -/
theorem first_rivals_iff (f : Fin m → ℝ) (i : Fin m) (σ : Equiv.Perm (Fin m)) :
    firstIn (rivals f i) i σ ↔ ∀ j, f j < f i → σ i < σ j := by
  constructor
  · intro h j hj
    have hmem : j ∈ rivals f i := by simp [rivals, closer, hj]
    exact lt_of_le_of_ne (h j hmem) fun he ↦
      (ne_of_lt hj) (congrArg f (σ.injective he).symm)
  · intro h j hj
    rcases Finset.mem_insert.mp hj with hji | hji
    · exact le_of_eq (congrArg σ hji.symm)
    · exact (h j (Finset.mem_filter.mp hji).2).le

/-- 从零起计数的秩函数。 -/
def rankIdx (f : Fin m → ℝ) (i : Fin m) : Fin m :=
  ⟨(closer f i).card, by
    have hu : (rivals f i).card ≤ m := by
      simpa using (Finset.card_le_univ (rivals f i))
    rw [card_rivals] at hu
    exact hu⟩

theorem rankIdx_lt {f : Fin m → ℝ} {i j : Fin m} (h : f i < f j) :
    rankIdx f i < rankIdx f j := by
  have hs : closer f i ⊆ closer f j := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_trans (Finset.mem_filter.mp hk).2 h⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨i, by simp [closer, h], by simp [closer]⟩)

theorem rankIdx_bijective {f : Fin m → ℝ} (hf : Function.Injective f) :
    Function.Bijective (rankIdx f) := by
  have h : Function.Injective (rankIdx f) := by
    intro i j hij
    rcases lt_trichotomy (f i) (f j) with hlt | heq | hgt
    · exact False.elim ((rankIdx_lt hlt).ne hij)
    · exact hf heq
    · exact False.elim ((rankIdx_lt hgt).ne hij.symm)
  exact ⟨h, Finite.surjective_of_injective h⟩

/-- 调和数的实数值，分母依次为一到 `m`。 -/
def H (m : ℕ) : ℝ := ∑ i : Fin m, (1 : ℝ) / ((i.val : ℝ) + 1)

/-- 与 Mathlib 中以有理数定义的调和数兼容。 -/
theorem H_eq_harmonic (m : ℕ) : H m = (harmonic m : ℝ) := by
  unfold H harmonic
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1))]
  simp [one_div]

theorem H_pos (hm : 0 < m) : 0 < H m := by
  unfold H
  apply Finset.sum_pos
  · intro i _
    positivity
  · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- 一点上标签值互异时，按秩求和恰给调和数。 -/
theorem sum_reciprocal_ranks {f : Fin m → ℝ} (hf : Function.Injective f) :
    ∑ i, (1 : ℝ) / (rivals f i).card = H m := by
  unfold H
  apply Fintype.sum_bijective (rankIdx f) (rankIdx_bijective hf)
  intro i
  simp [rankIdx, card_rivals]


/-! ## 半开频带和逐点周长收费 -/

/-- 二进半径。 -/
def radius (R : ℝ) (j : ℕ) : ℝ := R / 2 ^ j

@[simp] theorem radius_zero (R : ℝ) : radius R 0 = R := by simp [radius]

theorem radius_pos {R : ℝ} (hR : 0 < R) (j : ℕ) : 0 < radius R j := by
  unfold radius
  positivity

theorem twice_radius_succ (R : ℝ) (j : ℕ) : 2 * radius R (j + 1) = radius R j := by
  unfold radius
  rw [pow_succ]
  ring

theorem radius_antitone {R : ℝ} (hR : 0 < R) : Antitone (radius R) := by
  apply antitone_nat_of_succ_le
  intro j
  linarith [twice_radius_succ R j, radius_pos hR (j + 1)]

/-- 在共面积公式中用左闭右开区间，避免端点重复计费。 -/
def inBand (R : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  radius R j ≤ x ∧ x < 2 * radius R j

theorem band_unique {R x : ℝ} (hR : 0 < R) {i j : ℕ}
    (hi : inBand R i x) (hj : inBand R j x) : i = j := by
  have h : ∀ {a b : ℕ}, inBand R a x → inBand R b x → a < b → False := by
    intro a b ha hb hab
    have hl := radius_antitone hR (show a + 1 ≤ b from hab)
    linarith [ha.1, hb.2, twice_radius_succ R a]
  exact le_antisymm (le_of_not_gt (h hj hi)) (le_of_not_gt (h hi hj))

theorem sum_band_le {R w : ℝ} (hR : 0 < R) (hw : 0 ≤ w)
    (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range n, if inBand R j x then w else 0) ≤ w := by
  by_cases h : ∃ i ∈ Finset.range n, inBand R i x
  · obtain ⟨i, hi, hix⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hix]
    · intro j _ hji
      exact ite_eq_right (fun hx ↦ hji (band_unique hR hx hix))
  · have hz : ∀ i ∈ Finset.range n, ¬ inBand R i x :=
      fun i hi hx ↦ h ⟨i, hi, hx⟩
    rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (hz i hi))]
    exact hw

/-- 单点、单尺度、单标签收费。因子二为界面的两侧。
`f` 为近似距离向量，`g` 为各梯度的长度。 -/
def fee (R : ℝ) (j : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (f g : Fin m → ℝ) (w : ℝ) : ℝ :=
  if inBand R j (f i) then firstPay (rivals f i) i (2 * w * g i) σ else 0

theorem fee_mean (R : ℝ) (j : ℕ) (i : Fin m) (f g : Fin m → ℝ) (w : ℝ) :
    (∑ σ, fee R j σ i f g w) / orderCount m =
      if inBand R j (f i) then (2 * w * g i) / (rivals f i).card else 0 := by
  by_cases h : inBand R j (f i)
  · simp only [fee, ite_eq_left h]
    exact mean_firstPay (mem_rivals f i) (2 * w * g i)
  · simp [fee, h]

theorem fee_sum_one_label {R w : ℝ} (hR : 0 < R) (hw : 0 ≤ w)
    (n : ℕ) (i : Fin m) (f g : Fin m → ℝ) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 3 / 2) :
    (∑ j ∈ Finset.range n, (∑ σ, fee R j σ i f g w) / orderCount m) ≤
      3 * w * ((1 : ℝ) / (rivals f i).card) := by
  simp_rw [fee_mean]
  have hgi := (hg i).1
  refine (sum_band_le (w := (2 * w * g i) / (rivals f i).card) hR
    (by positivity) n (f i)).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by nlinarith [(hg i).2]) (by positivity)

/-- 同一个近似距离向量用于所有层，故总收费不含层数。 -/
theorem pointwise_fee_bound {R w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (n : ℕ)
    {f g : Fin m → ℝ} (hf : Function.Injective f)
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 3 / 2) :
    (∑ j ∈ Finset.range n, ∑ σ, ∑ i, fee R j σ i f g w) / orderCount m ≤
      (3 * H m) * w := by
  calc
    _ = ∑ i, ∑ j ∈ Finset.range n, (∑ σ, fee R j σ i f g w) / orderCount m := by
      simp only [Finset.sum_div]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ ≤ ∑ i, 3 * w * ((1 : ℝ) / (rivals f i).card) :=
      Finset.sum_le_sum fun i _ ↦ fee_sum_one_label hR hw n i f g hg
    _ = _ := by
      rw [← Finset.mul_sum, sum_reciprocal_ranks hf]
      ring

/-! ## 共细分时周长的搬运 -/

/-- 细分尺度 `j` 上只能出现不细于 `j` 的旧界面。
在归纳中保留尚待后续尺度支付的尾项，以精确得到因子二。 -/
theorem refine_with_tail (R : ℝ) (hR : 0 < R) (B C : ℕ → ℝ) (n : ℕ)
    (hC : ∀ j < n, C j ≤ ∑ i ∈ Finset.range (j + 1), B i) :
    (∑ j ∈ Finset.range n, radius R j * C j) +
      2 * radius R n * (∑ i ∈ Finset.range n, B i) ≤
      2 * (∑ j ∈ Finset.range n, radius R j * B j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj ↦ hC j (Nat.lt_succ_of_lt hj))
    have sub := mul_le_mul_of_nonneg_left (hC n (Nat.lt_succ_self n)) (radius_pos hR n).le
    rw [Finset.sum_range_succ] at sub
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      twice_radius_succ]
    linarith only [prev, sub]

/-- 每条进入子单元的边长为 `4 R_j`，几何级数最多再带来因子二。 -/
theorem refined_cost_le {R : ℝ} (hR : 0 < R) {B C : ℕ → ℝ} {n : ℕ}
    (hB : ∀ j < n, 0 ≤ B j)
    (hC : ∀ j < n, C j ≤ ∑ i ∈ Finset.range (j + 1), B i) :
    (∑ j ∈ Finset.range n, 4 * radius R j * C j) ≤
      8 * (∑ j ∈ Finset.range n, radius R j * B j) := by
  have tail : 0 ≤ 2 * radius R n * (∑ i ∈ Finset.range n, B i) :=
    mul_nonneg (by have := radius_pos hR n; positivity)
      (Finset.sum_nonneg fun i hi ↦ hB i (Finset.mem_range.mp hi))
  simp_rw [mul_assoc (4 : ℝ)]
  rw [← Finset.mul_sum]
  linarith only [refine_with_tail R hR B C n hC, tail]


/-! ## 面积积分与同一组参数的选取 -/

/-- `t` 在闭区间 [1,2] 上的均匀分布，区间长度为一。 -/
def shiftLaw : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)

instance : IsProbabilityMeasure shiftLaw := by
  refine ⟨?_⟩
  rw [shiftLaw, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem shiftLaw_mem : ∀ᵐ t ∂shiftLaw, t ∈ Set.Icc (1 : ℝ) 2 :=
  ae_restrict_mem measurableSet_Icc

section Surface

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- 面积端数据。`g i` 指第 `i` 个近似距离的梯度范数。
只要求权可积，允许其在零测集附近无界。不要求每处标签都无并列。 -/
structure AreaData (μ : Measure X) (m : ℕ) where
  f : Fin m → X → ℝ
  g : Fin m → X → ℝ
  w : X → ℝ
  f_meas : ∀ i, Measurable (f i)
  g_meas : ∀ i, Measurable (g i)
  w_int : Integrable w μ
  w_nonneg : ∀ᵐ x ∂μ, 0 ≤ w x
  grad_le : ∀ᵐ x ∂μ, ∀ i, 0 ≤ g i x ∧ g i x ≤ 3 / 2
  distinct : ∀ᵐ x ∂μ, Function.Injective (fun i ↦ f i x)

namespace AreaData

variable (D : AreaData μ m)

/-- 面积侧某层某标签在给定排列下的积分密度。 -/
def density (R : ℝ) (j : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) (x : X) : ℝ :=
  fee R j σ i (fun k ↦ D.f k x) (fun k ↦ D.g k x) (D.w x)

theorem density_integrable (R : ℝ) (j : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    Integrable (D.density R j σ i) μ := by
  let A := {x : X | inBand R j (D.f i x) ∧ firstIn (rivals (fun k ↦ D.f k x) i) i σ}
  have hA : MeasurableSet A := by
    simp only [A, inBand, first_rivals_iff, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.inter (measurableSet_le measurable_const (D.f_meas i))
      (measurableSet_lt (D.f_meas i) measurable_const)).inter ?_
    apply MeasurableSet.iInter
    intro k
    by_cases h : σ i < σ k
    · simp [h]
    · simp only [h, imp_false, not_lt]
      exact measurableSet_le (D.f_meas i) (D.f_meas k)
  have hg : ∀ᵐ x ∂μ, ‖D.g i x‖ ≤ (3 : ℝ) / 2 := by
    filter_upwards [D.grad_le] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
    exact (hx i).2
  have hi := ((D.w_int.const_mul (2 : ℝ)).mul_bdd
    (D.g_meas i).aestronglyMeasurable hg).indicator hA
  have he : D.density R j σ i = A.indicator (fun x ↦ 2 * D.w x * D.g i x) := by
    funext x
    by_cases hb : inBand R j (D.f i x)
    · simp [density, fee, A, hb, firstPay, Set.indicator]
    · simp [density, fee, A, hb, Set.indicator]
  rw [he]
  exact hi


/-- 逐点估计经过积分。先保留排列总和，两边都含样本数。 -/
theorem integrated_fee {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ σ, ∑ i, ∫ x, D.density R j σ i x ∂μ) ≤
      (3 * H m) * (∫ x, D.w x ∂μ) * orderCount m := by
  have hi : ∀ j σ, Integrable (fun x ↦ ∑ i, D.density R j σ i x) μ :=
    fun j σ ↦ integrable_finsetSum _ (fun i _ ↦ D.density_integrable R j σ i)
  have hj : ∀ j, Integrable (fun x ↦ ∑ σ, ∑ i, D.density R j σ i x) μ :=
    fun j ↦ integrable_finsetSum _ (fun σ _ ↦ hi j σ)
  calc
    _ = ∫ x, ∑ j ∈ Finset.range n, ∑ σ, ∑ i, D.density R j σ i x ∂μ := by
      rw [integral_finsetSum _ (fun j _ ↦ hj j)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [integral_finsetSum _ (fun σ _ ↦ hi j σ)]
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [integral_finsetSum _ (fun i _ ↦ D.density_integrable R j σ i)]
    _ ≤ ∫ x, 3 * H m * D.w x * orderCount m ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun j _ ↦ hj j))
        ((D.w_int.const_mul (3 * H m)).mul_const (orderCount m))
      filter_upwards [D.w_nonneg, D.distinct, D.grad_le] with x hw hf hg
      exact (div_le_iff₀ (orderCount_pos m)).mp (pointwise_fee_bound hR hw n hf hg)
    _ = _ := by rw [integral_mul_const, integral_const_mul]

/-- 分层共面积公式的接口。`L j σ i t` 是当前阈值上、先于全部
更小值的弧的双侧带权长度。`B` 是原始分区的总带权周长。
此处只需逐排列、逐层、逐标签的共面积估计。排列平均与尺度和在下文推出。 -/
theorem raw_perimeter_bound {R : ℝ} (hR : 0 < R) (n : ℕ)
    (B : ℕ → Equiv.Perm (Fin m) → ℝ → ℝ)
    (L : ℕ → Equiv.Perm (Fin m) → Fin m → ℝ → ℝ)
    (hB : ∀ j < n, ∀ σ, Integrable (B j σ) shiftLaw)
    (hL : ∀ j < n, ∀ σ i, Integrable (L j σ i) shiftLaw)
    (hexposed : ∀ j < n, ∀ σ, ∀ᵐ t ∂shiftLaw, B j σ t ≤ ∑ i, L j σ i t)
    (hcoarea : ∀ j < n, ∀ σ i,
      radius R j * (∫ t, L j σ i t ∂shiftLaw) ≤ ∫ x, D.density R j σ i x ∂μ) :
    (∑ σ, ∫ t, ∑ j ∈ Finset.range n, radius R j * B j σ t ∂shiftLaw) / orderCount m ≤
      3 * H m * (∫ x, D.w x ∂μ) := by
  apply (div_le_iff₀ (orderCount_pos m)).mpr
  refine le_trans ?_ (D.integrated_fee hR n)
  rw [Finset.sum_comm (s := Finset.range n)]
  apply Finset.sum_le_sum
  intro σ _
  rw [integral_finsetSum _ (fun j hj ↦ (hB j (Finset.mem_range.mp hj) σ).const_mul (radius R j))]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [integral_const_mul]
  have leL := integral_mono_ae (hB j hj' σ)
    (integrable_finsetSum _ (fun i _ ↦ hL j hj' σ i)) (hexposed j hj' σ)
  rw [integral_finsetSum _ (fun i _ ↦ hL j hj' σ i)] at leL
  refine (mul_le_mul_of_nonneg_left leL (radius_pos hR j).le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hcoarea j hj' σ i

end AreaData
end Surface


/-- 先选一个排列，再选一个共用的阈值参数。可同时避开任意给定的零测坏集。
`Regular` 可记录避开禁点、横截、无三交等条件。 -/
theorem select_regular {n : ℕ} {R T : ℝ}
    (B : ℕ → Equiv.Perm (Fin m) → ℝ → ℝ)
    (Regular : Equiv.Perm (Fin m) → ℝ → Prop)
    (hB : ∀ j < n, ∀ σ, Integrable (B j σ) shiftLaw)
    (hgood : ∀ σ, ∀ᵐ t ∂shiftLaw, Regular σ t)
    (hb : (∑ σ, ∫ t, ∑ j ∈ Finset.range n, radius R j * B j σ t ∂shiftLaw) /
        orderCount m ≤ T) :
    ∃ σ t, t ∈ Set.Icc (1 : ℝ) 2 ∧ Regular σ t ∧
      ∑ j ∈ Finset.range n, radius R j * B j σ t ≤ T := by
  have hsum : (∑ σ, ∫ t, ∑ j ∈ Finset.range n, radius R j * B j σ t ∂shiftLaw)
      ≤ ∑ _σ : Equiv.Perm (Fin m), T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ (orderCount_pos m)).mp hb
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  have hg : ∀ᵐ t ∂shiftLaw, t ∈ Set.Icc (1 : ℝ) 2 ∧ Regular σ t :=
    shiftLaw_mem.and (hgood σ)
  have hi : Integrable (fun t ↦ ∑ j ∈ Finset.range n, radius R j * B j σ t) shiftLaw :=
    integrable_finsetSum _ fun j hj ↦
      (hB j (Finset.mem_range.mp hj) σ).const_mul (radius R j)
  obtain ⟨t, ht, hest⟩ := exists_notMem_null_le_integral hi (ae_iff.mp hg)
  have h := not_not.mp (show ¬¬ (t ∈ Set.Icc (1 : ℝ) 2 ∧ Regular σ t) from ht)
  exact ⟨σ, t, h.1, h.2, hest.trans hσ⟩


/-! ## 终端的严格标号与首次分离 -/

section Label

variable {X : Type*}

/-- 某个被标号开单元的严格比较式。初始裕量为零，向内收缩时才取正值。 -/
def labelCell (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m)) (u δ : ℝ) (i : Fin m) :
    Set X :=
  {x | f i x + δ < u ∧ ∀ k, σ k < σ i → u + δ < f k x}

/-- 有标号的点处，选出排列中最先覆盖它的标签。
此处只在有限终端集上要求严格比较。 -/
theorem exists_label (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m)) (u : ℝ)
    (x : X) (hcov : ∃ i, f i x < u) (havoid : ∀ i, f i x ≠ u) :
    ∃ i, x ∈ labelCell f σ u 0 i := by
  let s := Finset.univ.filter (fun i ↦ f i x < u)
  obtain ⟨i, hi⟩ := hcov
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image σ ⟨i, hmem⟩
  refine ⟨j, ?_, ?_⟩
  · simpa only [add_zero] using (Finset.mem_filter.mp hj).2
  · intro k hk
    rw [add_zero]
    exact lt_of_le_of_ne (le_of_not_gt fun h ↦
      (not_le.mpr hk) (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)))
      (havoid k).symm

theorem label_unique {f : Fin m → X → ℝ} {σ : Equiv.Perm (Fin m)} {u δ : ℝ}
    (hδ : 0 ≤ δ) {x : X} {i j : Fin m}
    (hi : x ∈ labelCell f σ u δ i) (hj : x ∈ labelCell f σ u δ j) : i = j := by
  rcases lt_trichotomy (σ i) (σ j) with h | h | h
  · linarith [hi.1, hj.2 i h]
  · exact σ.injective h
  · linarith [hj.1, hi.2 j h]

end Label

/-- 两终端在粗至细的历史中，到第 `j` 层仍同属一个节点。 -/
def sameNode (a : ℕ → Fin m → Fin m) (j : ℕ) (i k : Fin m) : Prop :=
  ∀ h ≤ j, a h i = a h k

/-- 从根到一个终端的路径每层恰用一条边。两路径共同前缀抵消以后，
每个分离的层各有两条不同的边，长度各为四倍半径。 -/
def leafDist (R : ℝ) (J : ℕ) (a : ℕ → Fin m → Fin m) (i k : Fin m) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), if sameNode a j i k then 0 else 8 * radius R j

theorem branch_lower {R : ℝ} (hR : 0 < R) {J j : ℕ} (hj : j ≤ J)
    {a : ℕ → Fin m → Fin m} {i k : Fin m} (hd : a j i ≠ a j k) :
    8 * radius R j ≤ leafDist R J a i k := by
  have hn : ¬ sameNode a j i k := fun h ↦ hd (h j le_rfl)
  unfold leafDist
  have hm : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦
    if sameNode a u i k then 0 else 8 * radius R u) ?_ hm)
  · simp [hn]
  · intro u _
    have := radius_pos hR u
    split <;> positivity


section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- 只保留原稿距离假设在终端集上的部分。`J` 表示最细层的下标。 -/
structure Terminals (X : Type*) [PseudoMetricSpace X] (m : ℕ) where
  p : Fin m → X
  f : Fin m → X → ℝ
  R : ℝ
  J : ℕ
  positive : 0 < R
  coarse : ∀ i k, 2 * dist (p i) (p k) < R
  fine : ∀ i k, i ≠ k → 10 * radius R J < dist (p i) (p k)
  lower : ∀ i x, dist (p i) x < f i x
  upper : ∀ i x, f i x < dist (p i) x + radius R J / 10

namespace Terminals

variable (D : Terminals X m) {σ : Equiv.Perm (Fin m)} {t : ℝ}

/-- 终端不落在阈值线上。 -/
def Avoids (t : ℝ) : Prop :=
  ∀ j ≤ D.J, ∀ i k, D.f k (D.p i) ≠ t * radius D.R j

/-- 每一层都以相同的排列和相同的 `t` 选定终端标签。 -/
def Labels (σ : Equiv.Perm (Fin m)) (t : ℝ) (a : ℕ → Fin m → Fin m) : Prop :=
  ∀ j ≤ D.J, ∀ i, D.p i ∈ labelCell D.f σ (t * radius D.R j) 0 (a j i)

theorem labels_exist (σ : Equiv.Perm (Fin m)) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (ha : D.Avoids t) :
    ∃ a, D.Labels σ t a := by
  have h : ∀ j (i : Fin m), ∃ k, j ≤ D.J →
      D.p i ∈ labelCell D.f σ (t * radius D.R j) 0 k := by
    intro j i
    by_cases hj : j ≤ D.J
    · have hcov : D.f i (D.p i) < t * radius D.R j := by
        have hu := D.upper i (D.p i)
        rw [dist_self] at hu
        have hp := radius_pos D.positive j
        have hl := mul_le_mul_of_nonneg_right ht.1 hp.le
        linarith [radius_antitone D.positive hj]
      obtain ⟨k, hk⟩ := exists_label D.f σ _ (D.p i) ⟨i, hcov⟩ (ha j hj i)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨i, fun hh ↦ False.elim (hj hh)⟩
  choose a h using h
  exact ⟨a, fun j hj i ↦ h j i hj⟩

variable {a : ℕ → Fin m → Fin m}

theorem common_top (ht : t ∈ Set.Icc (1 : ℝ) 2) (ha : D.Labels σ t a) (i k : Fin m) :
    a 0 i = a 0 k := by
  have all : ∀ j v, D.f j (D.p v) < t * radius D.R 0 := by
    intro j v
    have hr := radius_antitone D.positive (Nat.zero_le D.J)
    rw [radius_zero] at hr ⊢
    have htr := mul_le_mul_of_nonneg_right ht.1 D.positive.le
    linarith [D.upper j (D.p v), D.coarse j v, D.positive]
  rcases lt_trichotomy (σ (a 0 i)) (σ (a 0 k)) with h | h | h
  · linarith [all (a 0 i) k, (ha 0 (Nat.zero_le _) k).2 _ h]
  · exact σ.injective h
  · linarith [all (a 0 k) i, (ha 0 (Nat.zero_le _) i).2 _ h]

/-- 同层共用标签的两点距离小于四倍半径，包括不连通单元中的点对。 -/
theorem label_diameter (ht : t ∈ Set.Icc (1 : ℝ) 2) (ha : D.Labels σ t a)
    {j : ℕ} (hj : j ≤ D.J) {i k : Fin m} (he : a j i = a j k) :
    dist (D.p i) (D.p k) < 4 * radius D.R j := by
  have hi := (ha j hj i).1
  rw [he] at hi
  have htr := mul_le_mul_of_nonneg_right ht.2 (radius_pos D.positive j).le
  have htri := dist_triangle (D.p i) (D.p (a j k)) (D.p k)
  rw [dist_comm (D.p i) (D.p (a j k))] at htri
  linarith [D.lower (a j k) (D.p i), D.lower (a j k) (D.p k), (ha j hj k).1]

theorem fine_injective (ht : t ∈ Set.Icc (1 : ℝ) 2) (ha : D.Labels σ t a) :
    Function.Injective (a D.J) := by
  intro i k h
  by_contra hn
  linarith [D.label_diameter ht ha le_rfl h, D.fine i k hn, radius_pos D.positive D.J]

/-- 取第一次分离。父节点的直径界由两条新边完全支付。 -/
theorem dominates (ht : t ∈ Set.Icc (1 : ℝ) 2) (ha : D.Labels σ t a)
    (i k : Fin m) : dist (D.p i) (D.p k) ≤ leafDist D.R D.J a i k := by
  by_cases he : i = k
  · subst k
    simp [leafDist, sameNode]
  have hex : ∃ j, a j i ≠ a j k :=
    ⟨D.J, (D.fine_injective ht ha).ne he⟩
  have hj : Nat.find hex ≤ D.J := Nat.find_min' hex ((D.fine_injective ht ha).ne he)
  have hsplit := Nat.find_spec hex
  have hlo := branch_lower D.positive hj hsplit
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at hsplit
    exact False.elim (hsplit (D.common_top ht ha i k))
  | succ j =>
    have hprev : j < Nat.find hex := by omega
    have hsame : a j i = a j k := not_not.mp (Nat.find_min hex hprev)
    have hdiam := D.label_diameter ht ha (by omega) hsame
    rw [hfind] at hlo
    linarith [twice_radius_succ D.R j]

end Terminals
end Metric


/-! ## 有限根树的具体节点、父边与距离 -/

/-- 节点用完整标号历史所包含的终端集表示。不同层保留各自的节点。 -/
def cluster (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun k ↦ sameNode a j i k)

/-- 同层只保留有终端的节点，同一终端集只出现一次。 -/
def nodes (a : ℕ → Fin m → Fin m) (j : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.image (cluster a j)

section Node

variable {a : ℕ → Fin m → Fin m} {i k : Fin m} {j h J : ℕ}

@[simp] theorem mem_cluster : k ∈ cluster a j i ↔ sameNode a j i k := by
  simp [cluster]

@[simp] theorem self_mem_cluster (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :
    i ∈ cluster a j i := by
  simp [sameNode]

@[simp] theorem cluster_mem_nodes (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :
    cluster a j i ∈ nodes a j :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem cluster_eq_iff : cluster a j i = cluster a j k ↔ sameNode a j i k := by
  constructor
  · intro he
    exact mem_cluster.mp (he.symm ▸ self_mem_cluster a j k)
  · intro he
    ext v
    simp only [mem_cluster, sameNode]
    exact ⟨fun hv l hl ↦ (he l hl).symm.trans (hv l hl),
      fun hv l hl ↦ (he l hl).trans (hv l hl)⟩

theorem node_mem_iff {C : Finset (Fin m)} (hc : C ∈ nodes a j) :
    i ∈ C ↔ C = cluster a j i := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
  rw [mem_cluster, cluster_eq_iff]

theorem cluster_nested (a : ℕ → Fin m → Fin m) (i : Fin m) (hh : h ≤ j) :
    cluster a j i ⊆ cluster a h i := by
  intro k hk
  exact mem_cluster.mpr fun l hl ↦ mem_cluster.mp hk l (hl.trans hh)

/-- 每个细节点在任意给定的较粗层恰有一个祖先，特别地父边唯一。
第零层各节点的父节点是另设的根。 -/
theorem unique_ancestor {C : Finset (Fin m)} (hc : C ∈ nodes a j) (hh : h ≤ j) :
    ∃! P, P ∈ nodes a h ∧ C ⊆ P := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨cluster a h i, ⟨cluster_mem_nodes .., cluster_nested a i hh⟩,
    fun P hp ↦ (node_mem_iff hp.1).mp (hp.2 (self_mem_cluster a j i))⟩

theorem has_child {C : Finset (Fin m)} (hc : C ∈ nodes a j) :
    ∃ D ∈ nodes a (j + 1), D ⊆ C := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨cluster a (j + 1) i, cluster_mem_nodes .., cluster_nested a i (Nat.le_succ _)⟩

theorem singleton_leaf (hf : Function.Injective (a J)) (i : Fin m) :
    cluster a J i = {i} := by
  ext k
  rw [Finset.mem_singleton, mem_cluster]
  exact ⟨fun h ↦ hf (h J le_rfl).symm, fun he ↦ by subst k; exact fun _ _ ↦ rfl⟩

/-- 到两个终端的根路径，恰有一条使用该边。 -/
def edgeLengthOnPath (R : ℝ) (j : ℕ) (i k : Fin m) (C : Finset (Fin m)) : ℝ :=
  if (i ∈ C ∧ k ∉ C) ∨ (k ∈ C ∧ i ∉ C) then 4 * radius R j else 0

theorem sum_path_level (a : ℕ → Fin m → Fin m) (R : ℝ) (j : ℕ) (i k : Fin m) :
    (∑ C ∈ nodes a j, edgeLengthOnPath R j i k C) =
      if sameNode a j i k then 0 else 8 * radius R j := by
  by_cases h : sameNode a j i k
  · rw [ite_eq_left h]
    apply Finset.sum_eq_zero
    intro C hc
    simp only [edgeLengthOnPath, node_mem_iff (i := i) hc, node_mem_iff (i := k) hc,
      cluster_eq_iff.mpr h]
    simp
  · rw [ite_eq_right h]
    have hn := mt cluster_eq_iff.mp h
    calc
      _ = ∑ C ∈ nodes a j,
          ((if C = cluster a j i then 4 * radius R j else 0) +
           (if C = cluster a j k then 4 * radius R j else 0)) := by
            apply Finset.sum_congr rfl
            intro C hc
            simp only [edgeLengthOnPath, node_mem_iff (i := i) hc, node_mem_iff (i := k) hc]
            by_cases hi : C = cluster a j i
            · simp [hi, hn]
            · simp [hi]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
        ring

/-- 用各层实际父边的分割和计算的距离等于 `leafDist`。 -/
theorem leafDist_eq_path (a : ℕ → Fin m → Fin m) (R : ℝ) (J : ℕ) (i k : Fin m) :
    leafDist R J a i k =
      ∑ j ∈ Finset.range (J + 1), ∑ C ∈ nodes a j, edgeLengthOnPath R j i k C := by
  simp_rw [sum_path_level]
  rfl

end Node


/-! ## 阈值避开有限禁点，向内平移后保持终端与闭包的相对位置 -/

open Filter
open scoped Topology

/-- 对固定实数，参数命中指定数值是零测事件。 -/
theorem shift_ne (c : ℝ) : ∀ᵐ t ∂shiftLaw, t ≠ c := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
    rw [ae_iff]
    simp
  exact ae_restrict_of_ae h

/-- 任意固定的有限禁点集同时避开各层曲线。此结论甚至适用全部可数层。 -/
theorem shift_avoids {X : Type*} (f : Fin m → X → ℝ) (F : Finset X)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ t ∂shiftLaw, ∀ j i, ∀ x ∈ F, f i x ≠ t * radius R j := by
  refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ ?_
  rw [Filter.eventually_all_finset]
  intro x _
  filter_upwards [shift_ne (f i x / radius R j)] with t ht
  exact fun he ↦ ht ((eq_div_iff (radius_pos hR j).ne').mpr he.symm)

theorem Terminals.avoids_ae {X : Type*} [PseudoMetricSpace X] (D : Terminals X m) :
    ∀ᵐ t ∂shiftLaw, D.Avoids t := by
  filter_upwards [shift_avoids D.f (Finset.univ.image D.p) D.positive] with t ht
  exact fun j _ i k ↦ ht j k (D.p i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- 历史相同的所有点构成一个开集。即使不连通，也不拆为几个节点。
深度为 `j+1`，包括继承的比较式都同时收紧 `(j+1)δ`。 -/
def region {X : Type*} (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) (δ : ℝ) : Set X :=
  ⋂ h ∈ Finset.range (j + 1),
    labelCell f σ (t * radius R h) (((j : ℝ) + 1) * δ) (a h i)

section Region

variable {X : Type*} {f : Fin m → X → ℝ} {σ : Equiv.Perm (Fin m)} {u R t δ ε : ℝ}
  {a : ℕ → Fin m → Fin m} {h j : ℕ} {x : X} {i k : Fin m}

theorem mem_region :
    x ∈ region f σ R t a j i δ ↔
      ∀ h ≤ j, x ∈ labelCell f σ (t * radius R h) (((j : ℝ) + 1) * δ) (a h i) := by
  simp [region]

theorem region_eq (he : sameNode a j i k) :
    region f σ R t a j i δ = region f σ R t a j k δ := by
  ext x
  rw [mem_region, mem_region]
  constructor
  · intro hx l hl
    rw [← he l hl]
    exact hx l hl
  · intro hx l hl
    rw [he l hl]
    exact hx l hl

theorem region_mono (hle : δ ≤ ε) :
    region f σ R t a j i ε ⊆ region f σ R t a j i δ := by
  intro x hx
  apply mem_region.mpr
  intro l hl
  obtain ⟨h₁, h₂⟩ := mem_region.mp hx l hl
  have hu := mul_le_mul_of_nonneg_left hle (show 0 ≤ (j : ℝ) + 1 by positivity)
  exact ⟨by linarith, fun k hk ↦ by linarith [h₂ k hk]⟩

variable [TopologicalSpace X]

theorem labelCell_open (hc : ∀ i, Continuous (f i)) :
    IsOpen (labelCell f σ u δ i) := by
  simp only [labelCell, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_lt ((hc i).add continuous_const) continuous_const).inter ?_
  apply isOpen_iInter_of_finite
  intro k
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_lt continuous_const (hc k)

theorem region_open (hc : ∀ i, Continuous (f i)) :
    IsOpen (region f σ R t a j i δ) := by
  exact isOpen_biInter_finset fun _ _ ↦ labelCell_open hc

theorem labelCell_closure_subset (hc : ∀ i, Continuous (f i)) (hlt : δ < ε) :
    closure (labelCell f σ u ε i) ⊆ labelCell f σ u δ i := by
  intro x hx
  have h₁ : f i x + ε ≤ u :=
    closure_minimal (s := labelCell f σ u ε i) (t := {y | f i y + ε ≤ u}) (fun _ hy ↦ hy.1.le)
      (isClosed_le ((hc i).add continuous_const) continuous_const) hx
  refine ⟨by linarith, ?_⟩
  intro k hk
  have h₂ : u + ε ≤ f k x :=
    closure_minimal (s := labelCell f σ u ε i) (t := {y | u + ε ≤ f k y}) (fun _ hy ↦ (hy.2 k hk).le)
      (isClosed_le continuous_const (hc k)) hx
  linarith


/-- 后代闭包严格位于祖先开集内。 -/
theorem descendant_closure (hc : ∀ i, Continuous (f i)) (hd : 0 < δ)
    (hh : h < j) (he : sameNode a h i k) :
    closure (region f σ R t a j i δ) ⊆ region f σ R t a h k δ := by
  rw [← region_eq he]
  intro x hx
  have hu : ((h : ℝ) + 1) * δ < ((j : ℝ) + 1) * δ :=
    mul_lt_mul_of_pos_right (add_lt_add_left (by exact_mod_cast hh) _) hd
  apply mem_region.mpr
  intro l hl
  exact labelCell_closure_subset hc hu (closure_mono
    (fun _ hy ↦ mem_region.mp hy l (hl.trans hh.le)) hx)

/-- 若两条历史在双方共有的某一层取不同标签，域的闭包就不相交。 -/
theorem incomparable_closures (hc : ∀ i, Continuous (f i)) (hd : 0 < δ)
    {l : ℕ} (hl : l ≤ j) (hl' : l ≤ h) (hne : a l i ≠ a l k) :
    Disjoint (closure (region f σ R t a j i δ)) (closure (region f σ R t a h k δ)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' : x ∈ labelCell f σ (t * radius R l) 0 (a l i) :=
    labelCell_closure_subset hc (show 0 < ((j : ℝ) + 1) * δ by positivity)
      (closure_mono (fun _ hz ↦ mem_region.mp hz l hl) hx)
  have hy' : x ∈ labelCell f σ (t * radius R l) 0 (a l k) :=
    labelCell_closure_subset hc (show 0 < ((h : ℝ) + 1) * δ by positivity)
      (closure_mono (fun _ hz ↦ mem_region.mp hz l hl') hy)
  exact hne (label_unique le_rfl hx' hy')

end Region

section Margin

variable {X : Type*} {f : Fin m → X → ℝ} {σ : Equiv.Perm (Fin m)} {u R t : ℝ}
  {a : ℕ → Fin m → Fin m} {j : ℕ} {x : X} {i : Fin m}

/-- 固定点上的严格比较在小扰动下仍成立。 -/
theorem label_stable (hx : x ∈ labelCell f σ u 0 i) (c : ℝ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), x ∈ labelCell f σ u (c * δ) i := by
  have hc : Continuous (fun δ : ℝ ↦ c * δ) := continuous_const.mul continuous_id
  have ho : IsOpen {δ : ℝ | x ∈ labelCell f σ u (c * δ) i} := by
    simp only [labelCell, Set.mem_ofPred_eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt (continuous_const.add hc) continuous_const).inter ?_
    apply isOpen_iInter_of_finite
    intro k
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (continuous_const.add hc) continuous_const
  exact ho.mem_nhds (by simpa using hx)

theorem region_stable :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (x ∈ region f σ R t a j i δ ↔ x ∈ region f σ R t a j i 0) := by
  have hin : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      x ∈ region f σ R t a j i 0 → x ∈ region f σ R t a j i δ := by
    by_cases hx : x ∈ region f σ R t a j i 0
    · have hb : ∀ᶠ δ in 𝓝 (0 : ℝ), x ∈ region f σ R t a j i δ := by
        simp only [region, Set.mem_iInter]
        rw [Filter.eventually_all_finset]
        intro h hh
        have h0 := mem_region.mp hx h (Nat.le_of_lt_succ (Finset.mem_range.mp hh))
        rw [mul_zero] at h0
        exact label_stable h0 _
      exact (hb.filter_mono nhdsWithin_le_nhds).mono fun _ hz _ ↦ hz
    · simp [hx]
  filter_upwards [hin, self_mem_nhdsWithin] with δ hδ hd
  exact ⟨fun hx ↦ region_mono (show 0 < δ from hd).le hx, hδ⟩

/-- 可以一次性保留有限禁点集对所有节点的隶属关系，不要求点间统一分离常数。 -/
theorem preserve_forbidden (F : Finset X) (J : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (J + 1), ∀ i : Fin m, ∀ x ∈ F,
      (x ∈ region f σ R t a j i δ ↔ x ∈ region f σ R t a j i 0) := by
  refine (Filter.eventually_all_finset _).mpr fun _ _ ↦
    Filter.eventually_all.mpr fun _ ↦
      (Filter.eventually_all_finset _).mpr fun _ _ ↦ region_stable

end Margin

theorem Terminals.mem_region_zero {X : Type*} [PseudoMetricSpace X]
    (D : Terminals X m) {σ : Equiv.Perm (Fin m)} {t : ℝ}
    {a : ℕ → Fin m → Fin m} (ha : D.Labels σ t a) {j : ℕ}
    (hj : j ≤ D.J) (i k : Fin m) :
    D.p k ∈ region D.f σ D.R t a j i 0 ↔ k ∈ cluster a j i := by
  rw [mem_region, mem_cluster]
  simp only [mul_zero]
  constructor
  · intro hx h hh
    exact label_unique le_rfl (hx h hh) (ha h (hh.trans hj) k)
  · intro he h hh
    rw [he h hh]
    exact ha h (hh.trans hj) k


/-! ## 从单元的真正边界推出界面重数界

只保留含终端的历史。把每一个细层界面直接计到某个原始层的暴露弧，
从而跳过空节点及未覆盖单元的周长，费用至多为原稿的共细分上界。
-/

/-- 用一个节点的终端集取回它代表的开集。并中的各项实际相等。 -/
def nodeRegion {X : Type*} (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (a : ℕ → Fin m → Fin m) (j : ℕ) (C : Finset (Fin m)) (δ : ℝ) : Set X :=
  ⋃ i ∈ C, region f σ R t a j i δ

@[simp] theorem nodeRegion_cluster {X : Type*} (f : Fin m → X → ℝ)
    (σ : Equiv.Perm (Fin m)) (R t : ℝ) (a : ℕ → Fin m → Fin m)
    (j : ℕ) (i : Fin m) (δ : ℝ) :
    nodeRegion f σ R t a j (cluster a j i) δ = region f σ R t a j i δ := by
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro k hk
    rw [region_eq (mem_cluster.mp hk)]
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨self_mem_cluster a j i, hx⟩⟩

/-- 暴露的阈值点。较小值的标签中没有排在当前标签前面的。 -/
def exposed {X : Type*} (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (j : ℕ) (i : Fin m) : Set X :=
  {x | f i x = t * radius R j ∧ firstIn (rivals (fun k ↦ f k x) i) i σ}

/-- 除了交点外，不同的水平曲线不同时经过此点。 -/
def singleLevel {X : Type*} (f : Fin m → X → ℝ) (R t : ℝ) (J : ℕ) (x : X) : Prop :=
  ∀ h ≤ J, ∀ l ≤ J, ∀ i k,
    f i x = t * radius R h → f k x = t * radius R l → h = l ∧ i = k

section Frontier

variable {X : Type*} [TopologicalSpace X] {f : Fin m → X → ℝ}
  {σ : Equiv.Perm (Fin m)} {R t : ℝ} {a : ℕ → Fin m → Fin m}
  {x : X} {i k : Fin m} {j J : ℕ}

theorem weak_label (hc : ∀ i, Continuous (f i))
    (hx : x ∈ closure (region f σ R t a j i 0)) {l : ℕ} (hl : l ≤ j) :
    f (a l i) x ≤ t * radius R l ∧
      ∀ k, σ k < σ (a l i) → t * radius R l ≤ f k x := by
  constructor
  · apply closure_minimal (s := region f σ R t a j i 0)
      (t := {y | f (a l i) y ≤ t * radius R l}) _ (isClosed_le (hc _) continuous_const) hx
    intro y hy
    exact (show f (a l i) y < _ by simpa using (mem_region.mp hy l hl).1).le
  · intro k hk
    apply closure_minimal (s := region f σ R t a j i 0)
      (t := {y | t * radius R l ≤ f k y}) _ (isClosed_le continuous_const (hc _)) hx
    intro y hy
    exact (show t * radius R l < f k y by simpa using (mem_region.mp hy l hl).2 k hk).le

/-- 细单元的每个边界点必定命中其历史中的一条暴露弧。 -/
theorem frontier_exposed (hc : ∀ i, Continuous (f i))
    (hx : x ∈ frontier (region f σ R t a j i 0)) :
    ∃ l ≤ j, ∃ q, x ∈ exposed f σ R t l q := by
  rw [(region_open hc).frontier_eq] at hx
  by_contra! hn
  apply hx.2
  rw [mem_region]
  intro l hl
  have hw := weak_label hc hx.1 hl
  have avoid : ∀ q, σ q ≤ σ (a l i) → f q x ≠ t * radius R l := by
    intro q hq heq
    refine hn l hl q ⟨heq, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with eq | lt
    · rw [eq]
    · have hlt : f k x < f q x := (Finset.mem_filter.mp lt).2
      apply le_of_not_gt
      intro h
      exact (not_lt.mpr (hw.2 k (h.trans_le hq))) (hlt.trans_eq heq)
  simp only [mul_zero]
  exact ⟨by simpa using lt_of_le_of_ne hw.1 (avoid _ le_rfl),
    fun k hk ↦ by simpa using lt_of_le_of_ne (hw.2 k hk) (avoid k hk.le).symm⟩


/-- 共享正则界面的两个不同历史在唯一的命中处必然分居两侧。
布尔判断“该层选中了命中标签”区分这两个历史。 -/
theorem opposite_at_hit (hc : ∀ i, Continuous (f i)) (hs : singleLevel f R t J x)
    (hj : j ≤ J) (hi : x ∈ closure (region f σ R t a j i 0))
    (hk : x ∈ closure (region f σ R t a j k 0))
    (hne : cluster a j i ≠ cluster a j k)
    {l : ℕ} {q : Fin m} (hl : l ≤ J) (he : f q x = t * radius R l) :
    ¬ (a l i = q ↔ a l k = q) := by
  intro hiff
  obtain ⟨v, hv, hvd⟩ : ∃ v ≤ j, a v i ≠ a v k := by
    by_contra! h
    exact hne (cluster_eq_iff.mpr h)
  have wi := weak_label hc hi hv
  have wk := weak_label hc hk hv
  rcases lt_trichotomy (σ (a v i)) (σ (a v k)) with h | h | h
  · have hit := hs v (hv.trans hj) l hl _ q (le_antisymm wi.1 (wk.2 _ h)) he
    rw [← hit.1] at hiff
    exact hvd (hit.2.trans (hiff.mp hit.2).symm)
  · exact hvd (σ.injective h)
  · have hit := hs v (hv.trans hj) l hl _ q (le_antisymm wk.1 (wi.2 _ h)) he
    rw [← hit.1] at hiff
    exact hvd ((hiff.mpr hit.2).trans hit.2.symm)

/-- 任一非交叉界面点，在保留的细分单元边界中至多出现两次。 -/
theorem frontier_card_le_two (hc : ∀ i, Continuous (f i)) (hs : singleLevel f R t J x)
    (hj : j ≤ J) (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) :
    ((nodes a j).filter (fun C ↦ x ∈ frontier (nodeRegion f σ R t a j C 0))).card ≤ 2 := by
  by_contra! h
  obtain ⟨C, D, E, hC, hD, hE, hCD, hCE, hDE⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_filter.mp hC
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_filter.mp hD
  obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp hE
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd₁
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he₁
  rw [nodeRegion_cluster] at hc₂ hd₂ he₂
  obtain ⟨l, hl, q, hq⟩ := frontier_exposed hc hc₂
  have fu := frontier_subset_closure hc₂
  have fv := frontier_subset_closure hd₂
  have fz := frontier_subset_closure he₂
  have huv := opposite_at_hit hc hs hj fu fv hCD (hl.trans hj) hq.1
  have huz := opposite_at_hit hc hs hj fu fz hCE (hl.trans hj) hq.1
  have hvz := opposite_at_hit hc hs hj fv fz hDE (hl.trans hj) hq.1
  by_cases hu : a l u = q
  · exact hvz (iff_of_false (fun h ↦ huv (iff_of_true hu h)) (fun h ↦ huz (iff_of_true hu h)))
  · exact hvz (iff_of_true (by by_contra h; exact huv (iff_of_false hu h))
      (by by_contra h; exact huz (iff_of_false hu h)))


/-- 两侧计费的逐点形式。只在有限层中出现单一水平命中的点上使用。 -/
theorem frontier_sum_le (hc : ∀ i, Continuous (f i)) (hs : singleLevel f R t J x)
    (hj : j ≤ J) (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) :
    (∑ C ∈ nodes a j, (frontier (nodeRegion f σ R t a j C 0)).indicator
        (fun _ ↦ (1 : ℝ)) x) ≤
      ∑ l ∈ Finset.range (j + 1), ∑ q,
        (exposed f σ R t l q).indicator (fun _ ↦ (2 : ℝ)) x := by
  let b (C : Finset (Fin m)) := x ∈ frontier (nodeRegion f σ R t a j C 0)
  let S := (nodes a j).filter b
  have he : (∑ C ∈ nodes a j, (frontier (nodeRegion f σ R t a j C 0)).indicator
      (fun _ ↦ (1 : ℝ)) x) = (S.card : ℝ) := by
    simp [Set.indicator, S, b]
  rw [he]
  let p (l : ℕ) (q : Fin m) := (exposed f σ R t l q).indicator (fun _ ↦ (2 : ℝ)) x
  have hp : ∀ l q, 0 ≤ p l q := by
    intro l q
    unfold p Set.indicator
    split <;> norm_num
  have hp' : ∀ l, 0 ≤ ∑ q, p l q := fun l ↦ Finset.sum_nonneg (fun q _ ↦ hp l q)
  rcases S.eq_empty_or_nonempty with hz | ⟨C, hC⟩
  · rw [hz, Finset.card_empty, Nat.cast_zero]
    exact Finset.sum_nonneg (fun l _ ↦ hp' l)
  obtain ⟨hC₁, hC₂⟩ := Finset.mem_filter.mp hC
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC₁
  unfold b at hC₂
  rw [nodeRegion_cluster] at hC₂
  obtain ⟨l, hl, q, hq⟩ := frontier_exposed hc hC₂
  have hle : S.card ≤ 2 := frontier_card_le_two hc hs hj σ a
  calc
    _ ≤ (2 : ℝ) := by exact_mod_cast hle
    _ = p l q := by simp [p, hq]
    _ ≤ ∑ i, p l i := Finset.single_le_sum (fun k _ ↦ hp l k) (Finset.mem_univ q)
    _ ≤ _ := Finset.single_le_sum (f := fun v ↦ ∑ i, p v i)
      (fun v _ ↦ hp' v) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))

end Frontier

/-! ## 将界面计数积分成周长

`ν` 表示加权的一维弧长测度。可以在整个曲面上无限大，只要求这里出现的
正则水平曲线具有有限测度。`μ` 仍是独立的面积测度。
-/

section Arc

variable {X : Type*} [MeasurableSpace X]

/-- 只积分暴露部分，给共同界面的两侧各记一笔。 -/
def layer (ν : Measure X) (f : Fin m → X → ℝ) (R : ℝ) (j : ℕ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) (t : ℝ) : ℝ :=
  2 * ν.real (exposed f σ R t j i)

theorem layer_nonneg (ν : Measure X) (f : Fin m → X → ℝ) (R : ℝ) (j : ℕ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) (t : ℝ) :
    0 ≤ layer ν f R j σ i t := by
  unfold layer
  positivity

theorem exposed_measurable {f : Fin m → X → ℝ} (hf : ∀ i, Measurable (f i))
    (σ : Equiv.Perm (Fin m)) (R t : ℝ) (j : ℕ) (i : Fin m) :
    MeasurableSet (exposed f σ R t j i) := by
  simp only [exposed, first_rivals_iff, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_eq_fun (hf i) measurable_const).inter ?_
  apply MeasurableSet.iInter
  intro k
  by_cases hk : σ i < σ k
  · simp [hk]
  · simp only [hk, imp_false, not_lt]
    exact measurableSet_le (hf i) (hf k)


variable [TopologicalSpace X]

/-- 正则参数所需的两条弧长性质，可由水平曲线紧且避禁点及两两横截得到。 -/
structure RegularLevel (ν : Measure X) (f : Fin m → X → ℝ) (R t : ℝ) (J : ℕ) : Prop where
  finite : ∀ j ≤ J, ∀ i, ν {x | f i x = t * radius R j} ≠ ⊤
  unique : ∀ᵐ x ∂ν, singleLevel f R t J x

/-- 只计保留的节点周长。 -/
def levelPerim (ν : Measure X) (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (a : ℕ → Fin m → Fin m) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ C ∈ nodes a j, ν.real (frontier (nodeRegion f σ R t a j C δ))

variable [OpensMeasurableSpace X]

/-- 共细分的原始周长至多为各粗层暴露弧的双侧长度和。
无须假设细层的周长估计，也无须假设节点连通。 -/
theorem levelPerim_le {f : Fin m → X → ℝ} (hc : ∀ i, Continuous (f i))
    {ν : Measure X} {R t : ℝ} {J j : ℕ} (hr : RegularLevel ν f R t J)
    (hj : j ≤ J) (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) :
    levelPerim ν f σ R t a 0 j ≤
      ∑ l ∈ Finset.range (j + 1), ∑ i, layer ν f R l σ i t := by
  let L (l : ℕ) (i : Fin m) := (exposed f σ R t l i).indicator (fun _ ↦ (2 : ℝ))
  let P (C : Finset (Fin m)) :=
    (frontier (nodeRegion f σ R t a j C 0)).indicator (fun _ ↦ (1 : ℝ))
  have hmeas := exposed_measurable (fun i ↦ (hc i).measurable) σ R t
  have hi : ∀ l ∈ Finset.range (j + 1), ∀ i, Integrable (L l i) ν := by
    intro l hl i
    refine (integrable_indicator_iff (hmeas l i)).mpr (integrableOn_const ?_)
    have he := hr.finite l ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hj) i
    exact (lt_of_le_of_lt (measure_mono (show exposed f σ R t l i ⊆
      {x | f i x = t * radius R l} from fun _ hx ↦ hx.1)) (lt_top_iff_ne_top.mpr he)).ne
  have hL : ∀ l ∈ Finset.range (j + 1), Integrable (fun x ↦ ∑ i, L l i x) ν :=
    fun l hl ↦ integrable_finsetSum _ fun i _ ↦ hi l hl i
  have hL' := integrable_finsetSum _ hL
  have hcount : ∀ᵐ x ∂ν,
      (∑ C ∈ nodes a j, P C x) ≤ ∑ l ∈ Finset.range (j + 1), ∑ i, L l i x := by
    filter_upwards [hr.unique] with x hx
    exact frontier_sum_le hc hx hj σ a
  have hP₀ : ∀ C x, 0 ≤ P C x := by
    intro C x
    unfold P Set.indicator
    split <;> norm_num
  have hP : ∀ C ∈ nodes a j, Integrable (P C) ν := by
    intro C hC
    apply hL'.mono_nonneg
      (measurable_const.indicator isClosed_frontier.measurableSet).aestronglyMeasurable
      (ae_of_all _ (hP₀ C))
    filter_upwards [hcount] with x hx
    exact (Finset.single_le_sum (f := fun c ↦ P c x) (fun c _ ↦ hP₀ c x) hC).trans hx
  have bound := integral_mono_ae (integrable_finsetSum _ hP) hL' hcount
  rw [integral_finsetSum _ hP, integral_finsetSum _ hL] at bound
  calc
    _ = ∑ C ∈ nodes a j, ∫ x, P C x ∂ν := by
      apply Finset.sum_congr rfl
      intro C _
      unfold P
      rw [integral_indicator_const _ isClosed_frontier.measurableSet, smul_eq_mul, mul_one]
    _ ≤ _ := bound
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [integral_finsetSum _ (fun i _ ↦ hi l hl i)]
      apply Finset.sum_congr rfl
      intro i _
      unfold L layer
      rw [integral_indicator_const _ (hmeas l i), smul_eq_mul, mul_comm]

end Arc


/-- 交点只需是可数集。若单点的一维测度为零，所有这些点的总贡献为零。 -/
theorem regularLevel_of_countable_crossings {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NullSingletonClass ν] {f : Fin m → X → ℝ} {R t : ℝ} {J : ℕ}
    (hfinite : ∀ j ≤ J, ∀ i, ν {x | f i x = t * radius R j} ≠ ⊤)
    (hcross : ∀ h ≤ J, ∀ l ≤ J, ∀ i k, ¬ (h = l ∧ i = k) →
      {x | f i x = t * radius R h ∧ f k x = t * radius R l}.Countable) :
    RegularLevel ν f R t J := by
  refine ⟨hfinite, ?_⟩
  unfold singleLevel
  refine ae_all_iff.mpr fun h ↦ ae_all_iff.mpr fun hh ↦
    ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun hl ↦
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ ?_
  by_cases he : h = l ∧ i = k
  · exact ae_of_all _ fun _ _ _ ↦ he
  have hz := (hcross h hh l hl i k he).measure_zero ν
  have ha : ∀ᵐ x ∂ν, ¬ (f i x = t * radius R h ∧ f k x = t * radius R l) := by
    rw [ae_iff]
    simpa using hz
  filter_upwards [ha] with x hx
  exact fun hi hk ↦ False.elim (hx ⟨hi, hk⟩)


/-! ## 选出一组正则参数并同时实现树费用界 -/


/-- 几乎每个单函数水平集都有有限的带权弧长。
后面从一维的临界值输入推出这一项。 -/
def FiniteFibres {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : Fin m → X → ℝ) :
    Prop := ∀ i, ∀ᵐ y ∂(volume : Measure ℝ), ν {x | f i x = y} ≠ ⊤

private theorem affine_ae {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y)
    (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ δ ∂(volume : Measure ℝ), p (b + c * δ) :=
  ((measurePreserving_add_left (volume : Measure ℝ) b).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hc)).ae hp

/-- 每个平移后的边界都含在有限条平移后水平曲线的并中。
从而几乎每个裕量都避开无限弧长，不能因为实数值测度的约定而漏记无限长度。 -/
theorem moved_frontier_finite {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {f : Fin m → X → ℝ} {ν : Measure X} (hf : FiniteFibres ν f)
    (hc : ∀ i, Continuous (f i)) (σ : Equiv.Perm (Fin m)) (R t : ℝ)
    (a : ℕ → Fin m → Fin m) :
    ∀ᵐ δ ∂(volume : Measure ℝ), ∀ j i, ν (frontier (region f σ R t a j i δ)) ≠ ⊤ := by
  refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ ?_
  let d := (j : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  let V (δ : ℝ) (l : ℕ) (k : Fin m) :=
    {x | f k x = t * radius R l + (-d) * δ} ∪ {x | f k x = t * radius R l + d * δ}
  have hV : ∀ᵐ δ ∂(volume : Measure ℝ), ∀ l k, ν (V δ l k) ≠ ⊤ := by
    refine ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun k ↦ ?_
    filter_upwards [affine_ae (hf k) (t * radius R l) (neg_ne_zero.mpr hd.ne'),
      affine_ae (hf k) (t * radius R l) hd.ne'] with δ h₁ h₂
    exact measure_union_ne_top h₁ h₂
  filter_upwards [hV] with δ hδ
  let S := ⋃ l ∈ Set.Iic j, ⋃ k ∈ (Set.univ : Set (Fin m)), V δ l k
  have hfin : ν S ≠ ⊤ := measure_biUnion_ne_top (Set.finite_Iic j) fun l _ ↦
    measure_biUnion_ne_top Set.finite_univ fun k _ ↦ hδ l k
  refine ne_top_of_le_ne_top hfin (measure_mono ?_)
  intro x hx
  rw [(region_open hc).frontier_eq] at hx
  by_contra hn
  apply hx.2
  apply mem_region.mpr
  intro l hl
  let u := t * radius R l
  have hout : ∀ k, x ∉ V δ l k := by
    intro k hk
    exact hn (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hl,
      Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Set.mem_univ _, hk⟩⟩⟩⟩)
  have h₁ : f (a l i) x + d * δ ≤ u :=
    closure_minimal (s := region f σ R t a j i δ) (t := {y | f (a l i) y + d * δ ≤ u})
      (fun _ hy ↦ (mem_region.mp hy l hl).1.le)
      (isClosed_le ((hc _).add continuous_const) continuous_const) hx.1
  refine ⟨lt_of_le_of_ne h₁ ?_, ?_⟩
  · intro he
    apply hout (a l i)
    left
    change f (a l i) x = u + (-d) * δ
    linarith
  · intro k hk
    have h₂ : u + d * δ ≤ f k x :=
      closure_minimal (s := region f σ R t a j i δ) (t := {y | u + d * δ ≤ f k y})
        (fun _ hy ↦ ((mem_region.mp hy l hl).2 k hk).le)
        (isClosed_le continuous_const (hc _)) hx.1
    exact lt_of_le_of_ne h₂ fun he ↦ hout k (Or.inr he.symm)

section Cost

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {ν : Measure X} {f : Fin m → X → ℝ} {σ : Equiv.Perm (Fin m)}
    {R t : ℝ} {a : ℕ → Fin m → Fin m} {J : ℕ}

/-- 保留下来的每个节点只付一次费用。 -/
def treeCost (ν : Measure X) (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (a : ℕ → Fin m → Fin m) (J : ℕ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), 4 * radius R j * levelPerim ν f σ R t a δ j

/-- 只用单条严格比较单元的周长连续性。不同层的边界不必同时具有统一管状半径。 -/
def PerimeterLimit (ν : Measure X) (f : Fin m → X → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (a : ℕ → Fin m → Fin m) (J : ℕ) : Prop :=
  ∀ j ≤ J, ∀ i,
    Tendsto (fun δ ↦ ν.real (frontier (region f σ R t a j i δ)))
      (𝓝[>] 0) (𝓝 (ν.real (frontier (region f σ R t a j i 0))))

theorem treeCost_limit (h : PerimeterLimit ν f σ R t a J) :
    Tendsto (treeCost ν f σ R t a J) (𝓝[>] 0) (𝓝 (treeCost ν f σ R t a J 0)) := by
  unfold treeCost levelPerim
  apply tendsto_finsetSum
  intro j hj
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro C hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  simp only [nodeRegion_cluster]
  exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i

/-- 把内移的收益与原始总费用比较。常数二十四留出严格的正余量。 -/
theorem choose_margin (F : Finset X) {W : ℝ} (hW : 0 < W)
    (hf : FiniteFibres ν f) (hc : ∀ i, Continuous (f i))
    (h : PerimeterLimit ν f σ R t a J)
    (hcost : treeCost ν f σ R t a J 0 ≤ 24 * W) :
    ∃ δ > 0, treeCost ν f σ R t a J δ ≤ 26 * W ∧
      (∀ j i, ν (frontier (region f σ R t a j i δ)) ≠ ⊤) ∧
      ∀ j ∈ Finset.range (J + 1), ∀ i : Fin m, ∀ x ∈ F,
        (x ∈ region f σ R t a j i δ ↔ x ∈ region f σ R t a j i 0) := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), treeCost ν f σ R t a J δ < 26 * W :=
    (treeCost_limit h).eventually (gt_mem_nhds (by linarith))
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ treeCost ν f σ R t a J δ ≤ 26 * W ∧
      ∀ j ∈ Finset.range (J + 1), ∀ i : Fin m, ∀ x ∈ F,
        (x ∈ region f σ R t a j i δ ↔ x ∈ region f σ R t a j i 0) := by
    filter_upwards [self_mem_nhdsWithin, hsmall,
      preserve_forbidden (f := f) (σ := σ) (R := R) (t := t) (a := a) F J]
      with δ hd hb hh
    exact ⟨hd, hb.le, hh⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hi : volume (Set.Ioo (0 : ℝ) u) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hu).ne'
  obtain ⟨δ, hd, hfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
    (ae_restrict_of_ae (moved_frontier_finite hf hc σ R t a))
  have hg := hsub hd
  exact ⟨δ, hg.1, hg.2.1, hfin, hg.2.2⟩

end Cost


section Coarea

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- 一个函数、一个可测子集上的标量共面积公式。
自变量 `t` 已换成 `t R_j`，所以左侧有因子 `R_j`。
`ν` 是带权弧长测度，`μ` 是面积测度。此接口不含排列、分区或树。 -/
structure ScalarCoarea (D : AreaData μ m) (ν : Measure X) (R : ℝ) (J : ℕ) : Prop where
  integrable : ∀ j ≤ J, ∀ i (E : Set X), MeasurableSet E →
    Integrable (fun t ↦ ν.real {x | D.f i x = t * radius R j ∧ x ∈ E}) shiftLaw
  formula : ∀ j ≤ J, ∀ i (E : Set X), MeasurableSet E →
    radius R j * (∫ t, ν.real {x | D.f i x = t * radius R j ∧ x ∈ E} ∂shiftLaw) =
      ∫ x, ({x | inBand R j (D.f i x) ∧ x ∈ E}).indicator
        (fun y ↦ D.w y * D.g i y) x ∂μ

namespace ScalarCoarea

variable {D : AreaData μ m} {ν : Measure X} {R : ℝ} {J : ℕ}

theorem gate_meas (D : AreaData μ m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    MeasurableSet {x | firstIn (rivals (fun k ↦ D.f k x) i) i σ} := by
  simp only [first_rivals_iff, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : σ i < σ k
  · simp [hk]
  · simp only [hk, imp_false, not_lt]
    exact measurableSet_le (D.f_meas i) (D.f_meas k)

theorem layer_integrable (h : ScalarCoarea D ν R J) {j : ℕ} (hj : j ≤ J)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    Integrable (layer ν D.f R j σ i) shiftLaw :=
  (h.integrable j hj i _ (gate_meas D σ i)).const_mul 2

theorem weighted_layer (h : ScalarCoarea D ν R J) {j : ℕ} (hj : j ≤ J)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    radius R j * (∫ t, layer ν D.f R j σ i t ∂shiftLaw) =
      ∫ x, D.density R j σ i x ∂μ := by
  let E := {x | firstIn (rivals (fun k ↦ D.f k x) i) i σ}
  let Q := {x | inBand R j (D.f i x) ∧ x ∈ E}
  have he : D.density R j σ i = fun x ↦
      2 * Q.indicator (fun y ↦ D.w y * D.g i y) x := by
    funext x
    by_cases hb : inBand R j (D.f i x)
    · by_cases hp : firstIn (rivals (fun k ↦ D.f k x) i) i σ <;>
        simp [AreaData.density, fee, firstPay, hb, hp, Q, E, Set.indicator, mul_assoc]
    · simp [AreaData.density, fee, hb, Q, Set.indicator]
  change radius R j * (∫ t, 2 * ν.real
    {x | D.f i x = t * radius R j ∧ x ∈ E} ∂shiftLaw) = ∫ x, D.density R j σ i x ∂μ
  rw [he, integral_const_mul, mul_left_comm, h.formula j hj i E (gate_meas D σ i),
    integral_const_mul]

/-- 一层全部可暴露弧的两侧费用。 -/
def raw (ν : Measure X) (f : Fin m → X → ℝ) (R : ℝ) (j : ℕ)
    (σ : Equiv.Perm (Fin m)) (t : ℝ) : ℝ := ∑ i, layer ν f R j σ i t

theorem raw_integrable (h : ScalarCoarea D ν R J) {j : ℕ} (hj : j ≤ J)
    (σ : Equiv.Perm (Fin m)) : Integrable (raw ν D.f R j σ) shiftLaw :=
  integrable_finsetSum _ fun i _ ↦ h.layer_integrable hj σ i

theorem raw_le (h : ScalarCoarea D ν R J) (hR : 0 < R) :
    (∑ σ, ∫ t, ∑ j ∈ Finset.range (J + 1), radius R j * raw ν D.f R j σ t ∂shiftLaw)
      / orderCount m ≤ 3 * H m * (∫ x, D.w x ∂μ) := by
  exact D.raw_perimeter_bound hR (J + 1) (raw ν D.f R) (layer ν D.f R)
    (fun _ hj σ ↦ h.raw_integrable (Nat.le_of_lt_succ hj) σ)
    (fun _ hj σ i ↦ h.layer_integrable (Nat.le_of_lt_succ hj) σ i)
    (fun _ _ _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    (fun _ hj σ i ↦ (h.weighted_layer (Nat.le_of_lt_succ hj) σ i).le)

end ScalarCoarea
end Coarea


/-! ## 合并各步

下面的结果显式保留解析输入。`ScalarCoarea` 是单函数共面积公式。
`RegularLevel` 只要求正则层的弧长有限且交点在弧长测度下可忽略。
`PerimeterLimit` 是平移比较边界时的局部周长连续性。
尚未在此从光滑曲面公理推出这三项，也未把带角点的闭包识别成嵌入子曲面。
-/

section Assembly

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {μ ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}

/-- 一次选择所得的全部参数。费用中的 `ν` 为带权弧长测度。
终端本身也纳入受保护的有限点集。 -/
structure Construction (T : Terminals X m) (ν : Measure X) (W : ℝ) (F : Finset X) where
  σ : Equiv.Perm (Fin m)
  t : ℝ
  a : ℕ → Fin m → Fin m
  δ : ℝ
  shift : t ∈ Set.Icc (1 : ℝ) 2
  labels : T.Labels σ t a
  margin : 0 < δ
  continuous : ∀ i, Continuous (T.f i)
  kept : ∀ j ∈ Finset.range (T.J + 1), ∀ i : Fin m, ∀ x ∈ F ∪ Finset.univ.image T.p,
    (x ∈ region T.f σ T.R t a j i δ ↔ x ∈ region T.f σ T.R t a j i 0)
  finite : ∀ j i, ν (frontier (region T.f σ T.R t a j i δ)) ≠ ⊤
  cost : treeCost ν T.f σ T.R t a T.J δ ≤ 26 * H m * W

namespace Construction

variable (Z : Construction T ν W F)

/-- 每条父边所标的开集。 -/
def domain (j : ℕ) (C : Finset (Fin m)) : Set X :=
  nodeRegion T.f Z.σ T.R Z.t Z.a j C Z.δ

theorem domain_open (j : ℕ) (C : Finset (Fin m)) : IsOpen (Z.domain j C) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ region_open Z.continuous

theorem terminal_iff {j : ℕ} (hj : j ≤ T.J) {C : Finset (Fin m)}
    (hC : C ∈ nodes Z.a j) (k : Fin m) :
    T.p k ∈ Z.domain j C ↔ k ∈ C := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
  rw [domain, nodeRegion_cluster, Z.kept j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      i (T.p k) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))]
  exact T.mem_region_zero Z.labels hj i k

theorem avoids_forbidden {j : ℕ} (hj : j ≤ T.J) {C : Finset (Fin m)}
    (hC : C ∈ nodes Z.a j) {x : X} (hx : x ∈ F ∪ Finset.univ.image T.p) :
    x ∉ frontier (Z.domain j C) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
  rw [(Z.domain_open _ _).frontier_eq, domain, nodeRegion_cluster]
  intro hb
  apply hb.2
  apply (Z.kept j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) i x hx).mpr
  rw [mem_region]
  intro l hl
  rw [mul_zero]
  have hd := Z.margin
  exact labelCell_closure_subset Z.continuous (show 0 < ((j : ℝ) + 1) * Z.δ by positivity)
    (closure_mono (fun _ hz ↦ mem_region.mp hz l hl) hb.1)

/-- 祖先开集包含后代闭包。 -/
theorem nested {h j : ℕ} (hh : h < j) {C D : Finset (Fin m)}
    (hC : C ∈ nodes Z.a j) (hD : D ∈ nodes Z.a h) (hs : C ⊆ D) :
    closure (Z.domain j C) ⊆ Z.domain h D := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
  have he := (node_mem_iff hD).mp (hs (self_mem_cluster Z.a j i))
  rw [he, domain, domain, nodeRegion_cluster, nodeRegion_cluster]
  exact descendant_closure Z.continuous Z.margin hh (fun _ _ ↦ rfl)

/-- 不可比的节点分别包含不交的终端集，两侧闭包亦不交。 -/
theorem separate {h j : ℕ} {C D : Finset (Fin m)}
    (hC : C ∈ nodes Z.a j) (hD : D ∈ nodes Z.a h) (hs : Disjoint C D) :
    Disjoint (closure (Z.domain j C)) (closure (Z.domain h D)) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hD
  have hd : ∃ l ≤ min j h, Z.a l i ≠ Z.a l k := by
    by_contra! he
    rcases le_total j h with hle | hle
    · have hmem : k ∈ cluster Z.a j i := mem_cluster.mpr
        fun l hl ↦ he l (le_min hl (hl.trans hle))
      exact Finset.disjoint_left.mp hs hmem (self_mem_cluster ..)
    · have hmem : i ∈ cluster Z.a h k := mem_cluster.mpr
        fun l hl ↦ (he l (le_min (hl.trans hle) hl)).symm
      exact Finset.disjoint_left.mp hs (self_mem_cluster ..) hmem
  obtain ⟨l, hl, hne⟩ := hd
  simp only [domain, nodeRegion_cluster]
  exact incomparable_closures Z.continuous Z.margin (le_min_iff.mp hl).1
    (le_min_iff.mp hl).2 hne


/-- 原稿的叶间树距离界，用两条根路径的对称差直接写出。 -/
theorem distance (i k : Fin m) :
    dist (T.p i) (T.p k) ≤ ∑ j ∈ Finset.range (T.J + 1),
      ∑ C ∈ nodes Z.a j, edgeLengthOnPath T.R j i k C := by
  rw [← leafDist_eq_path]
  exact T.dominates Z.shift Z.labels i k

theorem leaves (i : Fin m) : cluster Z.a T.J i = {i} :=
  singleton_leaf (T.fine_injective Z.shift Z.labels) i

/-- 最终开集的周长确实有限。 -/
theorem perimeter_finite {j : ℕ} {C : Finset (Fin m)} (hC : C ∈ nodes Z.a j) :
    ν (frontier (Z.domain j C)) ≠ ⊤ := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
  rw [domain, nodeRegion_cluster]
  exact Z.finite j i

/-- 加权周长预算，取实数值的 Mathlib 调和数。 -/
theorem budget :
    (∑ j ∈ Finset.range (T.J + 1), ∑ C ∈ nodes Z.a j,
      (4 * radius T.R j) * ν.real (frontier (Z.domain j C))) ≤
        26 * (harmonic m : ℝ) * W := by
  simp only [← Finset.mul_sum, ← H_eq_harmonic, domain]
  exact Z.cost

/-- 在扩展非负实数中直接对弧长测度求和。此式不会把无限测度转换成零。 -/
theorem budget_measure :
    (∑ j ∈ Finset.range (T.J + 1), ∑ C ∈ nodes Z.a j,
      ENNReal.ofReal (4 * radius T.R j) * ν (frontier (Z.domain j C))) ≤
        ENNReal.ofReal (26 * (harmonic m : ℝ) * W) := by
  have hd : ∀ j, 0 ≤ 4 * radius T.R j :=
    fun j ↦ mul_nonneg (by norm_num) (radius_pos T.positive j).le
  have hp : ∀ j C, 0 ≤ (4 * radius T.R j) * ν.real (frontier (Z.domain j C)) :=
    fun j _ ↦ mul_nonneg (hd j) measureReal_nonneg
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal Z.budget)
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Finset.sum_nonneg (fun C _ ↦ hp j C))]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [ENNReal.ofReal_sum_of_nonneg (fun C _ ↦ hp j C)]
  refine Finset.sum_congr rfl ?_
  intro C hC
  rw [ENNReal.ofReal_mul (hd j), ofReal_measureReal (Z.perimeter_finite hC)]

end Construction

variable [OpensMeasurableSpace X]

/-- 从标量共面积与正则边界输入得到同一组排列和阈值，并实现全部几何比较与预算。
不需要不同尺度的独立性，也不需要假设任何整层的平均周长界。 -/
theorem tree_exists (T : Terminals X m) (D : AreaData μ m) (hm : 0 < m)
    (F : Finset X) (hf : D.f = T.f) (hc : ∀ i, Continuous (T.f i))
    (hw : 0 < ∫ x, D.w x ∂μ)
    (hco : ScalarCoarea D ν T.R T.J) (hfinite : FiniteFibres ν T.f)
    (hreg : ∀ σ : Equiv.Perm (Fin m), ∀ᵐ t ∂shiftLaw,
      RegularLevel ν T.f T.R t T.J ∧
      ∀ a, T.Labels σ t a → PerimeterLimit ν T.f σ T.R t a T.J) :
    Nonempty (Construction T ν (∫ x, D.w x ∂μ) F) := by
  let B := ScalarCoarea.raw ν D.f T.R
  let Regular (σ : Equiv.Perm (Fin m)) (t : ℝ) :=
    T.Avoids t ∧ RegularLevel ν T.f T.R t T.J ∧
      ∀ a, T.Labels σ t a → PerimeterLimit ν T.f σ T.R t a T.J
  have hgood : ∀ σ, ∀ᵐ t ∂shiftLaw, Regular σ t :=
    fun σ ↦ T.avoids_ae.and (hreg σ)
  obtain ⟨σ, t, ht, ⟨havo, hr, hlim⟩, hb⟩ :=
    select_regular B Regular (fun _ hj σ ↦ hco.raw_integrable (Nat.le_of_lt_succ hj) σ)
      hgood (hco.raw_le T.positive)
  obtain ⟨a, ha⟩ := T.labels_exist σ ht havo
  have hb₀ : ∀ j < T.J + 1, 0 ≤ B j σ t :=
    fun j _ ↦ Finset.sum_nonneg fun i _ ↦ layer_nonneg ν D.f T.R j σ i t
  have hr₀ : ∀ j < T.J + 1, levelPerim ν T.f σ T.R t a 0 j ≤
      ∑ l ∈ Finset.range (j + 1), B l σ t := by
    intro j hj
    unfold B ScalarCoarea.raw
    rw [hf]
    exact levelPerim_le hc hr (Nat.le_of_lt_succ hj) σ a
  have hcost : treeCost ν T.f σ T.R t a T.J 0 ≤
      24 * (H m * (∫ x, D.w x ∂μ)) := by
    have hd := refined_cost_le (B := fun j ↦ B j σ t) T.positive hb₀ hr₀
    unfold treeCost
    linarith only [hd, hb]
  obtain ⟨δ, hd, hbound, hfin, hkeep⟩ := choose_margin (F ∪ Finset.univ.image T.p)
    (mul_pos (H_pos hm) hw) hfinite hc (hlim a ha) hcost
  exact ⟨⟨σ, t, a, δ, ht, ha, hd, hc, hkeep, hfin, by rwa [mul_assoc]⟩⟩

end Assembly


/-! ## 把解析输入还原到不依赖树、尺度和排列的局部形式 -/

/-- 按比例缩放 [1,2] 上的积分。右端使用半开带，舍去一个零测端点。 -/
theorem scale_shift_integral (L : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r * (∫ t, L (t * r) ∂shiftLaw) =
      ∫ y, (Set.Ico r (2 * r)).indicator L y := by
  rw [shiftLaw, ← restrict_Ico_eq_restrict_Icc]
  rw [← integral_indicator measurableSet_Ico]
  have he : (Set.Ico (1 : ℝ) 2).indicator (fun t ↦ L (t * r)) =
      fun t ↦ (Set.Ico r (2 * r)).indicator L (t * r) := by
    funext t
    have hle : r ≤ t * r ↔ 1 ≤ t := by
      simpa using (mul_le_mul_iff_left₀ (b := (1 : ℝ)) (c := t) hr)
    simp only [Set.indicator, Set.mem_Ico, hle, mul_lt_mul_iff_left₀ hr]
  rw [he, Measure.integral_comp_mul_right, smul_eq_mul, abs_of_pos (inv_pos.mpr hr),
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

section FullCoarea

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {D : AreaData μ m}

/-- 单函数共面积公式的全实轴形式。对任意可测子集 `E` 都成立，因而
可把 `E` 同半开带原像相交。这里不含树的随机变量或任何费用上界。 -/
structure Coarea (D : AreaData μ m) (ν : Measure X) : Prop where
  integrable : ∀ i (E : Set X), MeasurableSet E →
    Integrable (fun y : ℝ ↦ ν.real {x | D.f i x = y ∧ x ∈ E}) volume
  formula : ∀ i (E : Set X), MeasurableSet E →
    (∫ y : ℝ, ν.real {x | D.f i x = y ∧ x ∈ E}) =
      ∫ x, E.indicator (fun z ↦ D.w z * D.g i z) x ∂μ

theorem Coarea.toScalar (h : Coarea D ν) {R : ℝ} (hR : 0 < R) (J : ℕ) :
    ScalarCoarea D ν R J := by
  constructor
  · intro j _ i E hE
    exact ((h.integrable i E hE).comp_mul_right' (radius_pos hR j).ne').restrict
  · intro j _ i E hE
    let L (y : ℝ) := ν.real {x | D.f i x = y ∧ x ∈ E}
    let S := {x | inBand R j (D.f i x) ∧ x ∈ E}
    have hS : MeasurableSet S := by
      simp only [S, inBand, Set.ofPred_and]
      exact ((measurableSet_le measurable_const (D.f_meas i)).inter
        (measurableSet_lt (D.f_meas i) measurable_const)).inter hE
    have hg : (Set.Ico (radius R j) (2 * radius R j)).indicator L =
        fun y ↦ ν.real {x | D.f i x = y ∧ x ∈ S} := by
      funext y
      by_cases hy : y ∈ Set.Ico (radius R j) (2 * radius R j)
      · rw [Set.indicator_of_mem hy]
        unfold L
        congr 1
        ext x
        by_cases he : D.f i x = y
        · simp [he, S, inBand, hy.1, hy.2]
        · simp [he]
      · have hz : {x | D.f i x = y ∧ x ∈ S} = ∅ := by
          ext x
          refine iff_of_false (fun hx ↦ hy ?_) (Set.notMem_empty _)
          rw [← hx.1]
          exact hx.2.1
        rw [Set.indicator_of_notMem hy, hz, measureReal_empty]
    rw [scale_shift_integral L (radius_pos hR j), hg]
    exact h.formula i S hS

end FullCoarea


section GenericShift

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} [SFinite μ] {ρ : Measure Ω}

/-- 只需任意两个随机平移量之差没有原子。证明不需要每一层再抽取平移，
也不依赖 Sard 定理。对每一对标签，有正面积的差值等位集至多可数。 -/
theorem shifts_remove_ties (f : Fin m → X → ℝ) (hf : ∀ i, Measurable (f i))
    (s : Ω → Fin m → ℝ)
    (hdiff : ∀ i k, i ≠ k → ∀ y, ρ {ω | s ω i - s ω k = y} = 0) :
    ∀ᵐ ω ∂ρ, ∀ᵐ x ∂μ, Function.Injective (fun i ↦ f i x + s ω i) := by
  have hp : ∀ i k, ∀ᵐ ω ∂ρ, ∀ᵐ x ∂μ, f i x + s ω i = f k x + s ω k → i = k := by
    intro i k
    by_cases he : i = k
    · exact ae_of_all _ fun _ ↦ ae_of_all _ fun _ _ ↦ he
    let bad := {y : ℝ | 0 < μ {x | f k x - f i x = y}}
    have hbad : bad.Countable := Measure.countable_meas_level_set_pos
      ((hf k).sub (hf i))
    have hn : ρ (⋃ y ∈ bad, {ω | s ω i - s ω k = y}) = 0 :=
      (measure_biUnion_null_iff hbad).mpr fun y _ ↦ hdiff i k he y
    have outside : ∀ᵐ ω ∂ρ, s ω i - s ω k ∉ bad := by
      apply ae_iff.mpr
      refine measure_mono_null ?_ hn
      intro ω hw
      exact Set.mem_iUnion.mpr ⟨s ω i - s ω k, Set.mem_iUnion.mpr ⟨not_not.mp hw, rfl⟩⟩
    filter_upwards [outside] with ω hw
    have hz : μ {x | f k x - f i x = s ω i - s ω k} = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt hw)
    apply ae_iff.mpr
    refine measure_mono_null ?_ hz
    intro x hx
    have h := not_imp.mp hx
    change f k x - f i x = s ω i - s ω k
    linarith only [h.1]
  have hω : ∀ᵐ ω ∂ρ, ∀ i k, ∀ᵐ x ∂μ, f i x + s ω i = f k x + s ω k → i = k :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hp i)
  filter_upwards [hω] with ω hw
  have hx : ∀ᵐ x ∂μ, ∀ i k, f i x + s ω i = f k x + s ω k → i = k :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hw i)
  exact hx.mono fun x h ⦃i k⦄ ↦ h i k

end GenericShift


/-! ### 单元边界的局部支配收敛

把各条正则水平曲线的参数区间放在实轴上不交的位置，区间外令密度为零、
所有比较值为一。沿原水平曲线的法向移动后，`jac` 含带权弧长雅可比，
`test` 逐一记录其余比较式，当前弧自身的等式不作为测试。
在参数空间中暂不要求每点都横截，只需每个零集为可数集。
-/

/-- 局部坐标输入。保留的是弧长积分公式、可积支配与逐点变化，
并未要求整个单元周长已经收敛。 -/
structure MovingArcs (P : ℝ → ℝ) where
  n : ℕ
  jac : ℝ → ℝ → ℝ
  test : Fin n → ℝ → ℝ → ℝ
  majorant : ℝ → ℝ
  int_majorant : Integrable majorant volume
  jac_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Measurable (jac δ)
  test_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, Measurable (test k δ)
  jac_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂volume, ‖jac δ s‖ ≤ majorant s
  jac_lim : ∀ᵐ s ∂volume, Tendsto (fun δ ↦ jac δ s) (𝓝[>] 0) (𝓝 (jac 0 s))
  test_lim : ∀ᵐ s ∂volume, ∀ k,
    Tendsto (fun δ ↦ test k δ s) (𝓝[>] 0) (𝓝 (test k 0 s))
  crossings : ∀ k, {s | test k 0 s = 0}.Countable
  formula : ∀ᶠ δ in 𝓝 (0 : ℝ),
    P δ = ∫ s, {s | ∀ k, 0 < test k δ s}.indicator (jac δ) s

namespace MovingArcs

variable {P : ℝ → ℝ} (M : MovingArcs P)

def active (δ : ℝ) : Set ℝ := {s | ∀ k, 0 < M.test k δ s}

theorem test_stabilizes : ∀ᵐ s ∂volume, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (s ∈ M.active δ ↔ s ∈ M.active 0) := by
  have hne : ∀ᵐ s ∂volume, ∀ k, M.test k 0 s ≠ 0 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    rw [ae_iff]
    simpa using (M.crossings k).measure_zero volume
  filter_upwards [M.test_lim, hne] with s ht hs
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, (0 < M.test k δ s ↔ 0 < M.test k 0 s) := by
    refine Filter.eventually_all.mpr fun k ↦ ?_
    rcases lt_or_gt_of_ne (hs k) with h | h
    · filter_upwards [(ht k).eventually (gt_mem_nhds h)] with δ hd
      exact iff_of_false (not_lt.mpr (le_of_lt hd)) (not_lt.mpr h.le)
    · filter_upwards [(ht k).eventually (lt_mem_nhds h)] with δ hd
      exact iff_of_true hd h
  exact he.mono fun _ h ↦ forall_congr' h

include M in
/-- 对照原稿的管状邻域论证。两两横截使其余不等式只在零测集变号。 -/
theorem perimeter_tendsto : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := by
  let G (δ : ℝ) := (M.active δ).indicator (M.jac δ)
  have hint : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G δ) volume := by
    filter_upwards [M.jac_meas, M.test_meas] with δ hj ht
    have ha : MeasurableSet (M.active δ) := by
      simp only [active, Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (ht k)
    exact (hj.indicator ha).aestronglyMeasurable
  have hb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂volume, ‖G δ s‖ ≤ M.majorant s := by
    filter_upwards [M.jac_bound] with δ hd
    filter_upwards [hd] with s hs
    by_cases h : s ∈ M.active δ
    · simpa [G, h] using hs
    · simpa [G, h] using (norm_nonneg _).trans hs
  have hpt : ∀ᵐ s ∂volume, Tendsto (fun δ ↦ G δ s) (𝓝[>] 0) (𝓝 (G 0 s)) := by
    filter_upwards [M.jac_lim, M.test_stabilizes] with s hj ht
    by_cases h : s ∈ M.active 0
    · rw [show G 0 s = M.jac 0 s from Set.indicator_of_mem h _]
      apply hj.congr'
      filter_upwards [ht] with δ hd
      exact (Set.indicator_of_mem (hd.mpr h) _).symm
    · rw [show G 0 s = 0 from Set.indicator_of_notMem h _]
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with δ hd
      exact (Set.indicator_of_notMem (mt hd.mp h) _).symm
  have hdc := tendsto_integral_filter_of_dominated_convergence M.majorant
    hint hb M.int_majorant hpt
  have heq : ∀ᶠ δ in 𝓝 (0 : ℝ), P δ = ∫ s, G δ s := M.formula
  rw [heq.self_of_nhds]
  exact hdc.congr' ((heq.filter_mono nhdsWithin_le_nhds).mono fun _ hh ↦ hh.symm)

end MovingArcs


section LocalConclusion

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {μ ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}

/-- 同层不同节点和异层不同节点的边界都不相交，包括祖先与后代的情形。 -/
theorem Construction.frontiers_disjoint (Z : Construction T ν W F)
    {h j : ℕ} {C D : Finset (Fin m)} (hC : C ∈ nodes Z.a j) (hD : D ∈ nodes Z.a h)
    (hne : ¬ (j = h ∧ C = D)) :
    Disjoint (frontier (Z.domain j C)) (frontier (Z.domain h D)) := by
  by_cases hs : Disjoint C D
  · exact (Z.separate hC hD hs).mono frontier_subset_closure frontier_subset_closure
  obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp hs
  have hc := (node_mem_iff hC).mp hi
  have hd := (node_mem_iff hD).mp hi'
  rcases lt_trichotomy j h with hlt | heq | hgt
  · have hsub : D ⊆ C := by rw [hc, hd]; exact cluster_nested Z.a i hlt.le
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [(Z.domain_open j C).frontier_eq] at hx
    exact hx.2 (Z.nested hlt hD hC hsub (frontier_subset_closure hy))
  · exact False.elim (hne ⟨heq, by rw [hc, hd, heq]⟩)
  · have hsub : C ⊆ D := by rw [hc, hd]; exact cluster_nested Z.a i hgt.le
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [(Z.domain_open h D).frontier_eq] at hy
    exact hy.2 (Z.nested hgt hC hD hsub (frontier_subset_closure hx))

variable [OpensMeasurableSpace X] [NullSingletonClass ν]

/-- 局部形式的树定理。解析输入为普通共面积公式、有限长且至多可数交点的
水平曲线，以及移动正则弧的局部积分表示。终端距离、闭包分离和周长总预算
均由同一个 `Construction` 见证。 -/
theorem tree_of_local_data (T : Terminals X m) (D : AreaData μ m) (hm : 0 < m)
    (F : Finset X) (hf : D.f = T.f) (hc : ∀ i, Continuous (T.f i))
    (hw : 0 < ∫ x, D.w x ∂μ)
    (hco : Coarea D ν) (hfib : FiniteFibres ν T.f)
    (hfinite : ∀ᵐ t ∂shiftLaw, ∀ j ≤ T.J, ∀ i,
      ν {x | T.f i x = t * radius T.R j} ≠ ⊤)
    (hcross : ∀ᵐ t ∂shiftLaw, ∀ h ≤ T.J, ∀ l ≤ T.J, ∀ i k, ¬ (h = l ∧ i = k) →
      {x | T.f i x = t * radius T.R h ∧ T.f k x = t * radius T.R l}.Countable)
    (harcs : ∀ σ : Equiv.Perm (Fin m), ∀ᵐ t ∂shiftLaw, ∀ a, T.Labels σ t a →
      ∀ j ≤ T.J, ∀ i, Nonempty (MovingArcs (fun δ ↦
        ν.real (frontier (region T.f σ T.R t a j i δ))))) :
    Nonempty (Construction T ν (∫ x, D.w x ∂μ) F) := by
  apply tree_exists T D hm F hf hc hw (hco.toScalar T.positive T.J) hfib
  intro σ
  filter_upwards [hfinite, hcross, harcs σ] with t ht hx ha
  exact ⟨regularLevel_of_countable_crossings ht hx, fun a h j hj i ↦
    (Classical.choice (ha a h j hj i)).perimeter_tendsto⟩

end LocalConclusion


/-! ## 尺度与平移参数的选取 -/

/-- 在紧度量空间中直接选出两端尺度。最细层同时满足所有不同点对的要求。 -/
theorem finite_scales {X : Type*} [MetricSpace X] [CompactSpace X]
    (p : Fin m → X) (hp : Function.Injective p) :
    ∃ (R : ℝ) (J : ℕ), 0 < R ∧ (∀ x y : X, 2 * dist x y < R) ∧
      ∀ i k, i ≠ k → 10 * radius R J < dist (p i) (p k) := by
  let R := 2 * Metric.diam (Set.univ : Set X) + 1
  have hR : 0 < R := by
    have hd := Metric.diam_nonneg (s := (Set.univ : Set X))
    dsimp [R]
    linarith
  have hc : ∀ x y : X, 2 * dist x y < R := by
    intro x y
    have hu := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ x) (Set.mem_univ y)
    dsimp [R]
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hlim : Tendsto (fun j : ℕ ↦ 10 * radius R j) atTop (𝓝 0) := by
    simpa only [radius, div_eq_mul_inv, inv_pow, mul_zero] using
      ((hpow.const_mul R).const_mul 10)
  have hf : ∀ᶠ J in atTop, ∀ i k, i ≠ k → 10 * radius R J < dist (p i) (p k) := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ ?_
    by_cases he : i = k
    · simp [he]
    · exact (hlim.eventually (gt_mem_nhds (dist_pos.mpr (hp.ne he)))).mono fun _ h _ ↦ h
  obtain ⟨J, hJ⟩ := hf.exists
  exact ⟨R, J, hR, hc, hJ⟩

/-- 一次抽样，每个标签独立取一个 [1,2] 中的平移因子。
与各尺度共用的半径因子 `t` 区分开来。 -/
def offsetLaw (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m ↦ shiftLaw)

instance offset_prob (m : ℕ) : IsProbabilityMeasure (offsetLaw m) := by
  unfold offsetLaw
  infer_instance

theorem offset_mem (m : ℕ) :
    ∀ᵐ s ∂offsetLaw m, ∀ i, s i ∈ Set.Icc (1 : ℝ) 2 :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin m ↦ shiftLaw) i).quasiMeasurePreserving.ae shiftLaw_mem

/-- 独立连续平移的任意两个不同坐标满足给定差值的概率为零。 -/
theorem offset_diff_null {c : ℝ} (hc : 0 < c) (i k : Fin m) (hne : i ≠ k) (y : ℝ) :
    offsetLaw m {s | c * s i - c * s k = y} = 0 := by
  have hind : ProbabilityTheory.iIndepFun (fun j (s : Fin m → ℝ) ↦ s j) (offsetLaw m) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m ↦ shiftLaw)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hpr : MeasurePreserving (fun s : Fin m → ℝ ↦ (s i, s k))
      (offsetLaw m) (shiftLaw.prod shiftLaw) := by
    refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply k), ?_⟩
    rw [(hind.indepFun hne).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply k).aemeasurable]
    exact congrArg₂ Measure.prod
      (measurePreserving_eval (fun _ : Fin m ↦ shiftLaw) i).map_eq
      (measurePreserving_eval (fun _ : Fin m ↦ shiftLaw) k).map_eq
  have hp : ∀ᵐ z ∂shiftLaw.prod shiftLaw, c * z.1 - c * z.2 ≠ y := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · refine ae_of_all _ fun u ↦ ?_
      filter_upwards [shift_ne (u - y / c)] with v hv
      intro he
      apply hv
      field_simp
      linarith
    · exact (measurableSet_eq_fun
        ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd))
        measurable_const).compl
  have h := hpr.quasiMeasurePreserving.ae hp
  rw [ae_iff] at h
  simpa using h


/-! ### 同一组平移可避开所有有限维的零测临界值集

固定若干不同标签，各自可以指定不同尺度。给定 `t` 后，对应的原始阈值组成的
向量是独立连续坐标的仿射像。对这个向量应用零测性，再由 Fubini 先固定平移。
因此无须在不同层重新抽样。 -/

/-- 从平移向量选出任意互异的标签。 -/
theorem offset_subvector {n : ℕ} (e : Fin n ↪ Fin m) :
    MeasurePreserving (fun s : Fin m → ℝ ↦ fun i ↦ s (e i)) (offsetLaw m) (offsetLaw n) := by
  have hind : ProbabilityTheory.iIndepFun (fun j (s : Fin m → ℝ) ↦ s j) (offsetLaw m) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m ↦ shiftLaw)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hi := hind.precomp e.injective
  refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (e i), ?_⟩
  rw [hi.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply (e i)).aemeasurable)]
  apply congrArg Measure.pi
  exact funext fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ shiftLaw) (e i)).map_eq

theorem offset_abs_continuous (n : ℕ) : offsetLaw n ≪ volume := by
  unfold offsetLaw shiftLaw
  rw [← Measure.restrict_pi_pi]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- 固定 `t` 时阈值向量的分布相对于相应的 Lebesgue 测度绝对连续。 -/
theorem affine_thresholds {n : ℕ} (e : Fin n ↪ Fin m) (b : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun s : Fin m → ℝ ↦ fun i ↦ b i - c * s (e i))
      (offsetLaw m) volume := by
  have h₁ := (offset_subvector e).quasiMeasurePreserving.mono_right (offset_abs_continuous n)
  have h₂ := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin n → ℝ))
    (neg_ne_zero.mpr hc.ne')
  have h₃ := (measurePreserving_add_left (volume : Measure (Fin n → ℝ)) b).quasiMeasurePreserving
  have h := h₃.comp (h₂.comp h₁)
  have he : (fun s : Fin m → ℝ ↦ fun i ↦ b i - c * s (e i)) =
      (b + ·) ∘ ((-c) • ·) ∘ (fun s : Fin m → ℝ ↦ fun i ↦ s (e i)) := by
    ext s i
    simp [sub_eq_add_neg]
  rw [he]
  exact h

/-- 零测临界值集由 Sard 定理等外部光滑几何给出。
这里已经完成阈值的联合绝对连续性和改变抽样顺序的步骤。 -/
theorem avoid_null_thresholds {n : ℕ} (e : Fin n ↪ Fin m) (j : Fin n → ℕ)
    (R : ℝ) {c : ℝ} (hc : 0 < c) {N : Set (Fin n → ℝ)} (hm : MeasurableSet N)
    (hz : volume N = 0) :
    ∀ᵐ s ∂offsetLaw m, ∀ᵐ t ∂shiftLaw,
      (fun i ↦ t * radius R (j i) - c * s (e i)) ∉ N := by
  apply (Measure.ae_ae_comm ?_).mpr
  · exact ae_of_all _ fun t ↦
      (affine_thresholds e (fun i ↦ t * radius R (j i)) hc).ae
        (show ∀ᵐ y ∂volume, y ∉ N by rw [ae_iff]; simpa using hz)
  · have hme : Measurable (fun z : (Fin m → ℝ) × ℝ ↦
        fun i ↦ z.2 * radius R (j i) - c * z.1 (e i)) := by
      apply Measurable.of_eval
      intro i
      exact (measurable_snd.mul_const _).sub
        (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))
    exact (hm.preimage hme).compl


/-- 一次选择平移，既消除正面积的标签并列，又能对几乎每个后续阈值参数
同时避开给定的所有临界值集。应用时只需维数一、二、三。 -/
theorem choose_common_offsets {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (f : Fin m → X → ℝ) (hf : ∀ i, Measurable (f i)) (R : ℝ) {c : ℝ} (hc : 0 < c)
    (N : ∀ n : ℕ, (Fin n ↪ Fin m) → Set (Fin n → ℝ))
    (hmeas : ∀ n e, MeasurableSet (N n e)) (hnull : ∀ n e, volume (N n e) = 0) :
    ∃ s : Fin m → ℝ, (∀ i, s i ∈ Set.Icc (1 : ℝ) 2) ∧
      (∀ᵐ x ∂μ, Function.Injective (fun i ↦ f i x + c * s i)) ∧
      ∀ᵐ t ∂shiftLaw, ∀ n (e : Fin n ↪ Fin m) (j : Fin n → ℕ),
        (fun i ↦ t * radius R (j i) - c * s (e i)) ∉ N n e := by
  have hall : ∀ᵐ s ∂offsetLaw m, ∀ n (e : Fin n ↪ Fin m) (j : Fin n → ℕ), ∀ᵐ t ∂shiftLaw,
      (fun i ↦ t * radius R (j i) - c * s (e i)) ∉ N n e :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun j ↦
      avoid_null_thresholds e j R hc (hmeas n e) (hnull n e)
  have ht := shifts_remove_ties (μ := μ) f hf (fun (s : Fin m → ℝ) i ↦ c * s i) (offset_diff_null hc)
  obtain ⟨s, hs, htie, good⟩ := ((offset_mem m).and (ht.and hall)).exists
  exact ⟨s, hs, htie, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun e ↦
    ae_all_iff.mpr fun j ↦ good n e j⟩

/-- 从有双侧误差的光滑近似得到严格的单侧距离界。
在每个标签上取同一小尺度 `R_J/50` 乘一个 [1,2] 内的常数。 -/
theorem shifted_distance {d a r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Icc (1 : ℝ) 2)
    (h : |a - d| < r / 100) :
    d < a + r / 50 * s ∧ a + r / 50 * s < d + r / 10 := by
  have ha := abs_lt.mp h
  have hle := mul_le_mul_of_nonneg_left hs.1 hr.le
  have hge := mul_le_mul_of_nonneg_left hs.2 hr.le
  constructor <;> linarith


/-! ### 从原始距离近似和临界值输入得到正则层 -/

theorem radius_strictAnti {R : ℝ} (hR : 0 < R) : StrictAnti (radius R) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  linarith [twice_radius_succ R j, radius_pos hR (j + 1)]

def oneLabel (i : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

def twoLabels (i k : Fin m) (h : i ≠ k) : Fin 2 ↪ Fin m :=
  ⟨fun r ↦ if r = 0 then i else k, by
    intro x y he
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact hx.trans hy.symm
    · exact False.elim (h (by simpa [hx, hy] using he))
    · exact False.elim (h (by simpa [hx, hy] using he.symm))
    · omega⟩

/-- 针对未平移的函数，给出可忽略的临界值集及普通纤维的性质。
`N 1` 用于每条水平曲线，`N 2` 用于两条不同标签的水平曲线，
`N 3` 可在移动弧的几何输入中排除三交。其他维数可以取空集。 -/
structure CriticalValues {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f : Fin m → X → ℝ) where
  N : ∀ n : ℕ, (Fin n ↪ Fin m) → Set (Fin n → ℝ)
  measurable : ∀ n e, MeasurableSet (N n e)
  null : ∀ n e, volume (N n e) = 0
  length : ∀ i y, (fun _ : Fin 1 ↦ y) ∉ N 1 (oneLabel i) →
    ν {x | f i x = y} ≠ ⊤
  pair : ∀ (i k : Fin m) (h : i ≠ k) (v : Fin 2 → ℝ),
    v ∉ N 2 (twoLabels i k h) → {x | f i x = v 0 ∧ f k x = v 1}.Countable

def moved {X : Type*} (f : Fin m → X → ℝ) (c : ℝ) (s : Fin m → ℝ) :
    Fin m → X → ℝ := fun i x ↦ f i x + c * s i

namespace CriticalValues

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : Fin m → X → ℝ}
    (K : CriticalValues ν f) {R c t : ℝ} {s : Fin m → ℝ}

def Generic (R c : ℝ) (s : Fin m → ℝ) (t : ℝ) : Prop :=
  ∀ n (e : Fin n ↪ Fin m) (j : Fin n → ℕ),
    (fun i ↦ t * radius R (j i) - c * s (e i)) ∉ K.N n e

theorem regular [NullSingletonClass ν] (hR : 0 < R) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (hg : K.Generic R c s t) (J : ℕ) :
    RegularLevel ν (moved f c s) R t J := by
  apply regularLevel_of_countable_crossings
  · intro j _ i
    have he := K.length i (t * radius R j - c * s i) (hg 1 (oneLabel i) (fun _ ↦ j))
    simpa only [moved, eq_sub_iff_add_eq] using he
  · intro h _ l _ i k hne
    by_cases hik : i = k
    · subst k
      apply Set.Countable.mono (s₂ := (∅ : Set X)) _ Set.countable_empty
      intro x hx
      have ht' : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
      exact False.elim (hne ⟨(radius_strictAnti hR).injective
        (mul_left_cancel₀ ht' (hx.1.symm.trans hx.2)), rfl⟩)
    · let j : Fin 2 → ℕ := fun r ↦ if r = 0 then h else l
      let e := twoLabels i k hik
      have he := K.pair i k hik _ (hg 2 e j)
      simpa [j, e, twoLabels, moved, eq_sub_iff_add_eq] using he

include K in
/-- 对平移后的函数，几乎每个水平集仍为有限长度。 -/
theorem moved_finite (c : ℝ) (s : Fin m → ℝ) : FiniteFibres ν (moved f c s) := by
  intro i
  have hN : ∀ᵐ v ∂(volume : Measure (Fin 1 → ℝ)), v ∉ K.N 1 (oneLabel i) := by
    rw [ae_iff]
    simpa using K.null 1 (oneLabel i)
  have hg : ∀ᵐ y ∂(volume : Measure ℝ), (fun _ : Fin 1 ↦ y) ∉ K.N 1 (oneLabel i) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hN
  have ht := (measurePreserving_add_right (volume : Measure ℝ) (-(c * s i)))
    |>.quasiMeasurePreserving.ae hg
  filter_upwards [ht] with y hy
  simpa only [moved, ← sub_eq_add_neg, eq_sub_iff_add_eq] using K.length i _ hy

end CriticalValues


/-! ## 以未平移的近似距离为输入的综合版本 -/

section FromApproximation

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]
    {μ ν : Measure X} {p : Fin m → X} {w : X → ℝ} {R : ℝ} {J : ℕ}

/-- 光滑曲面分析仍需提供的局部数据。`f` 是未作常值平移的近似距离，
`g` 是其梯度的长度。`arcMotion` 只涉及某组正则水平集的一次局部移动。
它对一个单元给出弧的积分表示，不涉及总费用、树距离或平均周长。 -/
structure Approximation (μ ν : Measure X) (p : Fin m → X) (w : X → ℝ) (R : ℝ) (J : ℕ) where
  f : Fin m → X → ℝ
  g : Fin m → X → ℝ
  cont : ∀ i, Continuous (f i)
  accuracy : ∀ i x, |f i x - dist (p i) x| < radius R J / 100
  g_meas : ∀ i, Measurable (g i)
  grad_le : ∀ᵐ x ∂μ, ∀ i, 0 ≤ g i x ∧ g i x ≤ 3 / 2
  fibre_int : ∀ i (E : Set X), MeasurableSet E →
    Integrable (fun y : ℝ ↦ ν.real {x | f i x = y ∧ x ∈ E}) volume
  coarea : ∀ i (E : Set X), MeasurableSet E →
    (∫ y : ℝ, ν.real {x | f i x = y ∧ x ∈ E}) =
      ∫ x, E.indicator (fun z ↦ w z * g i z) x ∂μ
  critical : CriticalValues ν f
  arcMotion : ∀ s : Fin m → ℝ, (∀ i, s i ∈ Set.Icc (1 : ℝ) 2) →
    ∀ t ∈ Set.Icc (1 : ℝ) 2, critical.Generic R (radius R J / 50) s t →
    ∀ (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ), j ≤ J →
    ∀ i, Nonempty (MovingArcs (fun δ ↦ ν.real (frontier
      (region (moved f (radius R J / 50) s) σ R t a j i δ))))

namespace Approximation

variable (A : Approximation μ ν p w R J)

/-- 每个函数增加常值后，水平集积分在实轴上只作平移。 -/
theorem translated_coarea (D : AreaData μ m) (c : ℝ) (s : Fin m → ℝ)
    (hf : D.f = moved A.f c s) (hg : D.g = A.g) (hw : D.w = w) : Coarea D ν := by
  constructor
  · intro i E hE
    have hi := (measurePreserving_add_right (volume : Measure ℝ) (-(c * s i)))
      |>.integrable_comp_of_integrable (A.fibre_int i E hE)
    simpa only [Function.comp_def, hf, moved, ← sub_eq_add_neg, eq_sub_iff_add_eq] using hi
  · intro i E hE
    have he := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ ν.real {x | A.f i x = y ∧ x ∈ E}) (c * s i)
    simpa only [hf, hg, hw, moved, eq_sub_iff_add_eq] using he.trans (A.coarea i E hE)

variable [OpensMeasurableSpace X] [SFinite μ] [NullSingletonClass ν]

include A in
/-- 固定尺度和局部近似后，选取一组平移，再构造满足终端距离与周长预算的树。 -/
theorem construct (hm : 0 < m) (F : Finset X) (hR : 0 < R)
    (hcoarse : ∀ i k, 2 * dist (p i) (p k) < R)
    (hfine : ∀ i k, i ≠ k → 10 * radius R J < dist (p i) (p k))
    (hw : Integrable w μ) (hw₀ : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwpos : 0 < ∫ x, w x ∂μ) :
    ∃ T : Terminals X m, T.p = p ∧ T.R = R ∧ T.J = J ∧
      Nonempty (Construction T ν (∫ x, w x ∂μ) F) := by
  let c := radius R J / 50
  have hrad := radius_pos hR J
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨s, hs, htie, hgood⟩ := choose_common_offsets (μ := μ) A.f
    (fun i ↦ (A.cont i).measurable) R hc A.critical.N A.critical.measurable A.critical.null
  have hcont : ∀ i, Continuous (moved A.f c s i) :=
    fun i ↦ (A.cont i).add continuous_const
  let T : Terminals X m := {
    p := p, f := moved A.f c s, R := R, J := J, positive := hR,
    coarse := hcoarse, fine := hfine,
    lower := fun i x ↦ (shifted_distance hrad (hs i) (A.accuracy i x)).1,
    upper := fun i x ↦ (shifted_distance hrad (hs i) (A.accuracy i x)).2 }
  let D : AreaData μ m := {
    f := moved A.f c s, g := A.g, w := w,
    f_meas := fun i ↦ (hcont i).measurable, g_meas := A.g_meas,
    w_int := hw, w_nonneg := hw₀, grad_le := A.grad_le, distinct := htie }
  refine ⟨T, rfl, rfl, rfl, tree_exists T D hm F rfl hcont hwpos ?_ (A.critical.moved_finite c s) ?_⟩
  · exact (A.translated_coarea D c s rfl rfl rfl).toScalar hR J
  · intro σ
    filter_upwards [hgood, shiftLaw_mem] with t ht ht'
    refine ⟨A.critical.regular hR ht' ht J, ?_⟩
    intro a _ j hj i
    exact (Classical.choice (A.arcMotion s hs t ht' ht σ a j hj i)).perimeter_tendsto

end Approximation


/-- 第三节综合入口。给定有限个不同终端、正的总权和局部分析数据，
输出一个有限的有根前缀树及其开集。选取的树对所有终端对同时支配距离。
`Construction.distance` 和 `Construction.budget` 给出原稿两条数值不等式。
`Construction.terminal_iff`、`nested`、`separate`、`frontiers_disjoint`、
`avoids_forbidden` 分别给出终端隶属、祖先嵌套、分枝分离、边界互斥与避禁点。
每个节点的闭包是带角点曲面这一微分拓扑结论仍未形式化。 -/
theorem tree_from_surface_data [CompactSpace X] [OpensMeasurableSpace X]
    [SFinite μ] [NullSingletonClass ν] (hm : 0 < m)
    (p : Fin m → X) (hp : Function.Injective p) (F : Finset X)
    (hw : Integrable w μ) (hw₀ : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwpos : 0 < ∫ x, w x ∂μ)
    (hlocal : ∀ (R : ℝ) (J : ℕ), 0 < R → Nonempty (Approximation μ ν p w R J)) :
    ∃ T : Terminals X m, T.p = p ∧ Nonempty (Construction T ν (∫ x, w x ∂μ) F) := by
  obtain ⟨R, J, hR, htop, hbot⟩ := finite_scales p hp
  obtain ⟨A⟩ := hlocal R J hR
  obtain ⟨T, he, _, _, hz⟩ := A.construct hm F hR (fun i k ↦ htop (p i) (p k))
    hbot hw hw₀ hwpos
  exact ⟨T, he, hz⟩

end FromApproximation

end BKP.Tree
