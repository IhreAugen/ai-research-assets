module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Tactic.Linarith

/-!
# 沿半圈的交点符号

引理 8 所用的一维事实。每除掉一个简单零点，两个端点处的函数值乘积
就改变一次符号。除法在零点本身用导数连续延拓。这样可以在任意次序下
消去各个零点，也不需要假定整段参数上都有导数。
-/

@[expose] public noncomputable section
namespace BKP.Ball
open Set Filter Topology
variable {a b t x : ℝ} {g : ℝ → ℝ}

/-- 每个达到 t 的参数都有非零导数。只在指定的区间上要求。 -/
def RegularOn (g : ℝ → ℝ) (t : ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, g x = t → ∃ d : ℝ, HasDerivAt g d x ∧ d ≠ 0

theorem RegularOn.finite (hg : Continuous g) (hr : RegularOn g t (Icc a b)) :
    {x ∈ Icc a b | g x = t}.Finite := by
  have hc : IsCompact {x ∈ Icc a b | g x = t} :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  apply hc.finite
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  obtain ⟨d,hd,hne⟩ := hr x hx.1 hx.2
  rw [inf_principal_eq_bot]
  filter_upwards [hd.eventually_ne (c := t) hne] with y hy
  exact fun h => hy h.2

lemma remove_zero {r : ℝ} (hr : g r = 0)
    (hd : ∃ d : ℝ, HasDerivAt g d r ∧ d ≠ 0) (y : ℝ) :
    dslope g r y = 0 ↔ y ≠ r ∧ g y = 0 := by
  by_cases he : y = r
  · obtain ⟨d,h,hne⟩ := hd
    simp [he, dslope_same, h.deriv, hne]
  rw [dslope_of_ne _ he, slope_def_field, hr, sub_zero]
  simp [he, sub_ne_zero.mpr he]

lemma regular_remove {r : ℝ} (hr : g r = 0)
    (hd : ∃ d : ℝ, HasDerivAt g d r ∧ d ≠ 0) (reg : RegularOn g 0 (Icc a b)) :
    RegularOn (dslope g r) 0 (Icc a b) := by
  intro y hy he
  obtain ⟨hne,hgy⟩ := (remove_zero hr hd y).mp he
  obtain ⟨v,hv,hpos⟩ := reg y hy hgy
  have hn := sub_ne_zero.mpr hne
  have h := hv.fun_div ((hasDerivAt_id' y).sub_const r) hn
  refine ⟨_, h.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [dslope_eventuallyEq_slope_of_ne g hne] with u hu
    rw [hu, slope_def_field, hr, sub_zero]
  · simp [hgy, hpos, hn]

lemma sign_constant (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hn : ∀ x ∈ Icc a b, g x ≠ 0) : ¬ g a * g b < 0 := by
  intro h
  have hm : 0 ∈ g '' Icc a b := by
    rcases mul_neg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Icc' hab hg ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab hg ⟨ha.le, hb.le⟩
  obtain ⟨z,hz,he⟩ := hm
  exact hn z hz he

lemma flip {r : ℝ} (hr : g r = 0) (har : a < r) (hrb : r < b)
    (ha : g a ≠ 0) (hb : g b ≠ 0) :
    ¬ dslope g r a * dslope g r b < 0 ↔ g a * g b < 0 := by
  have hlt : (a-r)*(b-r) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr har) (sub_pos.mpr hrb)
  rw [dslope_of_ne _ har.ne, dslope_of_ne _ hrb.ne', slope_def_field, slope_def_field,
    hr, sub_zero, sub_zero, div_mul_div_comm, div_neg_iff]
  simp only [hlt, hlt.not_gt, and_true, and_false, or_false, not_lt]
  exact le_iff_lt_or_eq.trans (or_iff_left (mul_ne_zero ha hb))

/-- 零点集给成有限集时，基数为奇数等价于两个端点的符号相反。 -/
theorem odd_roots_iff (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (ha : g a ≠ 0) (hb : g b ≠ 0) (reg : RegularOn g 0 (Icc a b))
    (s : Finset ℝ) (hs : ∀ x, x ∈ s ↔ x ∈ Icc a b ∧ g x = 0) :
    Odd s.card ↔ g a * g b < 0 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have h := sign_constant hab.le hg (fun x hx he => Finset.notMem_empty x
      ((hs x).mpr ⟨hx, he⟩))
    simp [h]
  | @insert r s hrs ih =>
    obtain ⟨hr,hgr⟩ := (hs r).mp (Finset.mem_insert_self _ _)
    have h₁ : a < r := hr.1.lt_of_ne (fun e => ha (e.symm ▸ hgr))
    have h₂ : r < b := hr.2.lt_of_ne (fun e => hb (e ▸ hgr))
    have hd := reg r hr hgr
    have hc : ContinuousOn (dslope g r) (Icc a b) :=
      (continuousOn_dslope (Icc_mem_nhds h₁ h₂)).mpr
        ⟨hg, hd.choose_spec.1.differentiableAt⟩
    have hs' (x : ℝ) : x ∈ s ↔ x ∈ Icc a b ∧ dslope g r x = 0 := by
      rw [remove_zero hgr hd]
      have hx := hs x
      rw [Finset.mem_insert] at hx
      by_cases he : x = r
      · simp [he, hrs]
      tauto
    rw [Finset.card_insert_of_notMem hrs, Nat.odd_add_one,
      ih hc (fun h => ha (((remove_zero hgr hd a).mp h).2))
        (fun h => hb (((remove_zero hgr hd b).mp h).2))
        (regular_remove hgr hd reg) hs']
    exact flip hgr h₁ h₂ ha hb

/-- 从低的一端走到高的一端，正则水平被穿过奇数次。 -/
theorem odd_level (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (ha : g a < t) (hb : t < g b) (reg : RegularOn g t (Icc a b))
    (s : Finset ℝ) (hs : ∀ x, x ∈ s ↔ x ∈ Ioo a b ∧ g x = t) : Odd s.card := by
  have hmem (x : ℝ) : x ∈ s ↔ x ∈ Icc a b ∧ (g x - t) = 0 := by
    rw [hs, sub_eq_zero]
    refine ⟨fun h => ⟨Ioo_subset_Icc_self h.1,h.2⟩, ?_⟩
    rintro ⟨hx,he⟩
    exact ⟨⟨hx.1.lt_of_ne (fun e => ha.ne (e.symm ▸ he)),
      hx.2.lt_of_ne (fun e => hb.ne' (e ▸ he))⟩,he⟩
  have hr : RegularOn (fun x => g x - t) 0 (Icc a b) := by
    intro y hy he
    obtain ⟨d,hd,hne⟩ := reg y hy (sub_eq_zero.mp he)
    exact ⟨d,hd.sub_const t,hne⟩
  apply (odd_roots_iff hab (hg.sub continuousOn_const)
    (sub_ne_zero.mpr ha.ne) (sub_ne_zero.mpr hb.ne') hr s hmem).mpr
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)

end BKP.Ball
