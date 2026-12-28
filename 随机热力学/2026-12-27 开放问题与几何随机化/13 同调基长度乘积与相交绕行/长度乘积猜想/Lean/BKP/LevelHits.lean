module

public import BKP.CrossingSign
public import BKP.CoareaBall
public import BKP.PairMetric

/-!
# 从正则水平构造两半的交点表

把参数圆周沿实直线展开，再按连通分支分组计数。交点有限与第一半的
奇数性由一维导数条件证明。关于整圈的偶交数单独作为几何输入给出。
-/

@[expose] public noncomputable section
namespace BKP.Ball
open Set MeasureTheory Filter unitInterval Singular
open scoped ENNReal Topology
variable {X : Type*} [MetricSpace X]

def trace (γ : ClosedGeodesic X) (f : X → ℝ) (u : ℝ) : ℝ :=
  f (Pair.circle γ (u : AddCircle (1:ℝ)))

variable {γ : ClosedGeodesic X} {f : X → ℝ} {c s : I} {t : ℝ}

lemma trace_continuous (γ : ClosedGeodesic X) (hf : Continuous f) :
    Continuous (trace γ f) :=
  hf.comp ((Pair.circle_continuous γ).comp (AddCircle.continuous_mk' 1))

lemma trace_coe (γ : ClosedGeodesic X) (f : X → ℝ) (s : I) :
    trace γ f s = f (γ.path s) := by
  simp only [trace, Pair.circle_eq]

/-- 从 c 出发，走到参数 s 时的绝对时间。 -/
def time (c s : I) : ℝ := (c : ℝ) + turn c s

lemma time_eq (c s : I) :
    time c s = if (c : ℝ) ≤ s then (s:ℝ) else s+1 := by
  unfold time turn
  split <;> ring

lemma trace_time (γ : ClosedGeodesic X) (f : X → ℝ) (c s : I) :
    trace γ f (time c s) = f (γ.path s) := by
  rw [time_eq]
  split
  · exact trace_coe _ _ _
  · rw [trace, AddCircle.coe_add_period, Pair.circle_eq]

lemma time_inj (c : I) : InjOn (time c) (Iio 1) := by
  intro s hs u hu he
  have hs₀ := s.property.1
  have hu₀ := u.property.1
  have hs₁ : (s:ℝ) < 1 := hs
  have hu₁ : (u:ℝ) < 1 := hu
  rw [time_eq, time_eq] at he
  apply Subtype.ext
  split_ifs at he <;> linarith

lemma time_covers {u : ℝ} (hu : u ∈ Icc (c:ℝ) ((c:ℝ)+1/2)) :
    ∃ s : I, s < 1 ∧ time c s = u := by
  obtain ⟨h₁,h₂⟩ := hu
  by_cases hl : u < 1
  · refine ⟨⟨u, c.property.1.trans h₁, hl.le⟩, hl, ?_⟩
    rw [time_eq, ite_eq_left h₁]
  · have hlow : 0 ≤ u-1 := by linarith
    have hhigh : u-1 < 1 := by linarith [c.property.2]
    have h : ¬ (c:ℝ) ≤ u-1 := by linarith
    refine ⟨⟨u-1,hlow,hhigh.le⟩,hhigh,?_⟩
    rw [time_eq, ite_eq_right h]
    exact sub_add_cancel _ _

lemma trace_half (ht : ∀ a, circleGap c a = 1/2 → t < f (γ.path a)) :
    t < trace γ f ((c:ℝ)+1/2) := by
  obtain ⟨s,_,he⟩ := time_covers (c := c) (u := (c:ℝ)+1/2) ⟨by linarith, le_rfl⟩
  have h : turn c s = 1/2 := add_left_cancel he
  rw [← he, trace_time]
  exact ht s ((gap_forward _ _ h.le).trans h)

/-- 在参数域的正向半周上作计数，包括跨越接缝的情形。 -/
theorem odd_half (hf : Continuous f) (h₀ : f (γ.path c) < t)
    (h₁ : ∀ a, circleGap c a = 1/2 → t < f (γ.path a))
    (hr : RegularOn (trace γ f) t (Icc 0 2))
    (S : Finset I) (hS : ∀ s, s ∈ S ↔
      s < 1 ∧ f (γ.path s) = t ∧ 0 < turn c s ∧ turn c s < 1/2) :
    Odd S.card := by
  have hin : InjOn (time c) (S : Set I) :=
    (time_inj c).mono fun s h => ((hS s).mp h).1
  rw [← Finset.card_image_iff.mpr hin]
  have ha : trace γ f c < t := by rwa [trace_coe]
  apply odd_level (by linarith : (c:ℝ) < c+1/2) (trace_continuous γ hf).continuousOn
    ha (trace_half h₁)
  · intro u hu
    exact hr u ⟨c.property.1.trans hu.1, by linarith [hu.2,c.property.2]⟩
  intro u
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨_,he,hl,hr'⟩ := (hS s).mp hs
    exact ⟨⟨lt_add_of_pos_right _ hl, add_lt_add_right hr' _⟩, (trace_time _ _ _ _).trans he⟩
  · rintro ⟨hu,he⟩
    obtain ⟨s,hs,ht⟩ := time_covers (Ioo_subset_Icc_self hu)
    have hm := (trace_time γ f c s).symm
    rw [ht, he] at hm
    refine ⟨s,(hS s).mpr ⟨hs,hm,?_,?_⟩,ht⟩
    all_goals unfold time at ht; linarith [hu.1,hu.2]

lemma turn_cases (ht : f (γ.path s) = t) (h₀ : f (γ.path c) < t)
    (h₁ : ∀ a, circleGap c a = 1/2 → t < f (γ.path a)) :
    0 < turn c s ∧ 0 < turn s c ∧ turn c s + turn s c = 1 ∧ turn c s ≠ 1/2 := by
  have hne : c ≠ s := by
    rintro rfl
    exact h₀.ne ht
  have hgap : circleGap c s ≠ 1/2 := fun h => (h₁ s h).ne' ht
  have hhalf : turn c s ≠ 1/2 := fun h => hgap ((gap_forward c s h.le).trans h)
  have hsep : (c:ℝ) - s < 1 ∧ (s:ℝ) - c < 1 := by
    have hc₀ := c.property.1
    have hc₁ := c.property.2
    have hs₀ := s.property.1
    have hs₁ := s.property.2
    constructor
    · by_contra! h
      have e : c = 1 := Subtype.ext (by change (c:ℝ) = 1; linarith)
      have e' : s = 0 := Subtype.ext (by change (s:ℝ) = 0; linarith)
      rw [e, γ.path.target] at h₀
      rw [e', γ.path.source] at ht
      exact h₀.ne ht
    · by_contra! h
      have e : c = 0 := Subtype.ext (by change (c:ℝ) = 0; linarith)
      have e' : s = 1 := Subtype.ext (by change (s:ℝ) = 1; linarith)
      rw [e, γ.path.source] at h₀
      rw [e', γ.path.target] at ht
      exact h₀.ne ht
  have hn : (c:ℝ) ≠ s := fun he => hne (Subtype.ext he)
  refine ⟨?_,?_,?_,hhalf⟩
  all_goals unfold turn; rcases lt_or_gt_of_ne hn with hh|hh <;> split_ifs <;>
    linarith [hsep.1, hsep.2]

/-- 每个正则水平的闭路参数化。无需预先列出交点。 -/
structure LevelCurves (f : X → ℝ) (t : ℝ) where
  n : ℕ
  x : Fin n → X
  p : ∀ i, Path (x i) (x i)
  rect : ∀ i, (p i).length ≠ ⊤
  onLevel : ∀ i s, f (p i s) = t
  simple : ∀ i, InjOn (p i) (Iio 1)
  separate : Pairwise fun i j => Disjoint (range (p i)) (range (p j))
  covers : ∀ x, f x = t → ∃ i, x ∈ range (p i)

namespace LevelCurves

variable (D : LevelCurves f t)

lemma level {i : Fin D.n} {y : X} (h : y ∈ range (D.p i)) : f y = t := by
  obtain ⟨s,rfl⟩ := h
  exact D.onLevel i s

/-- 偶交数只涉及整条圈，和以哪个点作球心无关。 -/
def EvenHits (γ : ClosedGeodesic X) : Prop :=
  ∀ i, loopClass F₂ (D.p i) = 0 → ∀ S : Finset I,
    (∀ s, s ∈ S ↔ s < 1 ∧ γ.path s ∈ range (D.p i)) → Even S.card

end LevelCurves

theorem finite_trace (hf : Continuous f) (hr : RegularOn (trace γ f) t (Icc 0 2)) :
    {s : I | f (γ.path s) = t}.Finite := by
  have h := hr.finite (trace_continuous γ hf)
  apply (h.preimage (f := fun s : I => (s:ℝ)) Subtype.val_injective.injOn).subset
  intro s hs
  exact ⟨⟨s.property.1,s.property.2.trans (by norm_num)⟩, (trace_coe γ f s).trans hs⟩

namespace LevelCurves
variable (D : LevelCurves f t)

/-- 各分支贡献的点在参数半圆上两两无交，故总基数是基数之和。 -/
theorem odd_count (hf : Continuous f)
    (hr : RegularOn (trace γ f) t (Icc 0 2)) (h₀ : f (γ.path c) < t)
    (h₁ : ∀ a, circleGap c a = 1/2 → t < f (γ.path a))
    (L : Fin D.n → Finset I) (hL : ∀ i s, s ∈ L i ↔ hit γ c (D.p i) s) :
    Odd (∑ i, (L i).card) := by
  classical
  have hdis : (↑(Finset.univ : Finset (Fin D.n)) : Set (Fin D.n)).PairwiseDisjoint L := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro s hi hj
    exact Set.disjoint_left.mp (D.separate hne) ((hL i s).mp hi).2.1 ((hL j s).mp hj).2.1
  rw [← Finset.card_biUnion hdis]
  apply odd_half hf h₀ h₁ hr
  intro s
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hs,hm,hc⟩ := (hL i s).mp hi
    exact ⟨hs,D.level hm,hc⟩
  · rintro ⟨hs,ht,hc⟩
    obtain ⟨i,hi⟩ := D.covers _ ht
    exact ⟨i, Finset.mem_univ i, (hL i s).mpr ⟨hs,hi,hc⟩⟩

lemma even_count (even : D.EvenHits γ) (h₀ : f (γ.path c) < t)
    (h₁ : ∀ a, circleGap c a = 1/2 → t < f (γ.path a))
    (i : Fin D.n) (hi : loopClass F₂ (D.p i) = 0)
    (L R : Finset I) (hL : ∀ s, s ∈ L ↔ hit γ c (D.p i) s)
    (hR : ∀ s, s ∈ R ↔ backHit γ c (D.p i) s) :
    Even (L.card + R.card) := by
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro s hl hr
    obtain ⟨_,hm,_,hl'⟩ := (hL _).mp hl
    obtain ⟨_,_,_,hr'⟩ := (hR _).mp hr
    obtain ⟨_,_,he,_⟩ := turn_cases (D.level hm) h₀ h₁
    linarith
  rw [← Finset.card_union_of_disjoint hdis]
  apply even i hi
  intro s
  rw [Finset.mem_union, hL, hR]
  constructor
  · rintro (⟨hs,hm,_⟩|⟨hs,hm,_⟩) <;> exact ⟨hs,hm⟩
  · rintro ⟨hs,hm⟩
    obtain ⟨hp,hq,he,hn⟩ := turn_cases (D.level hm) h₀ h₁
    rcases lt_or_gt_of_ne hn with h|h
    · exact Or.inl ⟨hs,hm,hp,h⟩
    · exact Or.inr ⟨hs,hm,hq,by linarith⟩

/-- 由真实的水平分支、整圈偶交数与正则性生成正文引理 8 的切片。 -/
theorem section_exists (hf : Continuous f)
    (hr : RegularOn (trace γ f) t (Icc 0 2)) (even : D.EvenHits γ)
    (h₀ : f (γ.path c) < t)
    (h₁ : ∀ a, circleGap c a = 1/2 → t < f (γ.path a)) :
    ∃ S : SectionData γ c f t, Coarea.SimpleSection S := by
  classical
  let Z := (finite_trace hf hr).toFinset
  let L (i : Fin D.n) := Z.filter (hit γ c (D.p i))
  let R (i : Fin D.n) := Z.filter (backHit γ c (D.p i))
  have hL (i : Fin D.n) (s : I) : s ∈ L i ↔ hit γ c (D.p i) s := by
    unfold L
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h =>
      (finite_trace hf hr).mem_toFinset.mpr (D.level h.2.1)
  have hR (i : Fin D.n) (s : I) : s ∈ R i ↔ backHit γ c (D.p i) s := by
    unfold R
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h =>
      (finite_trace hf hr).mem_toFinset.mpr (D.level h.2.1)
  let S : SectionData γ c f t :=
    ⟨D.n, D.x, D.p, D.rect, D.onLevel, L, R, hL, hR, D.odd_count hf hr h₀ h₁ L hL,
      fun i hi => D.even_count even h₀ h₁ i hi (L i) (R i) (hL i) (hR i)⟩
  exact ⟨S,D.simple,D.separate,D.covers⟩

end LevelCurves

end BKP.Ball
