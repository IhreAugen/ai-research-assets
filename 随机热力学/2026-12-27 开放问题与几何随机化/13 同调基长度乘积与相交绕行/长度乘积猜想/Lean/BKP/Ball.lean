module

public import BKP.Surface
public import BKP.Pair
public import BKP.Skeleton
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 基圈上的小球面积估计

从水平圈的奇偶性、共面积公式推出 2R² 界。水平圈用真实的连续闭路表示，
而非一组无几何来源的数字。每一条水平圈的两个弧长下界均在本文件证明。
-/
@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter unitInterval Singular
open scoped ENNReal Topology Interval Bundle ContDiff
variable {X : Type*} [MetricSpace X]

/-- 任意闭路在两点间的两段各有至少环境距离的长度。 -/
theorem twice_dist_loop {x : X} (p : Path x x) (hf : p.length ≠ ⊤) (s t : I) :
    2 * dist (p s) (p t) ≤ p.length.toReal := by
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this t s (le_of_not_ge h)
  have hleft := (p.subpath 0 s).edist_le_length
  have hright := (p.subpath t 1).edist_le_length
  have hmid := (p.subpath s t).edist_le_length
  have hcomp : edist (p s) (p t) ≤
      (p.subpath 0 s).length + (p.subpath t 1).length := by
    refine (edist_triangle (p s) x (p t)).trans (add_le_add ?_ ?_)
    · rw [edist_comm]
      simpa only [p.source] using hleft
    · rw [edist_comm]
      simpa only [p.target] using hright
  have htotal : edist (p s) (p t) + edist (p s) (p t) ≤ p.length := by
    refine (add_le_add hcomp hmid).trans ?_
    rw [add_right_comm, subpath_add p (show (0:I) ≤ s by exact bot_le) h,
        subpath_add p (show (0:I) ≤ t by exact bot_le) (show t ≤ (1:I) by exact le_top),
        Path.subpath_zero_one]
    exact le_rfl
  simpa only [two_mul, dist_edist, ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _)]
    using ENNReal.toReal_mono hf htotal

namespace Ball

/-- 从 a 到 b 的正向参数长度。相等的端点 0、1 在下文只用作起点。 -/
def turn (a b : I) : ℝ :=
  if (a:ℝ) ≤ b then b - (a:ℝ) else b - (a:ℝ) + 1

lemma gap_forward (a b : I) (hab : turn a b ≤ 1/2) :
    circleGap a b = turn a b := by
  unfold circleGap turn at *
  split_ifs at * with h
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring

/-- 参数圆上的两点位于起点两侧，经过起点的弧不超过半圆。 -/
lemma through (c a b : I) (ha : 0 < turn c a) (hb : 0 < turn b c)
    (hab : turn c a + turn b c ≤ 1/2) :
    circleGap a b = turn c a + turn b c := by
  have a₀ := a.property.1
  have b₁ := b.property.2
  have a₁ := a.property.2
  have b₀ := b.property.1
  unfold circleGap turn at *
  split_ifs at * with h k
  all_goals rw [abs_eq_max_neg]
  all_goals
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- 一条基圈关于某一点的两半。用半开参数域消除 0 与 1 的重复计数。 -/
def hit (γ : ClosedGeodesic X) (c : I) {x : X} (p : Path x x) (s : I) : Prop :=
  s < 1 ∧ γ.path s ∈ range p ∧ 0 < turn c s ∧ turn c s < 1/2

def backHit (γ : ClosedGeodesic X) (c : I) {x : X} (p : Path x x) (s : I) : Prop :=
  s < 1 ∧ γ.path s ∈ range p ∧ 0 < turn s c ∧ turn s c < 1/2

/-- 正则水平的输入数据。odd 记录沿第一半圈从低于 t 到高于 t 的符号变换。
even 记录模二零类与闭路的相交为偶数次。两者的曲面证明是独立上游任务。 -/
structure SectionData (γ : ClosedGeodesic X) (c : I) (f : X → ℝ) (t : ℝ) where
  n : ℕ
  x : Fin n → X
  p : ∀ i, Path (x i) (x i)
  rect : ∀ i, (p i).length ≠ ⊤
  level : ∀ i, ∀ s, f (p i s) = t
  left : Fin n → Finset I
  right : Fin n → Finset I
  onLeft : ∀ i s, s ∈ left i ↔ hit γ c (p i) s
  onRight : ∀ i s, s ∈ right i ↔ backHit γ c (p i) s
  odd : Odd (∑ i, (left i).card)
  even : ∀ i, loopClass F₂ (p i) = 0 → Even ((left i).card + (right i).card)

variable {γ : ClosedGeodesic X} {c : I} {f : X → ℝ} {t : ℝ}

def SectionData.len (D : SectionData γ c f t) : ℝ :=
  ∑ i, (D.p i).length.toReal

lemma SectionData.component_le (D : SectionData γ c f t) (i : Fin D.n) :
    (D.p i).length.toReal ≤ D.len :=
  Finset.single_le_sum (f := fun j => (D.p j).length.toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

/-- 第一半圈总次数为奇；若水平总长度小于一，则有同一分支同时碰到两半。 -/
theorem SectionData.both (D : SectionData γ c f t) (hs : UnitSystole X)
    (ht : D.len < 1) : ∃ i, (D.left i).Nonempty ∧ (D.right i).Nonempty := by
  have existsOdd : ∃ i, ¬Even (D.left i).card := by
    by_contra! h
    exact Nat.not_odd_iff_even.mpr (Finset.even_sum _ (fun i _ => h i)) D.odd
  obtain ⟨i, hi⟩ := existsOdd
  have hshort : (D.p i).length < 1 := by
    have h := (D.component_le i).trans_lt ht
    exact (ENNReal.toReal_lt_toReal (D.rect i) ENNReal.one_ne_top).mp (by simpa using h)
  have hi' : ¬ Even (D.right i).card :=
    fun he => hi ((Nat.even_add.mp (D.even i (hs _ _ hshort))).mpr he)
  have pick (s : Finset I) (h : ¬ Even s.card) : s.Nonempty := by
    by_contra h'
    apply h
    rw [Finset.not_nonempty_iff_eq_empty.mp h']
    simp
  exact ⟨i, pick _ hi, pick _ hi'⟩

lemma one_le_len (hs : UnitSystole X) (hn : loopClass F₂ γ.path ≠ 0) :
    1 ≤ γ.len := by
  have he : 1 ≤ γ.path.length := le_of_not_gt (fun h => hn (hs _ _ h))
  simpa [ClosedGeodesic.len] using ENNReal.toReal_mono γ.rectifiable he

/-- 若水平圈总长度小于一，两半上取到的交点在基圈上相隔至少 2(t-ε)，
水平分支在两点之间的两段各要走这么远。 -/
theorem SectionData.lower (D : SectionData γ c f t) (hs : UnitSystole X)
    (hn : loopClass F₂ γ.path ≠ 0)
    (hg : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    {ε : ℝ} (hε : 0 < ε) (ht : t + ε ≤ 1/4)
    (hf : ∀ y, |f y - dist (γ.path c) y| < ε) :
    4 * (t-ε) ≤ D.len := by
  by_cases h : 1 ≤ D.len
  · linarith
  obtain ⟨i, ⟨a,ha⟩, ⟨b,hb⟩⟩ := D.both hs (not_le.mp h)
  obtain ⟨_, ⟨u,hu⟩, ha₀, ha₁⟩ := (D.onLeft i a).mp ha
  obtain ⟨_, ⟨v,hv⟩, hb₀, hb₁⟩ := (D.onRight i b).mp hb
  have h₁ := hf (γ.path a)
  have h₂ := hf (γ.path b)
  rw [← hu, D.level i u, hu, hg, gap_forward c a ha₁.le, abs_lt] at h₁
  rw [← hv, D.level i v, hv, dist_comm, hg, gap_forward b c hb₁.le, abs_lt] at h₂
  have hhalf : turn c a + turn b c ≤ 1/2 := by
    have hl := one_le_len hs hn
    nlinarith only [h₁.1, h₂.1, ht, mul_le_mul_of_nonneg_right hl (add_pos ha₀ hb₀).le]
  have hlen := twice_dist_loop (D.p i) (D.rect i) u v
  rw [hu, hv, hg, through c a b ha₀ hb₀ hhalf, mul_add] at hlen
  exact le_trans (by linarith only [h₁.2, h₂.2, hlen]) (D.component_le i)

variable [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- 光滑距离近似、共面积及正则水平曲线数据。在任意实区间上先对
f 的逆像使用共面积估计，尚未限制到球中，也不要求任何正的面积下界。 -/
structure Slices (γ : ClosedGeodesic X) (c : I) (ε : ℝ) where
  f : X → ℝ
  approx : ∀ y, |f y - dist (γ.path c) y| < ε
  perimeter : ℝ → ℝ
  integrable : ∀ a b, IntervalIntegrable perimeter volume a b
  coarea : ∀ a b : ℝ, a ≤ b →
    (∫ t in a..b, perimeter t) ≤ (1+ε) * μ.real (f ⁻¹' (Ioo a b))
  regular : ∀ᵐ t : ℝ, f (γ.path c) < t →
    (∀ a, circleGap c a = 1/2 → t < f (γ.path a)) →
    ∃ D : SectionData γ c f t, D.len = perimeter t

/-- 对给定基圈，若存在任意精度的距离近似并满足切片公式，就能使用下述估计。 -/
def Sliceable (γ : ClosedGeodesic X) (c : I) : Prop :=
  ∀ ε : ℝ, 0 < ε → Nonempty (Slices μ γ c ε)

variable {μ}

lemma integral_lower {ε R : ℝ} :
    (∫ t in ε..R-ε, 4 * (t-ε)) = 2*(R-2*ε)^2 := by
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem area_approx {ε R : ℝ} (D : Slices μ γ c ε) (hs : UnitSystole X)
    (hn : loopClass F₂ γ.path ≠ 0)
    (hg : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (hε : 0 < ε) (hsmall : ε < R/2) (hR : R ≤ 1/4) :
    2*(R-2*ε)^2 ≤ (1+ε) * μ.real (ball (γ.path c) R) := by
  have hr : ε ≤ R-ε := by linarith
  have sub : D.f ⁻¹' Ioo ε (R-ε) ⊆ ball (γ.path c) R := by
    intro y hy
    rw [mem_ball, dist_comm]
    have h : D.f y < R-ε := hy.2
    linarith only [h,(abs_lt.mp (D.approx y)).1]
  rw [← integral_lower]
  apply le_trans _ ((D.coarea ε (R-ε) hr).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono sub) (by positivity)))
  apply intervalIntegral.integral_mono_ae_restrict hr
    ((by fun_prop : Continuous (fun t : ℝ => 4*(t-ε))).intervalIntegrable _ _)
    (D.integrable _ _)
  change ∀ᵐ t ∂volume.restrict (Icc ε (R-ε)), 4 * (t-ε) ≤ D.perimeter t
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [D.regular] with t ht h
  have h₀ : D.f (γ.path c) < t := by
    have h' := (abs_lt.mp (D.approx (γ.path c))).2
    rw [dist_self] at h'
    linarith only [h', h.1]
  have h₁ (a : I) (ha : circleGap c a = 1/2) : t < D.f (γ.path a) := by
    have h' := (abs_lt.mp (D.approx (γ.path a))).1
    rw [hg, ha] at h'
    linarith only [h', h.2, hR, one_le_len hs hn]
  obtain ⟨A,hA⟩ := ht h₀ h₁
  rw [← hA]
  exact A.lower hs hn hg hε (by linarith only [h.2,hR]) D.approx

/-- 小球估计。先用同一个 ε 控制距离误差和梯度误差，再从右侧趋零。 -/
theorem area_lower (hs : UnitSystole X)
    (hn : loopClass F₂ γ.path ≠ 0)
    (hg : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (ha : Sliceable μ γ c) {R : ℝ} (hp : 0 < R) (hR : R ≤ 1/4) :
    2 * R^2 ≤ μ.real (ball (γ.path c) R) := by
  have hl : Tendsto (fun e : ℝ => 2 * (R-2*e)^2) (𝓝[>] (0:ℝ)) (𝓝 (2*R^2)) := by
    simpa using ((by fun_prop : Continuous (fun e : ℝ => 2 * (R-2*e)^2)).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have hr : Tendsto (fun e : ℝ => (1+e) * μ.real (ball (γ.path c) R))
      (𝓝[>] (0:ℝ)) (𝓝 (μ.real (ball (γ.path c) R))) := by
    simpa using ((by fun_prop : Continuous (fun e : ℝ => (1+e) * μ.real (ball (γ.path c) R))).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < R/2 by positivity))]
    with ε hε hsmall
  obtain ⟨D⟩ := ha ε hε
  exact area_approx D hs hn hg hε hsmall hR

variable [BorelSpace X] [ChartedSpace Plane X] [CompactSpace X] [Nonempty X]

/-- 出发点是任意满足给定几何条件的紧曲面。先取极小基、证明半弧极小，
再沿实际基圈对共面积下界积分，最后打包、选边和图消去。不需要预给一组基。 -/
theorem core_from_slices (hi : Intrinsic X) (hs : UnitSystole X)
    (hq : 0 < modTwoRank X)
    (slice : ∀ γ : ClosedGeodesic X, loopClass F₂ γ.path ≠ 0 →
      (∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) →
      ∀ c : I, Sliceable μ γ c) :
    LoopBasisWithin X (modTwoRank X)
      ((32 * μ.real univ + modTwoRank X) * L (modTwoRank X)) := by
  obtain ⟨B,γ,hγ,_,hopt⟩ := shortest_sum_basis hi (local_null_ball F₂)
  have hd := Pair.sum_basis_halves hi B γ hγ hopt
  apply core_from_balls μ hi hs hq (fun i => (γ i).base) (fun i => (γ i).path)
    (fun i => (γ i).rectifiable) B (fun i => (hγ i).symm)
  intro i a
  have hn : loopClass F₂ (γ i).path ≠ 0 := by
    rw [hγ]
    exact B.ne_zero i
  have h := area_lower hs hn (hd i) (slice (γ i) hn (hd i) a) (R := 1/8)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Ball
end BKP
