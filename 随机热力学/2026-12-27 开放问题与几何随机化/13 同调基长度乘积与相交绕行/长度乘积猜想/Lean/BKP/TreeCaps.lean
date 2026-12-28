module

public import BKP.TreeGluing

/-!
# 第五节的接弧几何：按所有赤道交点切分路径

X 带有封帽后光滑度量，Y 带有剪开后、粘合前的内在距离，S 是原曲面。
假设近距路径与赤道只有有限次相遇。沿该有限集归纳，不假定路径仅穿过
不同的帽，也不必给任何赤道交点选横穿符号。每个子段有四种端点组合。
两个赤道点使用半球内距离的下界，一端为极点时只支付一次半周长，
两个极点在同一帽时无需连接。随后使用小领圈推移和单次正常穿缝数据。
-/

@[expose] public noncomputable section

open unitInterval MeasureTheory BKP.Graph
open scoped Classical ENNReal

namespace BKP.Tree.Paired

variable {m k : ℕ} {X Y C S : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace S]

/-- 用一圈作为相位单位。 -/
def shortArc (l : ℝ) (u v : I) : ℝ :=
  l * min |(u : ℝ) - v| (1 - |(u : ℝ) - v|)

theorem shortArc_half {l : ℝ} (hl : 0 ≤ l) (u v : I) : shortArc l u v ≤ l / 2 := by
  have hm : min |(u : ℝ) - v| (1 - |(u : ℝ) - v|) ≤ 1 / 2 := by
    rcases le_total |(u : ℝ) - v| (1 / 2) with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (by linarith)
  exact (mul_le_mul_of_nonneg_left hm hl).trans (by linarith)

/-- 封帽的局部几何输入。cap 包括无双侧配对的帽。lift 在帽内点的取值
无关紧要。equator 是剪开曲面中可沿赤道短弧行走的上界，hemisphere 是
封帽度量上对完全留在同一闭帽中的路径的下界。-/
structure Caps (T : Terminals X m) (C Y : Type*) [MetricSpace Y] where
  cap : C → Set X
  opened : ∀ c, IsOpen (cap c)
  separate : ∀ c d, c ≠ d → Disjoint (closure (cap c)) (closure (cap d))
  code : Fin m ↪ C
  pole : ∀ i, T.p i ∈ cap (code i)
  matchPt : Fin m → X
  matchOn : ∀ i, matchPt i ∈ frontier (cap (code i))
  lift : X → Y
  circ : C → ℝ
  nonneg : ∀ c, 0 ≤ circ c
  phase : C → X → I
  outside : ∀ {x y : X} (q : Path x y), (∀ c, Disjoint (Set.range q) (cap c)) →
    edist (lift x) (lift y) ≤ q.length
  equator : ∀ c {x y}, x ∈ frontier (cap c) → y ∈ frontier (cap c) →
    edist (lift x) (lift y) ≤ ENNReal.ofReal (shortArc (circ c) (phase c x) (phase c y))
  hemisphere : ∀ c {x y}, x ∈ frontier (cap c) → y ∈ frontier (cap c) →
    ∀ q : Path x y, Set.range q ⊆ closure (cap c) →
    ENNReal.ofReal (shortArc (circ c) (phase c x) (phase c y)) ≤ q.length

namespace Caps
variable {T : Terminals X m} (B : Caps T C Y)

/-- 所有赤道的并。 -/
def rings : Set X := ⋃ c, frontier (B.cap c)

/-- 帽内点以外的部分，含赤道本身。 -/
def base : Set X := (⋃ c, B.cap c)ᶜ

theorem base_closed : IsClosed B.base :=
  (isOpen_iUnion B.opened).isClosed_compl

theorem base_iff {x : X} : x ∈ B.base ↔ ∀ c, x ∉ B.cap c := by
  simp [base]

theorem rings_base : B.rings ⊆ B.base := by
  intro x hx
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
  rw [(B.opened c).frontier_eq] at hc
  rw [base_iff]
  intro d hd
  by_cases h : c = d
  · exact hc.2 (h.symm ▸ hd)
  · exact Set.disjoint_left.mp (B.separate c d h) hc.1 (subset_closure hd)

theorem pole_code {i : Fin m} {c : C} (hi : T.p i ∈ closure (B.cap c)) :
    B.code i = c := by
  by_contra h
  exact Set.disjoint_left.mp (B.separate _ _ h) (subset_closure (B.pole i)) hi

def anchor (i : Fin m) : Y := B.lift (B.matchPt i)

def half (i : Fin m) : ℝ := B.circ (B.code i) / 2

theorem half_nonneg (i : Fin m) : 0 ≤ B.half i  := div_nonneg (B.nonneg _) (by norm_num)

theorem adjust (i : Fin m) {x : X} (hx : x ∈ frontier (B.cap (B.code i))) :
    edist (B.anchor i) (B.lift x) ≤ ENNReal.ofReal (B.half i) :=
  (B.equator _ (B.matchOn i) hx).trans (ENNReal.ofReal_le_ofReal (shortArc_half (B.nonneg _) _ _))

/-- 如果一个连通的开子段不碰赤道，它连同两个端点就在底面中，
或在某一个闭帽中。 -/
theorem classify {x y : X} (q : Path x y) {a b : I} (hab : a < b)
    (hempty : ∀ t ∈ Set.Ioo a b, q t ∉ B.rings) :
    Set.range (q.subpath a b) ⊆ B.base ∨
      ∃ c, Set.range (q.subpath a b) ⊆ closure (B.cap c) := by
  have hsub : Set.range (q.subpath a b) ⊆ closure (q '' Set.Ioo a b) := by
    rw [Path.range_subpath_of_le _ _ _ hab.le, ← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image q.continuous
  by_cases h : q '' Set.Ioo a b ⊆ B.base
  · exact Or.inl (hsub.trans (closure_minimal h B.base_closed))
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp h
  rw [base_iff] at hz'
  push Not at hz'
  obtain ⟨c, hc⟩ := hz'
  have hi : IsPreconnected (q '' Set.Ioo a b) :=
    isPreconnected_Ioo.image q q.continuous.continuousOn
  have hu : q '' Set.Ioo a b ⊆ B.cap c ∪ (closure (B.cap c))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : q t ∈ B.cap c
    · exact Or.inl h
    · exact Or.inr fun hcl ↦ hempty t ht (Set.mem_iUnion.mpr
        ⟨c, by rw [(B.opened c).frontier_eq]; exact ⟨hcl, h⟩⟩)
  have hd : Disjoint (B.cap c) (closure (B.cap c))ᶜ :=
    Set.disjoint_left.mpr fun _ hu hc ↦ hc (subset_closure hu)
  rcases hi.subset_or_subset (B.opened c) isClosed_closure.isOpen_compl hd hu with hm | hm
  · exact Or.inr ⟨c, hsub.trans (closure_mono hm)⟩
  · exact False.elim (hm hz (subset_closure hc))


/-- 底面端点实际取 lift，端点费用为零。极点端点改到匹配点并付半个周长。 -/
def Stop (x : X) (y : Y) (d : ℝ≥0∞) : Prop :=
  (x ∈ B.base ∧ y = B.lift x ∧ d = 0) ∨
    ∃ i, x = T.p i ∧ y = B.anchor i ∧ d = ENNReal.ofReal (B.half i)

theorem Stop.bottom {B : Caps T C Y} {x : X} {u : Y} {e : ℝ≥0∞}
    (h : B.Stop x u e) (hx : x ∈ B.base) : u = B.lift x ∧ e = 0 := by
  rcases h with h | ⟨i, rfl, _⟩
  · exact h.2
  · exact False.elim ((B.base_iff.mp hx) _ (B.pole i))

theorem on_ring {x : X} {c : C} (hx : x ∈ B.base) (hc : x ∈ closure (B.cap c)) :
    x ∈ frontier (B.cap c) := by
  rw [(B.opened c).frontier_eq]
  exact ⟨hc, (B.base_iff.mp hx) c⟩

/-- 处理没有内部赤道交点的一个子段。若截去某段首尾后又进入同一帽，
再次进入的子段端点都是赤道点，使用第一种帽内情况。 -/
theorem local_bound {x y : X} (q : Path x y) {u v : Y} {e f : ℝ≥0∞}
    (hx : B.Stop x u e) (hy : B.Stop y v f)
    (h : Set.range q ⊆ B.base ∨ ∃ c, Set.range q ⊆ closure (B.cap c)) :
    edist u v ≤ e + q.length + f := by
  rcases h with hb | ⟨c, hc⟩
  · obtain ⟨rfl, rfl⟩ := hx.bottom (hb q.source_mem_range)
    obtain ⟨rfl, rfl⟩ := hy.bottom (hb q.target_mem_range)
    rw [zero_add, add_zero]
    exact B.outside q (fun j ↦ Set.disjoint_left.mpr fun _ h ↦ (B.base_iff.mp (hb h)) j)
  · have hcl₁ := hc q.source_mem_range
    have hcl₂ := hc q.target_mem_range
    rcases hx with ⟨hx, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
      rcases hy with ⟨hy, rfl, rfl⟩ | ⟨j, rfl, rfl, rfl⟩
    · rw [zero_add, add_zero]
      have ha := B.on_ring hx hcl₁
      have hb := B.on_ring hy hcl₂
      exact (B.equator _ ha hb).trans (B.hemisphere _ ha hb q hc)
    · rw [zero_add, edist_comm]
      have ha := B.on_ring hx hcl₁
      rw [← B.pole_code hcl₂] at ha
      exact (B.adjust j ha).trans (le_add_self)
    · rw [add_zero]
      have hb := B.on_ring hy hcl₂
      rw [← B.pole_code hcl₁] at hb
      exact (B.adjust i hb).trans (le_self_add)
    · have hij := B.code.injective ((B.pole_code hcl₁).trans (B.pole_code hcl₂).symm)
      subst j
      simp


/-- 对原路径的参数区间归纳。只要求区间内部的所有赤道交点都包含在
指定的有限集中，故可在任一交点处分开，同时把它从两个子问题中删去。 -/
theorem split_bound {x y : X} (q : Path x y) (s : Finset I)
    {a b : I} (hab : a < b)
    (hs : ∀ t ∈ Set.Ioo a b, q t ∈ B.rings → t ∈ s)
    {u v : Y} {e f : ℝ≥0∞}
    (ha : B.Stop (q a) u e) (hb : B.Stop (q b) v f) :
    edist u v ≤ e + (q.subpath a b).length + f := by
  induction s using Finset.strongInductionOn generalizing a b u v e f with
  | _ s ih =>
    by_cases h : ∀ t ∈ Set.Ioo a b, q t ∉ B.rings
    · exact B.local_bound _ ha hb (B.classify q hab h)
    push Not at h
    obtain ⟨t, ht, hq⟩ := h
    have hsub := Finset.erase_ssubset (hs t ht hq)
    have hstop : B.Stop (q t) (B.lift (q t)) 0 := Or.inl ⟨B.rings_base hq, rfl, rfl⟩
    have h₁ := ih _ hsub ht.1 (fun z hz he ↦ Finset.mem_erase.mpr
      ⟨hz.2.ne, hs z ⟨hz.1, hz.2.trans ht.2⟩ he⟩) ha hstop
    have h₂ := ih _ hsub ht.2 (fun z hz he ↦ Finset.mem_erase.mpr
      ⟨hz.1.ne', hs z ⟨ht.1.trans hz.1, hz.2⟩ he⟩) hstop hb
    rw [add_zero] at h₁
    rw [zero_add] at h₂
    apply (edist_triangle u (B.lift (q t)) v).trans
    apply (add_le_add h₁ h₂).trans
    rw [← BKP.subpath_add q ht.1.le ht.2.le, add_assoc e, add_assoc e, add_assoc]

/-- 一条极点间路径的所有赤道相遇都已计入。 -/
theorem transfer {i j : Fin m} (q : Path (T.p i) (T.p j))
    (hc : {t | q t ∈ B.rings}.Finite) :
    edist (B.anchor i) (B.anchor j) ≤
      ENNReal.ofReal (B.half i) + q.length + ENNReal.ofReal (B.half j) := by
  have h := B.split_bound q hc.toFinset (show (0 : I) < 1 from zero_lt_one)
    (fun _ _ h ↦ hc.mem_toFinset.mpr h)
    (Or.inr ⟨i, q.source, rfl, rfl⟩) (Or.inr ⟨j, q.target, rfl, rfl⟩)
  rw [Path.subpath_zero_one] at h
  exact h


/-- 这里只要能近似极点间的有限长路径，并保持端点，得到有限个赤道交点。
任意次数的回访都允许。 -/
def DenseContacts : Prop :=
  ∀ i j, ∀ q : Path (T.p i) (T.p j), q.length ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
    ∃ r : Path (T.p i) (T.p j), r.length ≤ q.length + ENNReal.ofReal ε ∧
      {t | r t ∈ B.rings}.Finite

/-- 匹配点在剪开曲面中的距离，按两端各半个周长计费。 -/
theorem anchor_bound (hi : Intrinsic X) (hd : B.DenseContacts) (i j : Fin m) :
    dist (B.anchor i) (B.anchor j) ≤ dist (T.p i) (T.p j) + B.half i + B.half j := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨q, hq⟩ := hi.path_lt (show dist (T.p i) (T.p j) <
    dist (T.p i) (T.p j) + ε / 2 by linarith)
  obtain ⟨r, hr, hf⟩ := hd i j q (ne_top_of_lt hq) (ε / 2) (by positivity)
  have h := (B.transfer r hf).trans
    (add_le_add_left (add_le_add_right (hr.trans (add_le_add_left hq.le _)) _) _)
  have ha := B.half_nonneg i
  have hb := B.half_nonneg j
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add ha (by positivity), ← ENNReal.ofReal_add (by positivity) hb] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal (by positivity)] at h'
  linarith

/-- 所有匹配点之间距离的一个同时上界，允许终端集为空。 -/
def spanBound : ℝ := ∑ i, ∑ j, dist (B.anchor i) (B.anchor j)

theorem spanBound_nonneg : 0 ≤ B.spanBound :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg

theorem le_spanBound (i j : Fin m) : dist (B.anchor i) (B.anchor j) ≤ B.spanBound := by
  apply (Finset.single_le_sum (f := fun r ↦ dist (B.anchor i) (B.anchor r))
    (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (f := fun r ↦ ∑ j, dist (B.anchor r) (B.anchor j))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)

/-- 给定连接误差 δ，一次向内推移所用的共同小参数 η。 -/
theorem nudge_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
      ∀ i j, (1 + η) * (dist (B.anchor i) (B.anchor j) + η) ≤
        dist (B.anchor i) (B.anchor j) + δ := by
  have hb := B.spanBound_nonneg
  let η := min 1 (δ / (B.spanBound + 2))
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1 := min_le_left ..
  have h₂ : η * (B.spanBound + 2) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < B.spanBound + 2)).mp (min_le_right ..)
  refine ⟨η, hη, by nlinarith, ?_⟩
  intro i j
  nlinarith [mul_le_mul_of_nonneg_left (B.le_spanBound i j) hη.le]

/-- 向剪开曲面的内部推移，再作粘合映射。短横弧的两个端点
必须来自同一个映射。相应交数另由单弧的局部条件读出。 -/
structure Nudge (p n : Fin k → Fin m) (safe : Set S) (η : ℝ) where
  push : Y → S
  lip : LipschitzWith (1 + η).toNNReal push
  interior : Set.range push ⊆ safe
  cross : ∀ j, Path (push (B.anchor (p j))) (push (B.anchor (n j)))
  small : ∀ j, (cross j).length ≤ ENNReal.ofReal η


variable {p n : Fin k → Fin m} {l : Fin k → ℝ} {safe : Set S} {η δ : ℝ}

theorem pushed_length (N : B.Nudge p n safe η) {u v : Y} (q : Path u v) :
    (q.map N.lip.continuous).length ≤ ENNReal.ofReal (1 + η) * q.length := by
  rw [Path.length_eq_eVariationOn, Path.map_coe, Path.length_eq_eVariationOn]
  exact N.lip.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ q _)

/-- 由局部半球、赤道条件和一次小推移构造所有匹配点的避缝连接。
Y 的内在性只用于匹配点之间，可取任意近距离路径。 -/
theorem connector (hi : Intrinsic X) (hd : B.DenseContacts) (hY : Intrinsic Y)
    (N : B.Nudge p n safe η) (hη : 0 < η)
    (hc : ∀ i j, (1 + η) * (dist (B.anchor i) (B.anchor j) + η) ≤
        dist (B.anchor i) (B.anchor j) + δ) (i j : Fin m) :
    ∃ q : Path (N.push (B.anchor i)) (N.push (B.anchor j)), Set.range q ⊆ safe ∧
      q.length ≤ ENNReal.ofReal (dist (T.p i) (T.p j) + B.half i + B.half j + δ) := by
  obtain ⟨q, hq⟩ := hY.path_lt (show dist (B.anchor i) (B.anchor j) <
    dist (B.anchor i) (B.anchor j) + η by linarith)
  refine ⟨q.map N.lip.continuous, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact N.interior ⟨q t, rfl⟩
  · apply (B.pushed_length N q).trans
    apply (mul_le_mul_of_nonneg_left hq.le (bot_le : (0 : ℝ≥0∞) ≤ _)).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((hc i j).trans (add_le_add_left (B.anchor_bound hi hd i j) _))

/-- 两侧周长与弦的长度相等。单侧缝的帽参与路径切分，不作为图弦。 -/
def corridors (hi : Intrinsic X) (hd : B.DenseContacts) (hY : Intrinsic Y)
    (N : B.Nudge p n safe η) (hη : 0 < η) (hle : η ≤ δ)
    (hc : ∀ i j, (1 + η) * (dist (B.anchor i) (B.anchor j) + η) ≤
        dist (B.anchor i) (B.anchor j) + δ)
    (hp : ∀ j, B.circ (B.code (p j)) = l j)
    (hn : ∀ j, B.circ (B.code (n j)) = l j) :
    Corridors T p n l S δ where
  small := hη.trans_le hle
  half := B.half
  nonneg := B.half_nonneg
  plus j := by rw [half, hp]
  minus j := by rw [half, hn]
  pos i := N.push (B.anchor i)
  safe := safe
  connector := B.connector hi hd hY N hη hc
  cross := N.cross
  short j := (N.small j).trans (ENNReal.ofReal_le_ofReal hle)

end Caps


section FullFamily

variable [MeasurableSpace X] {ν : Measure X} {T : Terminals X (2 * k)}
  {W : ℝ} {F : Finset X} {Z : Construction T ν W F}
  {p n : Fin k → Fin (2 * k)} {l : Fin k → ℝ} {safe : Set S}
  {b : ℕ} (B : Caps T C Y) (P : Output Z p n l)

/-- 统一选误差、领圈推移和正常横弧。全部闭路由同一份局部数据生成。
输出中保留单次穿缝短弧与避缝部分，供局部交数读取。 -/
theorem paid_from_caps (hi : Intrinsic X) (hd : B.DenseContacts) (hY : Intrinsic Y)
    (hpush : ∀ η : ℝ, 0 < η → Nonempty (B.Nudge p n safe η))
    (hp : ∀ j, B.circ (B.code (p j)) = l j)
    (hn : ∀ j, B.circ (B.code (n j)) = l j)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) :
    ∃ (δ η : ℝ) (N : B.Nudge p n safe η) (A : Corridors T p n l S δ)
        (Q : ∀ i, Realized Z A (P.cycle i)),
      0 < η ∧ η ≤ δ ∧ A.safe = safe ∧
      (∀ j, (A.cross j).toContinuousMap = (N.cross j).toContinuousMap) ∧
      ∀ D : Fin k → ℝ, (∀ i, D i ≤ edgeCost Z l (P.mark i)) →
        ∑ i, D i * (Q i).path.length.toReal ≤ 128 * (b : ℝ) * L b ^ 2 := by
  obtain ⟨δ, hδ, hbudget⟩ := choose_tolerance P hb hl
  obtain ⟨η, hη, hle, hc⟩ := B.nudge_scale hδ
  obtain ⟨N⟩ := hpush η hη
  let A := B.corridors hi hd hY N hη hle hc hp hn
  obtain ⟨Q, hQ⟩ := realize_paid P A hb hr hw hw' hl hs hbudget
  exact ⟨δ, η, N, A, Q, hη, hle, rfl, fun _ ↦ rfl, hQ⟩

end FullFamily

end BKP.Tree.Paired
