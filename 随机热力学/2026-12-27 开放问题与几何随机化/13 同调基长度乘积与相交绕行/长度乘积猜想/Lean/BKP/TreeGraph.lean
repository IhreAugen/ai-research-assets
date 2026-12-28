module

public import BKP.Tree
public import BKP.LatticeGraph
public import BKP.Constants

/-!
# 第三节到第五节：把层次树直接构造成加弦多重图

非根节点按“层数、该层完整历史的终端集”编号。每个节点就是进入它的那条
树边的编号。另添一个根，把指定的两两叶对用弦连接。这里验证
`BKP.Lattice.Linked` 与 `BKP.Lattice.TreeCuts`，把图消元证书、弦坐标
和标记边交数与 `BKP.Tree.Construction` 的同一棵树对接。
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped Classical
open BKP.Graph BKP.Lattice

namespace BKP.Tree.Paired

variable {m k : ℕ} {a : ℕ → Fin m → Fin m} {J : ℕ}

/-- 原始树的一条入边，同时给出终点。保留相同终端集在不同层的副本。 -/
abbrev Branch (a : ℕ → Fin m → Fin m) (J : ℕ) :=
  (j : Fin (J + 1)) × ↥(nodes a j.val)

/-- `none` 是所有层上方的根。 -/
abbrev Vertex (a : ℕ → Fin m → Fin m) (J : ℕ) := Option (Branch a J)

/-- 两类边分别为树边和附加弦。 -/
abbrev Edge (a : ℕ → Fin m → Fin m) (J k : ℕ) := Branch a J ⊕ Fin k

def depth (e : Branch a J) : ℕ := e.1.val

def below (e : Branch a J) : Finset (Fin m) := e.2.val

theorem depth_le (e : Branch a J) : depth e ≤ J := Nat.le_of_lt_succ e.1.isLt

theorem below_mem (e : Branch a J) : below e ∈ nodes a (depth e) := e.2.property

theorem branch_ext {u v : Branch a J} (h₁ : depth u = depth v)
    (h₂ : below u = below v) : u = v := by
  obtain ⟨i, C, hc⟩ := u
  obtain ⟨j, D, hd⟩ := v
  have he : i = j := Fin.ext h₁
  subst j
  change C = D at h₂
  subst D
  rfl

/-- 终端 `i` 在第 `j` 层的祖先。 -/
def via (a : ℕ → Fin m → Fin m) (j : Fin (J + 1)) (i : Fin m) : Branch a J :=
  ⟨j, cluster a j.val i, cluster_mem_nodes ..⟩

theorem has_label (e : Branch a J) : ∃ i, i ∈ below e := by
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp (below_mem e)
  exact ⟨i, he ▸ self_mem_cluster a (depth e) i⟩

def rep (e : Branch a J) := Classical.choose (has_label e)

theorem rep_mem (e : Branch a J) : rep e ∈ below e :=
  Classical.choose_spec (has_label e)

theorem below_eq (e : Branch a J) :
    below e = cluster a (depth e) (rep e) :=
  (node_mem_iff (below_mem e)).mp (rep_mem e)

/-- 父顶点。第零层的父顶点是根。 -/
def parent (e : Branch a J) : Vertex a J :=
  if _h : 0 < depth e then
    some (via a ⟨depth e - 1, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (depth_le e))⟩ (rep e))
  else none

def leaf (a : ℕ → Fin m → Fin m) (J : ℕ) (i : Fin m) : Vertex a J :=
  some (via a (Fin.last J) i)

/-- 以 `e` 为入边的子树，作为顶点的一个割集。 -/
def side (e : Branch a J) : Set (Vertex a J) :=
  {v | ∃ u, v = some u ∧ depth e ≤ depth u ∧ below u ⊆ below e}

@[simp] theorem root_not_mem (e : Branch a J) : none ∉ side e := by simp [side]

@[simp] theorem some_mem (e u : Branch a J) :
    some u ∈ side e ↔ depth e ≤ depth u ∧ below u ⊆ below e := by
  constructor
  · rintro ⟨v, hv, h⟩
    have he := Option.some.inj hv
    exact he.symm ▸ h
  · intro h
    exact ⟨u, rfl, h⟩

@[simp] theorem self_in (e : Branch a J) : some e ∈ side e :=
  (some_mem e e).mpr ⟨le_rfl, Finset.Subset.refl _⟩

@[simp] theorem via_mem (e : Branch a J) (j : Fin (J + 1)) (i : Fin m) :
    some (via a j i) ∈ side e ↔ depth e ≤ j.val ∧ i ∈ below e := by
  rw [some_mem]
  change depth e ≤ j.val ∧ cluster a j.val i ⊆ below e ↔ _
  constructor
  · exact fun h ↦ ⟨h.1, h.2 (self_mem_cluster ..)⟩
  · rintro ⟨hj, hi⟩
    refine ⟨hj, ?_⟩
    rw [(node_mem_iff (below_mem e)).mp hi]
    exact cluster_nested a i hj

@[simp] theorem leaf_mem (e : Branch a J) (i : Fin m) :
    leaf a J i ∈ side e ↔ i ∈ below e := by
  rw [leaf, via_mem]
  exact and_iff_right (depth_le e)

@[simp] theorem parent_mem (e u : Branch a J) :
    parent u ∈ side e ↔ depth e < depth u ∧ rep u ∈ below e := by
  unfold parent
  split
  · rw [via_mem]
    simp only
    exact and_congr_left' (by omega)
  · simp [show ¬ depth e < depth u by omega]

@[simp] theorem parent_out (e : Branch a J) : parent e ∉ side e := by simp

/-- 其他任何树边两端同侧。 -/
theorem same_side {e u : Branch a J} (hne : u ≠ e) :
    parent u ∈ side e ↔ some u ∈ side e := by
  rw [parent_mem, some_mem]
  constructor
  · rintro ⟨hl, hmem⟩
    refine ⟨hl.le, ?_⟩
    rw [below_eq u, (node_mem_iff (below_mem e)).mp hmem]
    exact cluster_nested a _ hl.le
  · rintro ⟨hl, hsubset⟩
    have hmem := hsubset (rep_mem u)
    refine ⟨lt_of_le_of_ne hl ?_, hmem⟩
    intro he
    apply hne
    apply branch_ext he.symm
    rw [below_eq u, (node_mem_iff (below_mem e)).mp hmem, he]


/-- 沿树边不变的性质对所有顶点都等价于它在根处的值。 -/
theorem root_equiv (P : Vertex a J → Prop)
    (step : ∀ e : Branch a J, P (parent e) ↔ P (some e)) (v : Vertex a J) :
    P v ↔ P none := by
  have h : ∀ n : ℕ, ∀ b : Branch a J, depth b ≤ n → (P (some b) ↔ P none) := by
    intro n
    induction n with
    | zero =>
      intro b hb
      rw [← step, parent]
      split
      · omega
      · rfl
    | succ n ih =>
      intro b hb
      rw [← step, parent]
      split
      · apply ih
        change depth b - 1 ≤ n
        omega
      · rfl
  cases v with
  | none => rfl
  | some e => exact h _ e le_rfl

/-- 弦从正极点指向负极点。证明不需要先假设无重边。 -/
def graph (a : ℕ → Fin m → Fin m) (J : ℕ) (p n : Fin k → Fin m) :
    Multi (Vertex a J) (Edge a J k) where
  src := Sum.elim parent (leaf a J ∘ p)
  dst := Sum.elim some (leaf a J ∘ n)

def chord (a : ℕ → Fin m → Fin m) (J : ℕ) (k : ℕ) : Fin k → Edge a J k :=
  Sum.inr

theorem chord_injective : Function.Injective (chord a J k) := fun _ _ h ↦ Sum.inr.inj h

@[simp] theorem branch_not_chord (e : Branch a J) :
    Sum.inl e ∉ Set.range (chord a J k) := by simp [chord]

theorem obtain_branch {e : Edge a J k} (h : e ∉ Set.range (chord a J k)) :
    ∃ u, e = Sum.inl u := by
  cases e with
  | inl e => exact ⟨e, rfl⟩
  | inr i => exact False.elim (h ⟨i, rfl⟩)

theorem linked (a : ℕ → Fin m → Fin m) (J : ℕ) (p n : Fin k → Fin m) :
    Linked (graph a J p n) (chord a J k) := by
  intro P h i hi
  have step : ∀ e : Branch a J, P (parent e) ↔ P (some e) :=
    fun e ↦ h _ (branch_not_chord e)
  exact (root_equiv P step _).mpr ((root_equiv P step _).mp hi)


theorem cut_isolated (p n : Fin k → Fin m) (e : Branch a J) :
    splitBy (side e) ((graph a J p n).src (Sum.inl e)) ((graph a J p n).dst (Sum.inl e)) ∧
      ∀ u, u ≠ Sum.inl e → u ∉ Set.range (chord a J k) →
        ¬ splitBy (side e) ((graph a J p n).src u) ((graph a J p n).dst u) := by
  refine ⟨Or.inr ⟨parent_out e, self_in e⟩, ?_⟩
  intro u hne hfree
  obtain ⟨v, rfl⟩ := obtain_branch hfree
  have h := same_side (e := e) (u := v) (fun he ↦ hne (congrArg Sum.inl he))
  rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
  · exact hr (h.mp hl)
  · exact hl (h.mpr hr)

theorem treeCuts (a : ℕ → Fin m → Fin m) (J : ℕ) (p n : Fin k → Fin m) :
    TreeCuts (graph a J p n) (chord a J k) := by
  intro e he
  obtain ⟨u, rfl⟩ := obtain_branch he
  exact ⟨side u, cut_isolated p n u⟩

/-- 加弦后的有理秩恰为弦数。 -/
theorem graph_rank (a : ℕ → Fin m → Fin m) (J : ℕ) (p n : Fin k → Fin m) :
    (graph a J p n).rank = k :=
  (rank_eq_chords _ _ chord_injective (linked a J p n) (treeCuts a J p n)).trans
    (Fintype.card_fin k)

/-- 同一图的整圈群也具有秩 `k`。 -/
theorem graph_rank_int (a : ℕ → Fin m → Fin m) (J : ℕ) (p n : Fin k → Fin m) :
    Module.finrank ℤ (graph a J p n).cyclesZ = k :=
  (integer_rank_eq_chords _ _ chord_injective (linked a J p n) (treeCuts a J p n)).trans
    (Fintype.card_fin k)


/-! ## 由开集或缝给出标记边的模二行 -/

open Matrix

/-- 树边按两端极点的分离情况编码。弦按标准基编码。 -/
def dualRow (p n : Fin k → Fin m) : Edge a J k → Fin k → ZMod 2
  | .inl e => seamCode (↑(below e)) p n
  | .inr i => fun j ↦ if i = j then 1 else 0

theorem mark_code (p n : Fin k → Fin m) (e : Edge a J k) :
    MarkCode (graph a J p n).src (graph a J p n).dst (chord a J k) e
      (dualRow p n e) := by
  cases e with
  | inr i => exact Or.inl ⟨i, rfl, fun _ ↦ rfl⟩
  | inl e =>
    have h := cut_isolated p n e
    refine Or.inr ⟨side e, branch_not_chord e, h.1, h.2, ?_⟩
    funext i
    simp [dualRow, seamCode, bit, graph, chord]

def dualMatrix (p n : Fin k → Fin m) (mark : Fin k → Edge a J k) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i ↦ dualRow p n (mark i)

section Code

variable (p n : Fin k → Fin m) {d c : Edge a J k → ℝ} {A : ℝ}
    (P : Certificate (graph a J p n).space d c A univ k)

/-- 使用实际消元得到的圈和标记边。弦坐标整矩阵可逆，模二交数为单位上三角。 -/
theorem integral_and_triangular :
    ∃ C : Matrix (Fin k) (Fin k) ℤ, IsUnit C ∧
      (∀ i j, (C i j : ℚ) = P.cycle i (chord a J k j)) ∧
      (modTwo C * (dualMatrix p n P.mark)ᵀ).IsUpperTriangular ∧
      ∀ i, (modTwo C * (dualMatrix p n P.mark)ᵀ) i i = 1 :=
  certificate_triangular _ _ chord_injective (linked a J p n) P _
    (fun i ↦ mark_code p n (P.mark i))

theorem parity_triangular :
    (chordParity _ P (chord a J k) * (dualMatrix p n P.mark)ᵀ).IsUpperTriangular ∧
      ∀ i, (chordParity _ P (chord a J k) * (dualMatrix p n P.mark)ᵀ) i i = 1 :=
  certificate_parity _ _ chord_injective (linked a J p n) P _
    (fun i ↦ mark_code p n (P.mark i))

end Code

/-- 按层再按节点求和，与对整棵树的边求和一致。 -/
theorem sum_branches (a : ℕ → Fin m → Fin m) (J : ℕ)
    (f : ℕ → Finset (Fin m) → ℝ) :
    (∑ e : Branch a J, f (depth e) (below e)) =
      ∑ j ∈ Finset.range (J + 1), ∑ C ∈ nodes a j, f j C := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun j ↦ ∑ C ∈ nodes a j, f j C)]
  refine Finset.sum_congr rfl ?_
  intro j _
  change (∑ C : ↥(nodes a j.val), f j.val C.val) = _
  exact Finset.sum_attach _ _

section Measured

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) (p n : Fin k → Fin m)

/-- 使用实际开集判断极点归属，所得行与图的割完全一致。 -/
theorem dualRow_domain (e : Branch Z.a T.J) :
    dualRow p n (Sum.inl e) =
      seamCode (Z.domain (depth e) (below e)) (T.p ∘ p) (T.p ∘ n) := by
  funext i
  simp [dualRow, seamCode, bit, Z.terminal_iff (depth_le e) (below_mem e)]

/-- 构造最细层的叶子与终端一一对应。 -/
theorem leaf_injective : Function.Injective (leaf Z.a T.J) := by
  intro i j h
  have he := congrArg below (Option.some.inj h)
  change cluster Z.a T.J i = cluster Z.a T.J j at he
  simpa only [Z.leaves, Finset.singleton_inj] using he


/-- 两类边的长度。 -/
def edgeLen (l : Fin k → ℝ) : Edge Z.a T.J k → ℝ :=
  Sum.elim (fun e ↦ 4 * radius T.R (depth e)) l

/-- 两类边的费用。树边使用动后实际边界的带权测度。 -/
def edgeCost (l : Fin k → ℝ) : Edge Z.a T.J k → ℝ :=
  Sum.elim (fun e ↦ ν.real (frontier (Z.domain (depth e) (below e)))) l

theorem edgeLen_pos {l : Fin k → ℝ} (hl : ∀ i, 0 < l i) (e : Edge Z.a T.J k) :
    0 < edgeLen Z l e := by
  cases e with
  | inl e => exact mul_pos (by norm_num) (radius_pos T.positive (depth e))
  | inr i => exact hl i

theorem edgeCost_nonneg {l : Fin k → ℝ} (hl : ∀ i, 0 < l i) (e : Edge Z.a T.J k) :
    0 ≤ edgeCost Z l e := by
  cases e with
  | inl e => exact measureReal_nonneg
  | inr i => exact (hl i).le

theorem cost_split (l : Fin k → ℝ) :
    (∑ e, edgeLen Z l e * edgeCost Z l e) =
      (∑ j ∈ Finset.range (T.J + 1), ∑ C ∈ nodes Z.a j,
        (4 * radius T.R j) * ν.real (frontier (Z.domain j C))) + ∑ i, l i ^ 2 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · exact sum_branches Z.a T.J (fun j C ↦
      (4 * radius T.R j) * ν.real (frontier (Z.domain j C)))
  · simp [edgeLen, edgeCost, sq]

/-- 此处的圈向量、标记、长度与费用始终取自这棵树和所加的弦。 -/
abbrev Output (l : Fin k → ℝ) :=
  Certificate (graph Z.a T.J p n).space (edgeLen Z l) (edgeCost Z l)
    (2 * logFactor k) univ k

theorem certificate {l : Fin k → ℝ} (hl : ∀ i, 0 < l i) :
    Nonempty (Output Z p n l) :=
  certificate_of_chords _ _ chord_injective (linked Z.a T.J p n)
    (treeCuts Z.a T.J p n) _ _ (edgeLen_pos Z hl) (edgeCost_nonneg Z hl)

end Measured

section Budget

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {ν : Measure X} {T : Terminals X (2 * k)} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) {b : ℕ} {l : Fin k → ℝ}

/-- 全图的式 (11)。 -/
theorem cost_bound (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W)
    (hw' : W ≤ 21 / 10 * (b : ℝ)) (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) :
    ∑ e, edgeLen Z l e * edgeCost Z l e ≤ 56 * (b : ℝ) * L b := by
  rw [cost_split]
  refine BKP.graph_budget hb hr hw hw' Z.budget ?_
  calc
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [hl i, hs i]
    _ = k := by simp

/-- 将原稿中的 112 直接传给收尾的配对均值不等式。包括无弦的情形。 -/
theorem paid_cycles {p n : Fin k → Fin (2 * k)}
    (P : Output Z p n l) (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W)
    (hw' : W ≤ 21 / 10 * (b : ℝ)) (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) :
    ∑ i, Graph.length (edgeLen Z l) (P.cycle i) * edgeCost Z l (P.mark i) ≤
      112 * (b : ℝ) * L b ^ 2 := by
  have hL : 0 ≤ logFactor k ∧ logFactor k ≤ L b := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]
      simpa [logFactor] using (L_pos hb).le
    · exact ⟨(L_pos h).le, L_mono h (by omega)⟩
  have hpos := L_pos hb
  calc
    _ ≤ 2 * logFactor k * ∑ e, edgeLen Z l e * edgeCost Z l e := P.cost
    _ ≤ 2 * logFactor k * (56 * (b : ℝ) * L b) :=
      mul_le_mul_of_nonneg_left (cost_bound Z hb hr hw hw' hl hs)
        (mul_nonneg (by norm_num) hL.1)
    _ ≤ 2 * L b * (56 * (b : ℝ) * L b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.2 (by norm_num)) (by positivity)
    _ = _ := by ring

end Budget


/-! ## 从支撑上的有向单位流提取弦的循环次序

下文按树边的割定义任意两个顶点的树距。逐次取一条当前顶点上
流出的边。经过树边时，以三角不等式累计走过的树距。经过弦时，
用叶间距离界结清上一个树段。到达终点即停，极小支撑保证没有
其他闭流被遗漏。这样无需在几何曲面上先指定内节点的位置。
-/

section Distances

/-- 任意两个树顶点之间的割距离。 -/
def treeDist (R : ℝ) (u v : Vertex a J) : ℝ :=
  ∑ e : Branch a J, if splitBy (side e) u v then 4 * radius R (depth e) else 0

@[simp] theorem treeDist_self (R : ℝ) (u : Vertex a J) : treeDist R u u = 0 := by
  simp [treeDist, splitBy]

theorem treeDist_symm (R : ℝ) (u v : Vertex a J) : treeDist R u v = treeDist R v u := by
  unfold treeDist
  apply Finset.sum_congr rfl
  intro e _
  rw [show splitBy (side e) u v ↔ splitBy (side e) v u by unfold splitBy; tauto]

theorem treeDist_triangle {R : ℝ} (hR : 0 < R) (u v w : Vertex a J) :
    treeDist R u w ≤ treeDist R u v + treeDist R v w := by
  unfold treeDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h : 0 ≤ 4 * radius R (depth e) := mul_nonneg (by norm_num) (radius_pos hR _).le
  by_cases hu : u ∈ side e <;> by_cases hv : v ∈ side e <;> by_cases hw : w ∈ side e <;>
    simp [splitBy, hu, hv, hw] <;> linarith

theorem treeDist_branch (R : ℝ) (e : Branch a J) :
    treeDist R (parent e) (some e) = 4 * radius R (depth e) := by
  rw [treeDist, Finset.sum_eq_single e]
  · simp [splitBy]
  · intro u _ hne
    simp only [splitBy, same_side hne.symm]
    simp
  · simp

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F)

theorem terminal_distance (i j : Fin m) :
    dist (T.p i) (T.p j) ≤ treeDist T.R (leaf Z.a T.J i) (leaf Z.a T.J j) := by
  apply (Z.distance i j).trans
  rw [← sum_branches Z.a T.J (fun h C ↦ edgeLengthOnPath T.R h i j C), treeDist]
  refine le_of_eq <| Finset.sum_congr rfl ?_
  intro e _
  simp only [edgeLengthOnPath, splitBy, leaf_mem, and_comm (a := _ ∉ _)]

end Distances

section Flow

/-- 单位流给定弦在行走中的入口。 -/
def enter (p n : Fin k → Fin m) (x : Vec (Edge a J k)) (i : Fin k) :=
  if x (chord a J k i) = 1 then p i else n i

/-- 单位流给定弦在行走中的出口。 -/
def leave (p n : Fin k → Fin m) (x : Vec (Edge a J k)) (i : Fin k) :=
  if x (chord a J k i) = 1 then n i else p i

/-- 给出任意边的实际有向起点。 -/
def srcFlow (p n : Fin k → Fin m) (x : Vec (Edge a J k)) (e : Edge a J k) :=
  if x e = 1 then (graph a J p n).src e else (graph a J p n).dst e

/-- 给出任意边的实际有向终点。 -/
def dstFlow (p n : Fin k → Fin m) (x : Vec (Edge a J k)) (e : Edge a J k) :=
  if x e = 1 then (graph a J p n).dst e else (graph a J p n).src e

variable {x : Vec (Edge a J k)} (p n : Fin k → Fin m)

@[simp] theorem src_chord (i : Fin k) :
    srcFlow p n x (chord a J k i) = leaf a J (enter p n x i) := by
  by_cases h : x (chord a J k i) = 1 <;> simp [srcFlow, enter, h] <;> rfl

@[simp] theorem dst_chord (i : Fin k) :
    dstFlow p n x (chord a J k i) = leaf a J (leave p n x i) := by
  by_cases h : x (chord a J k i) = 1 <;> simp [dstFlow, leave, h] <;> rfl

theorem branch_flow (R : ℝ) (e : Branch a J) :
    treeDist R (srcFlow p n x (.inl e)) (dstFlow p n x (.inl e)) = 4 * radius R (depth e) := by
  simp only [srcFlow, dstFlow, graph, Sum.elim_inl]
  split
  · exact treeDist_branch R e
  · rw [treeDist_symm, treeDist_branch]

theorem col_flow (hx : Signed x) {e : Edge a J k} (he : e ∈ edges x) :
    x e • (graph a J p n).col e = atOne (srcFlow p n x e) - atOne (dstFlow p n x e) := by
  rcases (hx e).resolve_left (mem_edges.mp he) with h | h <;>
    norm_num [srcFlow, dstFlow, Multi.col, h]

end Flow


section Peeling

variable (p n : Fin k → Fin m) {x : Vec (Edge a J k)}

/-- 带方向的端点和。 -/
def net (x : Vec (Edge a J k)) (s : Finset (Edge a J k)) : Vec (Vertex a J) :=
  ∑ e ∈ s, x e • (graph a J p n).col e

theorem net_insert (hx : Signed x) {s : Finset (Edge a J k)} {e : Edge a J k}
    (he : e ∈ edges x) (h : e ∉ s) :
    net p n x (insert e s) =
      atOne (srcFlow p n x e) - atOne (dstFlow p n x e) + net p n x s := by
  rw [net, Finset.sum_insert h, col_flow p n hx he]
  rfl

theorem net_support (hx : x ∈ (graph a J p n).space) :
    net p n x (edges x) = 0 := by
  rw [net, Finset.sum_subset (Finset.subset_univ _)]
  · exact hx
  · intro i _ hi
    simp at hi
    simp [hi]

theorem circuit_support (hx : Circuit (graph a J p n).space x)
    {s : Finset (Edge a J k)} (hs : s ⊆ edges x) (hne : s.Nonempty)
    (hclosed : net p n x s = 0) : s = edges x := by
  let y : Vec (Edge a J k) := fun e ↦ if e ∈ s then x e else 0
  have he : edges y = s := by
    ext e
    by_cases h : e ∈ s
    · simp [y, h, mem_edges.mp (hs h)]
    · simp [y, h]
  have hmem : y ∈ (graph a J p n).space := by
    change (graph a J p n).boundary y = 0
    rw [Multi.boundary_apply, ← Finset.sum_subset (Finset.subset_univ s)]
    · apply Eq.trans _ hclosed
      exact Finset.sum_congr rfl fun e h ↦ by simp [y, h]
    · intro e _ h
      simp [y, h]
  by_contra hne'
  have hlt : edges y ⊂ edges x := by rw [he]; exact Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne'⟩
  obtain ⟨i, hi⟩ := hne
  have hiy : i ∈ edges y := he.symm ▸ hi
  exact (mem_edges.mp hiy) (congrFun (hx.minimal y hmem hlt) i)

/-- 去掉一条已走的边，新的端点和只记录剩下的行程。 -/
theorem net_erase (hx : Signed x) {s : Finset (Edge a J k)}
    (hs : s ⊆ edges x) {e : Edge a J k} (he : e ∈ s)
    {v : Vertex a J} (hu : net p n x s = atOne (srcFlow p n x e) - atOne v) :
    net p n x (s.erase e) = atOne (dstFlow p n x e) - atOne v := by
  have h := net_insert p n hx (hs he) (Finset.notMem_erase e s)
  rw [Finset.insert_erase he, hu] at h
  exact add_left_cancel (h.symm.trans (sub_add_sub_cancel _ _ _).symm)

/-- 起点异于终点时，有正流出的边。 -/
theorem outgoing (hx : Signed x) {s : Finset (Edge a J k)} (hs : s ⊆ edges x)
    {u v : Vertex a J} (hne : u ≠ v) (hbal : net p n x s = atOne u - atOne v) :
    ∃ e ∈ s, srcFlow p n x e = u := by
  by_contra! hh
  have hu := congrFun hbal u
  simp only [net, Finset.sum_apply, Pi.sub_apply, atOne_self, atOne_ne hne.symm] at hu
  have hle : (∑ e ∈ s, (x e • (graph a J p n).col e) u) ≤ 0 := by
    refine Finset.sum_nonpos fun e he ↦ ?_
    rw [col_flow p n hx (hs he), Pi.sub_apply, atOne_ne (hh e he)]
    simp only [atOne]
    split <;> norm_num
  linarith

end Peeling


section Ordering

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) (p n : Fin k → Fin m)
  {x : Vec (Edge Z.a T.J k)} (l : Fin k → ℝ)

/-- 给定行走次序，从极点 i 出发，依次穿过有向弦，最后回到指定的极点 t。
只累计极点间距离与每条弦的费用 l，尚未引入几何误差。 -/
def fare (x : Vec (Edge Z.a T.J k)) (t : Fin m) : List (Fin k) → Fin m → ℝ
  | [], i => dist (T.p i) (T.p t)
  | j :: r, i => dist (T.p i) (T.p (enter p n x j)) + l j +
        fare x t r (leave p n x j)

/-- 从 u 起走到终端 t 时取出使用的子支撑和按经过次序排列的弦。
最初一段先以叶 i 到 u 的树距记账，因此归纳过程中允许 u 为内节点。 -/
theorem ordered_segment (hx : Signed x) (s : Finset (Edge Z.a T.J k))
    (hs : s ⊆ edges x) (u : Vertex Z.a T.J) (t : Fin m)
    (hbal : net p n x s = atOne u - atOne (leaf Z.a T.J t)) :
    ∃ D ⊆ s, net p n x D = atOne u - atOne (leaf Z.a T.J t) ∧
      ∃ r : List (Fin k), r.Nodup ∧ (∀ j, j ∈ r ↔ chord Z.a T.J k j ∈ D) ∧
      ∀ i, fare Z p n l x t r i ≤
        treeDist T.R (leaf Z.a T.J i) u + ∑ e ∈ D, edgeLen Z l e := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases heq : u = leaf Z.a T.J t
    · subst u
      refine ⟨∅, Finset.empty_subset _, by simp [net], [], List.nodup_nil,
        fun _ ↦ by simp, fun i ↦ ?_⟩
      simpa only [fare, Finset.sum_empty, add_zero] using terminal_distance Z i t
    obtain ⟨e, he, hau⟩ := outgoing p n hx hs heq hbal
    subst u
    have hnext := net_erase p n hx hs he hbal
    obtain ⟨D, hD, hnet, r, hn, hr, hfee⟩ :=
      ih _ (Finset.erase_ssubset he) ((Finset.erase_subset e s).trans hs) _ hnext
    have hf : e ∉ D := fun h ↦ Finset.notMem_erase e s (hD h)
    refine ⟨insert e D, Finset.insert_subset he (hD.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [net_insert p n hx (hs he) hf, hnet, sub_add_sub_cancel]
    cases e with
    | inl b =>
      refine ⟨r, hn, fun j ↦ ?_, fun i ↦ ?_⟩
      · rw [hr, Finset.mem_insert]
        simp [chord]
      · rw [Finset.sum_insert hf]
        have h := treeDist_triangle T.positive (leaf Z.a T.J i)
          (srcFlow p n x (.inl b)) (dstFlow p n x (.inl b))
        rw [branch_flow] at h
        have hb : edgeLen Z l (.inl b) = 4 * radius T.R (depth b) := rfl
        rw [hb]
        exact (hfee i).trans (by linarith)
    | inr j =>
      change chord Z.a T.J k j ∉ D at hf
      refine ⟨j :: r, List.nodup_cons.mpr ⟨fun h ↦ hf ((hr j).mp h), hn⟩,
        fun c ↦ ?_, fun i ↦ ?_⟩
      · rw [List.mem_cons, hr, Finset.mem_insert]
        simp [chord]
      · have h := hfee (leave p n x j)
        rw [show Sum.inr j = chord Z.a T.J k j from rfl, dst_chord, treeDist_self, zero_add] at h
        rw [show Sum.inr j = chord Z.a T.J k j from rfl, src_chord, Finset.sum_insert hf, fare]
        rw [show edgeLen Z l (chord Z.a T.J k j) = l j from rfl]
        linarith [terminal_distance Z i (enter p n x j)]


/-- 原稿配对引理中每一个图圈的弦序列。首弦给定闭路的起始极点。
计费已经只含极点间的原空间距离与用过的缝长。 -/
theorem ordered_circuit (hx : Circuit (graph Z.a T.J p n).space x) :
    ∃ (j : Fin k) (r : List (Fin k)), (j :: r).Nodup ∧
      (∀ h, h ∈ j :: r ↔ x (chord Z.a T.J k h) ≠ 0) ∧
      fare Z p n l x (enter p n x j) (j :: r) (enter p n x j) ≤
        Graph.length (edgeLen Z l) x := by
  obtain ⟨j, hj⟩ : ∃ j, x (chord Z.a T.J k j) ≠ 0 := by
    by_contra! h
    exact hx.ne (zero_of_chord_zero _ _ (treeCuts Z.a T.J p n) x hx.mem h)
  let e := chord Z.a T.J k j
  have he : e ∈ edges x := mem_edges.mpr hj
  have hnext : net p n x ((edges x).erase e) =
      atOne (leaf Z.a T.J (leave p n x j)) - atOne (leaf Z.a T.J (enter p n x j)) := by
    have h := net_erase p n hx.signs (Finset.Subset.refl _) he
      (v := srcFlow p n x e) (by rw [net_support p n hx.mem, sub_self])
    simpa only [e, src_chord, dst_chord] using h
  obtain ⟨D, hD, hnet, r, hn, hr, hfee⟩ :=
    ordered_segment Z p n l hx.signs _ (Finset.erase_subset _ _) _ _ hnext
  have hf : e ∉ D := fun h ↦ Finset.notMem_erase e (edges x) (hD h)
  have hall : insert e D = edges x := by
    apply circuit_support p n hx (Finset.insert_subset he (hD.trans (Finset.erase_subset _ _)))
      (Finset.insert_nonempty _ _)
    rw [net_insert p n hx.signs he hf, hnet]
    simp only [e, src_chord, dst_chord, sub_add_sub_cancel, sub_self]
  refine ⟨j, r, List.nodup_cons.mpr ⟨fun h ↦ hf ((hr j).mp h), hn⟩, fun i ↦ ?_, ?_⟩
  · rw [List.mem_cons, hr, ← mem_edges, ← hall, Finset.mem_insert]
    simp [e, chord]
  · have h := hfee (leave p n x j)
    rw [treeDist_self, zero_add] at h
    rw [Graph.length, ← hall, Finset.sum_insert hf, fare, dist_self, zero_add]
    exact add_le_add_right h (l j)

end Ordering


end BKP.Tree.Paired
