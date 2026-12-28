module

public import BKP.TreeGraph
public import BKP.Intrinsic
public import BKP.Assembly

/-!
# 第五节的配对引理：循弦连接真实路径

树的内节点没有指定的曲面位置。`ordered_circuit` 从实际的整圈支撑
给出带方向的弦序列，只在连续两条弦之间连接。以下证明把几何问题
局部化到单个帽、单次推移和跨一条缝的短弧，明确保留相应的几何输入。

链计算在原稿模二和整数两种系数上共用。同一条环路先给出相对链等式。
再给定局部交数的线性读数时，得到带方向的交数公式。
-/

@[expose] public noncomputable section

open Finset MeasureTheory BKP.Graph BKP.Singular
open scoped Classical ENNReal

namespace BKP.Tree.Paired

variable {m k : ℕ}

/-! ## 相对链和短弧 -/

section Relative
variable {S : Type*} [TopologicalSpace S]
  (R : Type*) [CommRing R] (U : Set S)

/-- 由完全落在避缝区域的路径所生成的子模，已除去三角形的边界。 -/
def away : Submodule R (ChainsMod R S) :=
  Submodule.span R {v | ∃ (x y : S) (q : Path x y),
    Set.range q ⊆ U ∧ v = edge R q.toContinuousMap}

abbrev Relative := ChainsMod R S ⧸ away R U

/-- 把一条开路径映到相对链。 -/
def trace {x y : S} (q : Path x y) : Relative R U :=
  (away R U).mkQ (edge R q.toContinuousMap)

theorem trace_zero {x y : S} (q : Path x y) (hq : Set.range q ⊆ U) :
    trace R U q = 0 := by
  rw [trace, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x, y, q, hq, rfl⟩

theorem trace_trans {x y z : S} (q : Path x y) (r : Path y z) :
    trace R U (q.trans r) = trace R U q + trace R U r := by
  simp only [trace, BKP.Singular.join, map_add]

theorem trace_symm {x y : S} (q : Path x y) :
    trace R U q.symm = -trace R U q := by
  simp only [trace, BKP.Singular.reverse, map_neg]

/-- 绝对同调到相对链的自然映射。 -/
def forgetAway : H1 R S →ₗ[R] Relative R U :=
  (away R U).mkQ.comp (cyclesMod R S).subtype

theorem forget_loop {x : S} (q : Path x x) :
    forgetAway R U (loopClass R q) = trace R U q := rfl

end Relative

section Geometry

variable {X S : Type*} [PseudoMetricSpace X] [MetricSpace S]

/-- 单次几何操作需要的数据。`pos` 是缝两侧略向内推的匹配点。
每次连接只支付两个端点各自的一半周长，单次路径误差是 δ。
后文由帽的几何数据构造此结构，不把整个图圈的实现当作输入。 -/
structure Corridors (T : Terminals X m) (p n : Fin k → Fin m)
    (l : Fin k → ℝ) (S : Type*) [MetricSpace S] (δ : ℝ) where
  small : 0 < δ
  half : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ half i
  plus : ∀ j, half (p j) = l j / 2
  minus : ∀ j, half (n j) = l j / 2
  pos : Fin m → S
  safe : Set S
  connector : ∀ i j, ∃ q : Path (pos i) (pos j),
    Set.range q ⊆ safe ∧ q.length ≤
      ENNReal.ofReal (dist (T.p i) (T.p j) + half i + half j + δ)
  cross : ∀ j, Path (pos (p j)) (pos (n j))
  short : ∀ j, (cross j).length ≤ ENNReal.ofReal δ

variable {T : Terminals X m} {p n : Fin k → Fin m} {l : Fin k → ℝ} {δ : ℝ}
  (A : Corridors T p n l S δ) {a : ℕ → Fin m → Fin m} {J : ℕ}
  (x : Vec (Edge a J k))

theorem half_add (j : Fin k) :
    A.half (leave p n x j) + A.half (enter p n x j) = l j := by
  unfold leave enter
  split <;> rw [A.plus, A.minus] <;> ring

/-- 有向穿缝在相对链中的值。 -/
def oriented (R : Type*) [CommRing R] (j : Fin k) : Relative R A.safe :=
  if x (chord a J k j) = 1 then trace R A.safe (A.cross j) else -trace R A.safe (A.cross j)

theorem traverse (j : Fin k) :
    ∃ q : Path (A.pos (enter p n x j)) (A.pos (leave p n x j)),
      q.length ≤ ENNReal.ofReal δ ∧
      ∀ (R : Type) [CommRing R], trace R A.safe q = oriented A x R j := by
  by_cases h : x (chord a J k j) = 1
  · refine ⟨(A.cross j).cast (by simp [enter, h]) (by simp [leave, h]), A.short j, ?_⟩
    intro R _
    change trace R A.safe (A.cross j) = _
    rw [oriented, ite_eq_left h]
  · refine ⟨(A.cross j).symm.cast (by simp [enter, h]) (by simp [leave, h]),
      (Path.length_symm _).le.trans (A.short j), ?_⟩
    intro R _
    change trace R A.safe (A.cross j).symm = _
    rw [oriented, ite_eq_right h, trace_symm]

end Geometry


section Realization

variable {X S : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [MetricSpace S]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) {p n : Fin k → Fin m} {l : Fin k → ℝ} {δ : ℝ}
  (A : Corridors T p n l S δ) (x : Vec (Edge Z.a T.J k))

theorem fare_nonneg (hl : ∀ j, 0 ≤ l j) (t : Fin m) (r : List (Fin k)) (i : Fin m) :
    0 ≤ fare Z p n l x t r i := by
  induction r generalizing i with
  | nil => exact dist_nonneg
  | cons j r ih =>
    rw [fare]
    exact add_nonneg (add_nonneg dist_nonneg (hl j)) (ih _)

/-- 一个未闭合的行程留有两个端点的半周长调整费用。
弦列表中每添一项，就多一次避缝连接和一次跨缝。 -/
theorem realize_segment (t : Fin m) (r : List (Fin k)) (hn : r.Nodup) (i : Fin m) :
    ∃ q : Path (A.pos i) (A.pos t),
      q.length ≤ ENNReal.ofReal (fare Z p n l x t r i + A.half i + A.half t +
        (2 * (r.length : ℝ) + 1) * δ) ∧
      ∀ (R : Type) [CommRing R], trace R A.safe q =
        ∑ j ∈ r.toFinset, oriented A x R j := by
  induction r generalizing i with
  | nil =>
    obtain ⟨q, hq, hlen⟩ := A.connector i t
    exact ⟨q, by simpa [fare] using hlen,
      fun R _ ↦ by simp [trace_zero R A.safe q hq]⟩
  | cons j r ih =>
    obtain ⟨hf, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨q, hq, hlen⟩ := A.connector i (enter p n x j)
    obtain ⟨u, hu, hcross⟩ := traverse A x j
    obtain ⟨v, hv, htail⟩ := ih hn' (leave p n x j)
    refine ⟨q.trans (u.trans v), ?_, ?_⟩
    · rw [Path.length_trans, Path.length_trans]
      apply (add_le_add hlen (add_le_add hu hv)).trans
      have hl : ∀ j, 0 ≤ l j := fun j ↦ by
        rw [← half_add A x j]
        exact add_nonneg (A.nonneg _) (A.nonneg _)
      have h₁ := A.small
      have h₂ := A.nonneg i
      have h₃ := A.nonneg (enter p n x j)
      have h₄ := A.nonneg (leave p n x j)
      have h₅ := A.nonneg t
      have h₆ := fare_nonneg Z x hl (p := p) (n := n) t r (leave p n x j)
      rw [← ENNReal.ofReal_add h₁.le (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [fare, List.length_cons, Nat.cast_add, Nat.cast_one, ← half_add A x j]
      exact le_of_eq (by ring)
    · intro R _
      rw [trace_trans, trace_trans, trace_zero R A.safe _ hq, zero_add, hcross, htail,
        List.toFinset_cons, Finset.sum_insert (by simpa)]


/-- 未被使用的缝贡献为零，反向穿过时取负号。 -/
def contribution (R : Type*) [CommRing R] (j : Fin k) : Relative R A.safe :=
  if x (chord Z.a T.J k j) = 0 then 0 else oriented A x R j

/-- 同一条闭路径在任意小交换环中具有指定的相对链。
这条结论没有引入任何曲面交数公理。 -/
structure Realized where
  start : S
  path : Path start start
  length : path.length ≤ ENNReal.ofReal
    (Graph.length (edgeLen Z l) x + 2 * (k : ℝ) * δ)
  relative_eq : ∀ (R : Type) [CommRing R], forgetAway R A.safe (loopClass R path) =
    ∑ j, contribution Z A x R j

theorem realize_circuit (hx : Circuit (graph Z.a T.J p n).space x) :
    Nonempty (Realized Z A x) := by
  obtain ⟨j, r, hn, hm, hcost⟩ := ordered_circuit Z p n l hx
  obtain ⟨u, hu, hcross⟩ := traverse A x j
  obtain ⟨v, hv, htail⟩ := realize_segment Z A x (enter p n x j) r
    (List.nodup_cons.mp hn).2 (leave p n x j)
  refine ⟨⟨A.pos (enter p n x j), u.trans v, ?_, ?_⟩⟩
  · rw [Path.length_trans]
    apply (add_le_add hu hv).trans
    have hl : ∀ j, 0 ≤ l j := fun j ↦ by
      rw [← half_add A x j]
      exact add_nonneg (A.nonneg _) (A.nonneg _)
    have hδ := A.small
    have h₁ := A.nonneg (leave p n x j)
    have h₂ := A.nonneg (enter p n x j)
    have h₃ := fare_nonneg Z x hl (p := p) (n := n) (enter p n x j) r (leave p n x j)
    have hcard : (r.length : ℝ) + 1 ≤ (k : ℝ) := by
      have hc := Finset.card_le_univ (j :: r).toFinset
      rw [List.toFinset_card_of_nodup hn, List.length_cons, Fintype.card_fin] at hc
      exact_mod_cast hc
    rw [← ENNReal.ofReal_add hδ.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [fare, dist_self, zero_add] at hcost
    linarith [half_add A x j, mul_le_mul_of_nonneg_right hcard hδ.le]
  · intro R _
    have hne : j ∉ r.toFinset := by simpa using (List.nodup_cons.mp hn).1
    rw [forget_loop, trace_trans, hcross, htail, ← Finset.sum_insert hne,
      ← List.toFinset_cons]
    rw [← Finset.sum_subset (Finset.subset_univ (j :: r).toFinset)
      (f := contribution Z A x R)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [contribution, ite_eq_right ((hm i).mp (List.mem_toFinset.mp hi))]
    · intro i _ hi
      have hz : x (chord Z.a T.J k i) = 0 :=
        by_contra fun h ↦ hi (List.mem_toFinset.mpr ((hm i).mpr h))
      rw [contribution, ite_eq_left hz]

end Realization


section Reading
variable {X S : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [MetricSpace S]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin m} {l : Fin k → ℝ} {δ : ℝ}
  {A : Corridors T p n l S δ} {x : Vec (Edge Z.a T.J k)}

/-- 把横穿第 j 条缝的短弧用避缝的路径闭合。 -/
def Corridors.single (A : Corridors T p n l S δ) (j : Fin k) :
    Path (A.pos (p j)) (A.pos (p j)) :=
  (A.cross j).trans (Classical.choose (A.connector (n j) (p j)))

omit [MeasurableSpace X] in
theorem Corridors.single_trace (A : Corridors T p n l S δ) (j : Fin k)
    (R : Type) [CommRing R] :
    forgetAway R A.safe (loopClass R (A.single j)) = trace R A.safe (A.cross j) := by
  rw [forget_loop, Corridors.single, trace_trans, trace_zero R A.safe _
    (Classical.choose_spec (A.connector (n j) (p j))).1, add_zero]

/-- 有向弦流由单位有理数转换到给定的系数环。 -/
def coefficient {a : ℕ → Fin m → Fin m} {J : ℕ}
    (R : Type) [CommRing R] (x : Vec (Edge a J k)) (j : Fin k) : R :=
  if x (chord a J k j) = 0 then 0 else if x (chord a J k j) = 1 then 1 else -1

theorem coefficient_int {a : ℕ → Fin m → Fin m} {J : ℕ}
    {x : Vec (Edge a J k)} (hx : Signed x) (j : Fin k) :
    (coefficient ℤ x j : ℚ) = x (chord a J k j) := by
  rcases hx (chord a J k j) with h | h | h <;> norm_num [coefficient, h]

theorem coefficient_modTwo {a : ℕ → Fin m → Fin m} {J : ℕ}
    (x : Vec (Edge a J k)) (j : Fin k) :
    coefficient (ZMod 2) x j = if x (chord a J k j) = 0 then 0 else 1 := by
  simp [coefficient, ZMod.neg_eq_self_mod_two]

variable (Q : Realized Z A x) (R : Type) [CommRing R]

/-- 连接弧对相对链没有贡献。绝对同调上只剩一个落在避缝部分的误差项。 -/
theorem Realized.relative_sum :
    forgetAway R A.safe (loopClass R Q.path -
      ∑ j, coefficient R x j • loopClass R (A.single j)) = 0 := by
  rw [map_sub, Q.relative_eq, map_sum]
  refine sub_eq_zero.mpr <| Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, A.single_trace, coefficient, contribution, oriented]
  split_ifs <;> simp

/-- 只需知道交数在避缝的类上消失，并知道单次正常穿缝的局部交数。
此处无需假设整个图圈与任何边界分量的交数。 -/
theorem Realized.read (ω : H1 R S →ₗ[R] (Fin k → R)) (sgn : Fin k → R)
    (hzero : ∀ u, forgetAway R A.safe u = 0 → ω u = 0)
    (hone : ∀ j i, ω (loopClass R (A.single j)) i = if j = i then sgn i else 0)
    (i : Fin k) :
    ω (loopClass R Q.path) i = coefficient R x i * sgn i := by
  have h := hzero _ (Q.relative_sum R)
  rw [map_sub, sub_eq_zero, map_sum] at h
  rw [h, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [hone]
  · intro j _ hne
    simp [hone, hne]
  · simp

theorem Realized.length_real (hl : ∀ j, 0 < l j) :
    Q.path.length.toReal ≤ Graph.length (edgeLen Z l) x + 2 * (k : ℝ) * δ := by
  have hg : 0 ≤ Graph.length (edgeLen Z l) x :=
    Finset.sum_nonneg (fun _ _ ↦ (edgeLen_pos Z hl _).le)
  have hd := A.small
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top Q.length).trans
    (ENNReal.toReal_ofReal (by positivity)).le

end Reading


section Families
variable {X S : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [MetricSpace S]
  {ν : Measure X} {T : Terminals X (2 * k)} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)} {l : Fin k → ℝ} {δ : ℝ}
  {b : ℕ} (P : Output Z p n l)

/-- 先固定图和所有标记，后统一选取每次局部操作允许的长度误差。 -/
theorem choose_tolerance (hb : 0 < b) (hl : ∀ j, 0 < l j) :
    ∃ δ : ℝ, 0 < δ ∧
      (2 * (k : ℝ) * δ) * (∑ i, edgeCost Z l (P.mark i)) ≤
        16 * (b : ℝ) * L b ^ 2 := by
  have hc : ∀ i, 0 ≤ edgeCost Z l (P.mark i) := fun i ↦ edgeCost_nonneg Z hl _
  obtain ⟨ε, he, hbound⟩ := BKP.connector_tolerance hb hc
  let δ := ε / (2 * (k : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, le_trans ?_ hbound⟩
  have h : (2 * (k : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ hc _)

/-- 固定一次推移、一组正常穿缝弧，同时实现消元产生的全部圈。
总预算可用于任何满足逐项标记费用上界的代表。 -/
theorem realize_paid (A : Corridors T p n l S δ)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1)
    (hδ : (2 * (k : ℝ) * δ) * (∑ i, edgeCost Z l (P.mark i)) ≤
        16 * (b : ℝ) * L b ^ 2) :
    ∃ Q : ∀ i, Realized Z A (P.cycle i), ∀ D : Fin k → ℝ,
      (∀ i, D i ≤ edgeCost Z l (P.mark i)) →
      ∑ i, D i * (Q i).path.length.toReal ≤ 128 * (b : ℝ) * L b ^ 2 := by
  let Q := fun i ↦ Classical.choice (realize_circuit Z A (P.cycle i) (P.circuit i))
  refine ⟨Q, fun D hD ↦ ?_⟩
  exact BKP.pay_connectors (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ edgeCost_nonneg Z hl _) hD (fun i ↦ (Q i).length_real hl)
    (paid_cycles Z P hb hr hw hw' hl hs) hδ

end Families


section Matrices

open BKP.Lattice Matrix
variable {X S : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [MetricSpace S]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin m} {l : Fin k → ℝ} {δ : ℝ}
  {A : Corridors T p n l S δ} (P : Output Z p n l)
  (Q : ∀ i, Realized Z A (P.cycle i))

/-- 定向时每列只有一次局部符号选择。去掉该符号后，交数矩阵
正是已有整图基的可逆弦坐标矩阵。 -/
theorem read_integral (ω : H1 ℤ S →ₗ[ℤ] (Fin k → ℤ)) (sgn : Fin k → ℤ)
    (hzero : ∀ u, forgetAway ℤ A.safe u = 0 → ω u = 0)
    (hone : ∀ j i, ω (loopClass ℤ (A.single j)) i = if j = i then sgn i else 0) :
    ∃ C : Matrix (Fin k) (Fin k) ℤ, IsUnit C ∧
      (∀ i j, (C i j : ℚ) = P.cycle i (chord Z.a T.J k j)) ∧
      ∀ i j, ω (loopClass ℤ (Q i).path) j = C i j * sgn j := by
  obtain ⟨C, hC, hcol, _⟩ := integral_and_triangular p n P
  refine ⟨C, hC, hcol, fun i j ↦ ?_⟩
  have h : coefficient ℤ (P.cycle i) j = C i j :=
    Int.cast_injective (α := ℚ) ((coefficient_int (P.circuit i).signs j).trans (hcol i j).symm)
  rw [(Q i).read ℤ ω sgn hzero hone, h]

/-- 模二时只需原始缝的交数，无需指定整符号。 -/
theorem read_parity (ω : H1 (ZMod 2) S →ₗ[ZMod 2] (Fin k → ZMod 2))
    (hzero : ∀ u, forgetAway (ZMod 2) A.safe u = 0 → ω u = 0)
    (hone : ∀ j i, ω (loopClass (ZMod 2) (A.single j)) i = if j = i then 1 else 0) :
    Matrix.of (fun i ↦ ω (loopClass (ZMod 2) (Q i).path)) =
      chordParity _ P (chord Z.a T.J k) := by
  ext i j
  rw [Matrix.of_apply, (Q i).read (ZMod 2) ω (fun _ ↦ 1) hzero hone,
    coefficient_modTwo, mul_one]
  rfl

/-- 若一个标记对应的整条投影边界按极点坐标展开，
由几何局部交数推出真实闭路与这些边界的配对矩阵单位上三角。 -/
theorem crossing_triangular
    (w : H1 (ZMod 2) S →ₗ[ZMod 2] H1 (ZMod 2) S →ₗ[ZMod 2] ZMod 2)
    (α D : Fin k → H1 (ZMod 2) S)
    (hzero : ∀ u, forgetAway (ZMod 2) A.safe u = 0 → ∀ j, w u (α j) = 0)
    (hone : ∀ j i, w (loopClass (ZMod 2) (A.single j)) (α i) = if j = i then 1 else 0)
    (hD : ∀ j, D j = ∑ r, dualMatrix p n P.mark j r • α r) :
    let B : Matrix (Fin k) (Fin k) (ZMod 2) :=
      Matrix.of fun i j ↦ w (loopClass (ZMod 2) (Q i).path) (D j)
    B.IsUpperTriangular ∧ ∀ i, B i i = 1 := by
  let ω : H1 (ZMod 2) S →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearMap.pi (fun j ↦ w.flip (α j))
  have hω := read_parity P Q ω (fun u h ↦ funext (hzero u h)) hone
  have hB : Matrix.of (fun i j ↦ w (loopClass (ZMod 2) (Q i).path) (D j)) =
      chordParity _ P (chord Z.a T.J k) * (dualMatrix p n P.mark)ᵀ := by
    rw [← hω]
    ext i j
    rw [Matrix.of_apply, hD, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  dsimp only
  rw [hB]
  exact parity_triangular p n P

end Matrices

end BKP.Tree.Paired
