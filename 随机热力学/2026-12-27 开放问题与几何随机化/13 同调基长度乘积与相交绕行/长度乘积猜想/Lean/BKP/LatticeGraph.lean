module

public import BKP.Assembly
public import BKP.Graph
public import BKP.Lattice

/-!
# 从图消元证书接到第 5、6 节的同调配对

这里直接引用 BKP.Graph 中的多重图、圈空间、整数流和消元证书。
固定弦的编号后，非弦部分用两条条件表达生成森林的性质。
每条弦的端点能在非弦部分相连，每条非弦边都能被一个割单独分离。
这两条只涉及顶点与边，不涉及秩、基或行列式。
-/

@[expose] public noncomputable section

open BKP.Graph Finset Matrix
open scoped Classical

namespace BKP.Lattice

variable {V E κ ι : Type*}

/-- 删去所有弦后，任意沿剩余边不变的性质在每条弦的两个端点间也保持。
允许自环以及图的不同分支。 -/
def Linked (G : Multi V E) (chord : κ → E) : Prop :=
  ∀ P : V → Prop, (∀ a, a ∉ Set.range chord → (P (G.src a) ↔ P (G.dst a))) →
    ∀ i, P (G.src (chord i)) → P (G.dst (chord i))

/-- 每条非弦边都有一个割，且此割不穿过任何别的非弦边。 -/
def TreeCuts (G : Multi V E) (chord : κ → E) : Prop :=
  ∀ e, e ∉ Set.range chord → ∃ s : Set V, splitBy s (G.src e) (G.dst e) ∧
    ∀ a, a ≠ e → a ∉ Set.range chord → ¬ splitBy s (G.src a) (G.dst a)

variable [DecidableEq V]

/-- 一棵含所有弦端点的连通树给出所需的连通条件。自环不用走树边。 -/
theorem linked_of_connected (G : Multi V E) (chord : κ → E) (t : Finset E)
    (ht : G.ConnectedOn t) (hfree : ∀ e ∈ t, e ∉ Set.range chord)
    (hends : ∀ i, G.src (chord i) = G.dst (chord i) ∨
      G.src (chord i) ∈ G.vertices t ∧ G.dst (chord i) ∈ G.vertices t) :
    Linked G chord := by
  intro P hP i hi
  rcases hends i with h | ⟨hu, hv⟩
  · rwa [← h]
  · exact ht P (fun e he => hP e (hfree e he)) _ hu _ hv hi

private theorem whole_atOne [DecidableEq E] (a : E) : Whole (atOne a) := by
  intro e
  by_cases h : a = e
  · exact ⟨1, by simp [atOne, h]⟩
  · exact ⟨0, by simp [atOne, h]⟩

private theorem whole_add {x y : Vec E} (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  intro e
  obtain ⟨a, ha⟩ := hx e
  obtain ⟨b, hb⟩ := hy e
  exact ⟨a + b, by rw [Int.cast_add, ha, hb, Pi.add_apply]⟩

private theorem whole_sub {x y : Vec E} (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  intro e
  obtain ⟨a, ha⟩ := hx e
  obtain ⟨b, hb⟩ := hy e
  exact ⟨a - b, by rw [Int.cast_sub, ha, hb, Pi.sub_apply]⟩

variable [Fintype E] [DecidableEq E]

/-- 以整数链的可达性作为沿树边保持的性质。
从弦起点走到终点，再减去这条树链，得到弦坐标为单位向量的整数基本圈。 -/
theorem fundamental_cycles [DecidableEq κ] (G : Multi V E) (chord : κ → E)
    (hinj : Function.Injective chord) (hl : Linked G chord) (i : κ) :
    ∃ x ∈ G.space, Whole x ∧ ∀ j, x (chord j) = if i = j then 1 else 0 := by
  let u := G.src (chord i)
  let P : V → Prop := fun v => ∃ x : Vec E, Whole x ∧ (∀ j, x (chord j) = 0) ∧
    G.boundary x = atOne u - atOne v
  have hstep : ∀ a, a ∉ Set.range chord → (P (G.src a) ↔ P (G.dst a)) := by
    intro a ha
    have hzero : ∀ j, atOne a (chord j) = 0 :=
      fun j => atOne_ne (fun he => ha ⟨j, he.symm⟩)
    constructor
    · rintro ⟨x, hx, hz, hb⟩
      refine ⟨x + atOne a, whole_add hx (whole_atOne a), ?_, ?_⟩
      · intro j
        simp [hz, hzero]
      · rw [map_add, hb, G.boundary_one, Multi.col]
        abel
    · rintro ⟨x, hx, hz, hb⟩
      refine ⟨x - atOne a, whole_sub hx (whole_atOne a), ?_, ?_⟩
      · intro j
        simp [hz, hzero]
      · rw [map_sub, hb, G.boundary_one, Multi.col]
        abel
  have hu : P u := ⟨0, fun _ => ⟨0, by simp⟩, fun _ => rfl, by simp⟩
  obtain ⟨x, hx, hz, hb⟩ := hl P hstep i hu
  refine ⟨atOne (chord i) - x, ?_, whole_sub (whole_atOne _) hx, ?_⟩
  · change G.boundary _ = 0
    rw [map_sub, G.boundary_one, hb]
    exact sub_self _
  · intro j
    simp [hz, atOne, hinj.eq_iff]


omit [DecidableEq E] in
/-- 在每条非弦边对应的割上应用守恒式，得到所有弦坐标为零的流必为零。 -/
theorem zero_of_chord_zero [Fintype V] (G : Multi V E) (chord : κ → E)
    (hcuts : TreeCuts G chord) (x : Vec E) (hx : x ∈ G.space)
    (hz : ∀ j, x (chord j) = 0) : x = 0 := by
  funext e
  change x e = 0
  by_cases he : e ∈ Set.range chord
  · obtain ⟨j, rfl⟩ := he
    exact hz j
  obtain ⟨s, hs, hrest⟩ := hcuts e he
  let φ := fun v => (bit s v : ℚ)
  have hbal := G.balance x hx φ
  rw [Fintype.sum_eq_single e] at hbal
  · rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simpa [φ, bit, hu, hv] using hbal
  · intro a ha
    by_cases hc : a ∈ Set.range chord
    · obtain ⟨j, rfl⟩ := hc
      rw [hz, zero_mul]
    · have hn := hrest a ha hc
      have hi : G.src a ∈ s ↔ G.dst a ∈ s := by
        constructor
        · intro h
          by_contra h'
          exact hn (Or.inl ⟨h, h'⟩)
        · intro h
          by_contra h'
          exact hn (Or.inr ⟨h', h⟩)
      simp [φ, bit, hi]

/-- 弦限制映射。 -/
def chordProjection (G : Multi V E) (chord : κ → E) : G.space →ₗ[ℚ] (κ → ℚ) where
  toFun x := fun i => x.val (chord i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 连通性保证满射，割保证单射。 -/
theorem chordProjection_bijective [Fintype V] [Fintype κ] [DecidableEq κ]
    (G : Multi V E) (chord : κ → E) (hinj : Function.Injective chord)
    (hl : Linked G chord) (hcuts : TreeCuts G chord) :
    Function.Bijective (chordProjection G chord) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply zero_of_chord_zero G chord hcuts _ (G.space.sub_mem x.property y.property)
    exact fun j => sub_eq_zero.mpr (congrFun hxy j)
  · choose u hu _hwhole hδ using fundamental_cycles G chord hinj hl
    intro f
    let b : κ → G.space := fun i => ⟨u i, hu i⟩
    refine ⟨∑ i, f i • b i, ?_⟩
    rw [map_sum]
    funext j
    simp [Finset.sum_apply, b, chordProjection, hδ, mul_ite]

theorem rank_eq_chords [Fintype V] [Fintype κ] [DecidableEq κ]
    (G : Multi V E) (chord : κ → E) (hinj : Function.Injective chord)
    (hl : Linked G chord) (hcuts : TreeCuts G chord) :
    G.rank = Fintype.card κ := by
  let f := LinearEquiv.ofBijective (chordProjection G chord)
    (chordProjection_bijective G chord hinj hl hcuts)
  exact f.finrank_eq.trans (Module.finrank_pi ℚ)

theorem integer_rank_eq_chords [Fintype V] [Fintype κ] [DecidableEq κ]
    (G : Multi V E) (chord : κ → E) (hinj : Function.Injective chord)
    (hl : Linked G chord) (hcuts : TreeCuts G chord) :
    Module.finrank ℤ G.cyclesZ = Fintype.card κ :=
  G.integer_rank.trans (rank_eq_chords G chord hinj hl hcuts)


variable {n : ℕ}

/-- 图消元以弦数 n 编号，n 为零时直接给空证书。
在该情形没有任何除以 n 或正秩的要求。 -/
theorem certificate_of_chords [Fintype V]
    (G : Multi V E) (chord : Fin n → E) (hinj : Function.Injective chord)
    (hl : Linked G chord) (hcuts : TreeCuts G chord) (d c : E → ℝ)
    (hd : ∀ e, 0 < d e) (hc : ∀ e, 0 ≤ c e) :
    Nonempty (Certificate G.space d c (2 * logFactor n) univ n) := by
  have hr : G.rank = n := (rank_eq_chords G chord hinj hl hcuts).trans (Fintype.card_fin n)
  by_cases hn : 0 < n
  · have hp : 0 < G.rank := hr.symm ▸ hn
    simpa only [hr] using G.graph_lemma d c hd hc hp
  have hz : n = 0 := Nat.eq_zero_of_not_pos hn
  rw [hz] at hr ⊢
  have hb : G.space = ⊥ := Submodule.finrank_eq_zero.mp hr
  refine ⟨⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro x hx _
    have h : x ∈ G.space := hx.1
    rw [hb, Submodule.mem_bot] at h
    refine ⟨Fin.elim0, ?_, fun w _ => funext (fun i => Fin.elim0 i)⟩
    simp [IntCoords, h]
  · simp [logFactor]

variable {d c : E → ℝ} {A : ℝ}

omit [DecidableEq E] in
/-- 实际证书的整数展开，消去全边集上的支撑条件。 -/
theorem certificate_expansion (G : Multi V E) (P : Certificate G.space d c A univ n)
    (x : Vec E) (hx : x ∈ G.space) (hi : Whole x) :
    ∃ z : Fin n → ℤ, (∑ i, (z i : ℚ) • P.cycle i) = x := by
  exact (P.lattice x (by simpa [cutSpace] using hx) hi).exists

/-- 弦坐标来自实际消元的圈，不另设整基假设。 -/
theorem certificate_chord_matrix (G : Multi V E) (chord : Fin n → E)
    (hinj : Function.Injective chord) (hl : Linked G chord)
    (P : Certificate G.space d c A univ n) :
    ∃ C : Matrix (Fin n) (Fin n) ℤ, IsUnit C ∧
      ∀ i j, (C i j : ℚ) = P.cycle i (chord j) := by
  exact chord_unit_of_integral_cycles (fun x => x ∈ G.space) P.cycle chord
    (fun i j => (P.circuit i).signs.whole (chord j)) (certificate_expansion G P)
    (fundamental_cycles G chord hinj hl)

/-- 把实际证书的支撑三角性传给候选列表的交数。
可将结果直接用作四块模二定理中 Uᵀ 的三角条件。 -/
theorem certificate_triangular [Fintype V] (G : Multi V E) (chord : Fin n → E)
    (hinj : Function.Injective chord) (hl : Linked G chord)
    (P : Certificate G.space d c A univ n)
    (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hD : ∀ j, MarkCode G.src G.dst chord (P.mark j) (D.row j)) :
    ∃ C : Matrix (Fin n) (Fin n) ℤ, IsUnit C ∧
      (∀ i j, (C i j : ℚ) = P.cycle i (chord j)) ∧
      (modTwo C * Dᵀ).IsUpperTriangular ∧ ∀ i, (modTwo C * Dᵀ) i i = 1 := by
  obtain ⟨C, hu, hC⟩ := certificate_chord_matrix G chord hinj hl P
  exact ⟨C, hu, hC, triangular_of_marks G.src G.dst chord hinj P.cycle P.mark
    (fun i => (P.circuit i).signs.whole)
    (fun i => G.balance _ (P.circuit i).mem) P.diag P.triangular C hC D hD⟩

omit [DecidableEq E] in
/-- 标记给出的每项预算与穿越圈的连接误差逐项相乘，再应用证书中的和式。
允许各圈采用不同的误差。 -/
theorem certificate_product (G : Multi V E) (P : Certificate G.space d c A univ n)
    (hc : ∀ e, 0 ≤ c e) (cost len ε : Fin n → ℝ)
    (hcost : ∀ i, cost i ≤ c (P.mark i)) (hlen : ∀ i, 0 ≤ len i)
    (herr : ∀ i, len i ≤ Graph.length d (P.cycle i) + ε i) :
    ∑ i, len i * cost i ≤ A * (∑ e, d e * c e) + ∑ i, ε i * c (P.mark i) := by
  calc
    _ ≤ ∑ i, (Graph.length d (P.cycle i) + ε i) * c (P.mark i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (hcost i) (hlen i)).trans
        (mul_le_mul_of_nonneg_right (herr i) (hc _))
    _ ≤ _ := by
      simp only [add_mul, Finset.sum_add_distrib]
      exact add_le_add_left P.cost _


/-- 实际图证书的整数拼接。每个候选在同调模中有一个类 β，
其按原缝展开的系数由标记两极的位置给出。
输出同时记录选中代表的基性质、逐项长度界和配对乘积和。
-/
theorem certificate_integral_classes [Fintype V] [Fintype ι] [DecidableEq ι]
    {γ : Fin n → Type*} [∀ i, Fintype (γ i)]
    (G : Multi V E) (chord : Fin n → E) (hinj : Function.Injective chord)
    (hlink : Linked G chord) (P : Certificate G.space d c A univ n)
    (s : ∀ i, γ i → Set V) (p m : Fin n → V)
    (hl : ∀ f : ∀ i, γ i, Laminar (fun i => s i (f i)))
    (hmark : ∀ j, MarkCode G.src G.dst chord (P.mark j) ((sumSigned s p m).row j))
    {J : Matrix ι ι ℤ} {B : Matrix ι (Fin n) ℤ} {U T : Matrix (Fin n) (Fin n) ℤ}
    (sgn : Fin n → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hu : ∀ i j, (U j i : ℚ) = (sgn j : ℚ) * P.cycle i (chord j))
    (hj : IsUnit J.det)
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hr : Module.finrank ℤ M = Fintype.card (Index ι (Fin n)))
    (ω : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (v : Index ι (Fin n) → M)
    (hform : intersections ω v = pairing J B (-Bᵀ) U (-Uᵀ) T)
    (β : ∀ i, γ i → M)
    (hβ : ∀ i a, β i a =
      ∑ j, (bit (s i a) (p j) - bit (s i a) (m j)) • v (.inl (.inr j)))
    (hc : ∀ e, 0 ≤ c e) (cost : ∀ i, γ i → ℝ)
    (hcost : ∀ i a, cost i a ≤ c (P.mark i)) (len ε : Fin n → ℝ)
    (hlen : ∀ i, 0 ≤ len i) (herr : ∀ i, len i ≤ Graph.length d (P.cycle i) + ε i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index ι (Fin n)) ℤ M),
      (∀ i, b (.inl (.inl i)) = v (.inl (.inl i))) ∧
      (∀ i, b (.inl (.inr i)) = β i (f i)) ∧
      (∀ i, b (.inr i) = v (.inr i)) ∧
      (∀ i, cost i (f i) ≤ c (P.mark i)) ∧
      ∑ i, len i * cost i (f i) ≤ A * (∑ e, d e * c e) + ∑ i, ε i * c (P.mark i) := by
  obtain ⟨f, b, h₁, h₂, h₃, h₄⟩ := integral_classes_from_graph G.src G.dst chord hinj
    (fun x => x ∈ G.space) P.cycle P.mark (fun i => (P.circuit i).signs.whole)
    (certificate_expansion G P) (fundamental_cycles G chord hinj hlink)
    (fun i => G.balance _ (P.circuit i).mem) P.diag P.triangular s p m hl hmark sgn hs
    hu hj hr ω v hform cost (fun i => c (P.mark i)) hcost
  exact ⟨f, b, h₁, fun i => (h₂ i).trans (hβ i _).symm, h₃, h₄,
    certificate_product G P hc (fun i => cost i (f i)) len ε h₄ hlen herr⟩


/-! ## 模二情形只选择边界分量

穿越圈与原始缝的交数只需记录是否经过相应的弦。
候选总和按割的极点坐标展开后，穿越圈与各个候选分量的交数无需另行假定。
-/

/-- 弦上有无非零流。 -/
def chordParity (G : Multi V E) (P : Certificate G.space d c A univ n)
    (chord : Fin n → E) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if P.cycle i (chord j) = 0 then 0 else 1

theorem certificate_parity [Fintype V] (G : Multi V E) (chord : Fin n → E)
    (hinj : Function.Injective chord) (hl : Linked G chord)
    (P : Certificate G.space d c A univ n)
    (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hD : ∀ j, MarkCode G.src G.dst chord (P.mark j) (D.row j)) :
    (chordParity G P chord * Dᵀ).IsUpperTriangular ∧
      ∀ i, (chordParity G P chord * Dᵀ) i i = 1 := by
  obtain ⟨C, _, hC, ht, hd⟩ := certificate_triangular G chord hinj hl P D hD
  have he : chordParity G P chord = modTwo C := by
    ext i j
    change (if P.cycle i (chord j) = 0 then (0 : ZMod 2) else 1) = (C i j : ZMod 2)
    have hc : (C i j : ℚ) = P.cycle i (chord j) := hC i j
    rcases (P.circuit i).signs (chord j) with h | h | h
    · have hz : C i j = 0 :=
        Int.cast_injective (α := ℚ) (by rw [hc, h, Int.cast_zero])
      simp [h, hz]
    · have hz : C i j = 1 :=
        Int.cast_injective (α := ℚ) (by rw [hc, h, Int.cast_one])
      simp [h, hz]
    · have hz : C i j = -1 :=
        Int.cast_injective (α := ℚ) (by rw [hc, h, Int.cast_neg, Int.cast_one])
      simp [h, hz, ZMod.neg_eq_self_mod_two]
  rw [he]
  exact ⟨ht, hd⟩

universe u

/-- 固定行只有一种选择，缝行则使用各自的有限候选类型。 -/
private def choices (ι : Type*) (γ : Fin n → Type u) : Index ι (Fin n) → Type u
  | .inl (.inl _) => PUnit
  | .inl (.inr i) => γ i
  | .inr _ => PUnit

private def chosenRow {M : Type*} {γ : Fin n → Type u}
    (base : ι → M) (β : ∀ i, γ i → M) (cross : Fin n → M) :
    ∀ i, choices ι γ i → M
  | .inl (.inl i), _ => base i
  | .inl (.inr i), a => β i a
  | .inr i, _ => cross i

variable {σ : Type*}

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- 仅在第三块逐行选择。其余三块保持原样。 -/
theorem choose_seam_classes [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {γ : Fin n → Type u} [∀ i, Fintype (γ i)]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    (hr : Module.finrank (ZMod 2) M = Fintype.card (Index (ι ⊕ σ) (Fin n)))
    (ω : M →ₗ[ZMod 2] M →ₗ[ZMod 2] ZMod 2)
    (base : ι ⊕ σ → M) (β : ∀ i, γ i → M) (cross : Fin n → M)
    {J : Matrix ι ι (ZMod 2)} {B : Matrix (ι ⊕ σ) (Fin n) (ZMod 2)}
    {U T : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hform : intersections ω (Sum.elim (Sum.elim base (fun i => ∑ a, β i a)) cross) =
      pairing (Matrix.fromBlocks J 0 0 (1 : Matrix σ σ (ZMod 2))) B Bᵀ U Uᵀ T)
    (hj : J.det ≠ 0) (ht : Uᵀ.IsUpperTriangular) (hd : ∀ i, U i i = 1)
    (cost : ∀ i, γ i → ℝ) (budget : Fin n → ℝ) (hcost : ∀ i a, cost i a ≤ budget i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index (ι ⊕ σ) (Fin n)) (ZMod 2) M),
      (∀ i, b (.inl (.inl i)) = base i) ∧
      (∀ i, b (.inl (.inr i)) = β i (f i)) ∧ (∀ i, b (.inr i) = cross i) ∧
      ∀ i, cost i (f i) ≤ budget i := by
  let hfin : ∀ i, Fintype (choices (ι ⊕ σ) γ i) := by
    rintro ((i | i) | i) <;> simp only [choices] <;> infer_instance
  have he : (fun i => ∑ a, chosenRow base β cross i a) =
      Sum.elim (Sum.elim base (fun i => ∑ a, β i a)) cross := by
    funext i
    rcases i with (i | i) | i <;> simp [choices, chosenRow, hfin]
  rw [← he] at hform
  let val := chosenRow (fun _ : ι ⊕ σ => (0 : ℝ)) cost (fun _ => 0)
  let bound := Sum.elim (Sum.elim (fun _ : ι ⊕ σ => (0 : ℝ)) budget) (fun _ : Fin n => 0)
  have hval : ∀ i a, val i a ≤ bound i := by
    rintro ((i | i) | i) a
    · exact le_rfl
    · exact hcost i a
    · exact le_rfl
  obtain ⟨f, b, hb, hc⟩ := four_block_classes hr ω (chosenRow base β cross) hform
    hj ht hd val bound hval
  exact ⟨fun i => f (.inl (.inr i)), b, fun i => hb _, fun i => hb _, fun i => hb _,
    fun i => hc (.inl (.inr i))⟩


/-- 以原始缝的几何交数和边界总和的同调等式为输入。
先用双线性和弦穿越次数确定配对，再用图证书推出三角性，
最后只在第三块中逐项选择，并为同一选择应用配对乘积和估计。 -/
theorem certificate_modTwo_classes [Fintype V]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {γ : Fin n → Type u} [∀ i, Fintype (γ i)]
    (G : Multi V E) (chord : Fin n → E) (hinj : Function.Injective chord)
    (hl : Linked G chord) (P : Certificate G.space d c A univ n)
    (D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hD : ∀ j, MarkCode G.src G.dst chord (P.mark j) (D.row j))
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    (hr : Module.finrank (ZMod 2) M = Fintype.card (Index (ι ⊕ σ) (Fin n)))
    (ω : M →ₗ[ZMod 2] M →ₗ[ZMod 2] ZMod 2)
    (base : ι ⊕ σ → M) (β : ∀ i, γ i → M) (cross seam : Fin n → M)
    (hboundary : ∀ j, (∑ a, β j a) = ∑ k, D j k • seam k)
    (hcross : ∀ i j, ω (cross i) (seam j) = chordParity G P chord i j)
    {J : Matrix ι ι (ZMod 2)} {B : Matrix (ι ⊕ σ) (Fin n) (ZMod 2)}
    {U T : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hform : intersections ω (Sum.elim (Sum.elim base (fun i => ∑ a, β i a)) cross) =
      pairing (Matrix.fromBlocks J 0 0 (1 : Matrix σ σ (ZMod 2))) B Bᵀ U Uᵀ T)
    (hj : J.det ≠ 0)
    (hc : ∀ e, 0 ≤ c e) (cost : ∀ i, γ i → ℝ)
    (hcost : ∀ i a, cost i a ≤ c (P.mark i)) (len ε : Fin n → ℝ)
    (hlen : ∀ i, 0 ≤ len i) (herr : ∀ i, len i ≤ Graph.length d (P.cycle i) + ε i) :
    ∃ (f : ∀ i, γ i) (b : Module.Basis (Index (ι ⊕ σ) (Fin n)) (ZMod 2) M),
      (∀ i, b (.inl (.inl i)) = base i) ∧ (∀ i, b (.inl (.inr i)) = β i (f i)) ∧
      (∀ i, b (.inr i) = cross i) ∧ (∀ i, cost i (f i) ≤ c (P.mark i)) ∧
      ∑ i, len i * cost i (f i) ≤ A * (∑ e, d e * c e) + ∑ i, ε i * c (P.mark i) := by
  have hu : Uᵀ = chordParity G P chord * Dᵀ := by
    ext i j
    have hi : ω (cross i) (∑ a, β j a) = Uᵀ i j :=
      congrArg (fun H => H (.inr i) (.inl (.inr j))) hform
    rw [← hi, hboundary, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul, hcross, Matrix.transpose_apply, mul_comm]
  obtain ⟨ht, hd⟩ := certificate_parity G chord hinj hl P D hD
  rw [← hu] at ht hd
  obtain ⟨f, b, h₁, h₂, h₃, h₄⟩ := choose_seam_classes hr ω base β cross hform hj ht hd
    cost (fun i => c (P.mark i)) hcost
  exact ⟨f, b, h₁, h₂, h₃, h₄,
    certificate_product G P hc (fun i => cost i (f i)) len ε h₄ hlen herr⟩


/-! ## 与长度估计的编号和代表对接

交矩阵采用左结合的和类型。BKP.blocks 为便于写四个长度列表，采用右结合。
以下明确给出换号，保证乘积与基性质说的是同一批代表。
-/

section Assembly

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {q l k b : ℕ}

def fourOrder (q l k : ℕ) : Index (Fin q ⊕ Fin l) (Fin k) ≃ Blocks q l k :=
  (Equiv.sumAssoc (Fin q ⊕ Fin l) (Fin k) (Fin k)).trans
    (Equiv.sumAssoc (Fin q) (Fin l) (Fin k ⊕ Fin k))

/-- 整数情形第二组为空。 -/
def threeOrder (q k : ℕ) : Index (Fin q) (Fin k) ≃ Blocks q 0 k where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr i) => .inr (.inr (.inl i))
    | .inr i => .inr (.inr (.inr i))
  invFun
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr (.inl i)) => .inl (.inr i)
    | .inr (.inr (.inr i)) => .inr i
  left_inv := by rintro ((i | i) | i) <;> rfl
  right_inv := by
    rintro (i | i | i | i)
    · rfl
    · exact Fin.elim0 i
    · rfl
    · rfl

theorem four_to_blocks (B : Module.Basis (Index (Fin q ⊕ Fin l) (Fin k)) R M)
    (x : Fin q → M) (z : Fin l → M) (y g : Fin k → M)
    (hx : ∀ i, B (.inl (.inl i)) = Sum.elim x z i)
    (hy : ∀ i, B (.inl (.inr i)) = y i) (hg : ∀ i, B (.inr i) = g i) :
    ∀ i, (B.reindex (fourOrder q l k)) i = Sum.elim x (Sum.elim z (Sum.elim y g)) i := by
  intro i
  rw [Module.Basis.reindex_apply]
  rcases i with i | i | i | i
  · exact hx (.inl i)
  · exact hx (.inr i)
  · exact hy i
  · exact hg i

theorem three_to_blocks (B : Module.Basis (Index (Fin q) (Fin k)) R M)
    (x : Fin q → M) (y g : Fin k → M)
    (hx : ∀ i, B (.inl (.inl i)) = x i)
    (hy : ∀ i, B (.inl (.inr i)) = y i) (hg : ∀ i, B (.inr i) = g i) :
    ∀ i, (B.reindex (threeOrder q k)) i =
      Sum.elim x (Sum.elim (Fin.elim0 : Fin 0 → M) (Sum.elim y g)) i := by
  intro i
  rw [Module.Basis.reindex_apply]
  rcases i with i | i | i | i
  · exact hx i
  · exact Fin.elim0 i
  · exact hy i
  · exact hg i

/-- 将代表的同调类与长度一同换到 Fin b 上。
几何部分用 Ω 表示闭测地线，cls 取其同调类，len 取其长度。
它必须给出保持同调类、长度不增的代表和尺度关系 hscale。
数值部分直接调用 BKP.assembly_normalized 与 BKP.restore_area。 -/
theorem basis_product_of_blocks {Ω : Type*} (cls : Ω → M) (len : Ω → ℝ)
    (γ : Blocks q l k → Ω) (v : Blocks q l k → M) (B : Module.Basis (Blocks q l k) R M)
    (hB : ∀ i, B i = v i) (hcls : ∀ i, cls (γ i) = v i)
    (hb : 0 < b) (hr : q + l + 2 * k = b)
    {X : Fin q → ℝ} {Z : Fin l → ℝ} {D G : Fin k → ℝ} {H area : ℝ}
    (hx : ∀ i, 0 ≤ X i) (hz : ∀ i, 0 ≤ Z i)
    (hd : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ G i)
    (hH : 32 * H ≤ 40 * (b : ℝ) + 17 * l)
    (hcore : ∑ i, X i ≤ (32 * H + q) * L b + b * L b)
    (hside : ∀ i, Z i ≤ 1) (hp : ∑ i, D i * G i ≤ 128 * (b : ℝ) * L b ^ 2)
    (ha : 0 ≤ area) (hlen : ∀ i, 0 ≤ len (γ i))
    (hscale : ∀ i, len (γ i) ≤ Real.sqrt (area / b) * blocks X Z D G i) :
    ∃ γ' : Fin b → Ω, (∃ B' : Module.Basis (Fin b) R M, ∀ i, B' i = cls (γ' i)) ∧
      (∏ i, len (γ' i)) ^ ((b : ℝ)⁻¹) ≤ 64 * L b * Real.sqrt (area / b) := by
  let e := Fintype.equivFinOfCardEq (card_blocks hr)
  refine ⟨γ ∘ e.symm, ⟨B.reindex e, ?_⟩, ?_⟩
  · intro i
    rw [Module.Basis.reindex_apply, hB, Function.comp_apply, hcls]
  · have hnorm := assembly_normalized hb hr hx hz hd hg hH hcore hside hp
    have harea := restore_area hb (card_blocks hr) ha (blocks_nonneg hx hz hd hg)
      hlen hscale hnorm
    rw [← Equiv.prod_comp e (fun i => len ((γ ∘ e.symm) i))]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using harea

end Assembly

end BKP.Lattice
