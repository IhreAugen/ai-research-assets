module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# 第二节：多重图上的圈、收费链与三角消元

用边的独立标签和两个端点函数描述有向化的无向多重图。端点可以相同，标签
不同的边也可以有相同的端点。关联映射的有理核负责计算秩。整数圈群用核中
逐坐标为整数的向量表示，基的结论要求每个整数圈有唯一一组整数坐标。
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped BigOperators

namespace BKP.Graph

variable {E V : Type*}

/-- 每条边有自己独立的标签，朝向仅用于写关联映射。 -/
structure Multi (V E : Type*) where
  src : E → V
  dst : E → V

abbrev Vec (E : Type*) := E → ℚ

/-- 边标签的单位向量，也用于顶点标签。 -/
def atOne [DecidableEq E] (e : E) : Vec E := fun i => if e = i then 1 else 0

@[simp] lemma atOne_self [DecidableEq E] (e : E) : atOne e e = 1 := by
  simp [atOne]

lemma atOne_ne [DecidableEq E] {e i : E} (h : e ≠ i) : atOne e i = 0 := by
  simp [atOne, h]

def Multi.col [DecidableEq V] (G : Multi V E) (e : E) : Vec V :=
  atOne (G.src e) - atOne (G.dst e)

variable [Fintype E]

/-- 按带符号关联列求和。自环列自动为零。 -/
def Multi.boundary [DecidableEq V] (G : Multi V E) : Vec E →ₗ[ℚ] Vec V where
  toFun f := ∑ e, f e • G.col e
  map_add' f g := by simp [add_smul, sum_add_distrib]
  map_smul' a f := by simp [mul_smul, Finset.smul_sum]

lemma Multi.boundary_apply [DecidableEq V] (G : Multi V E) (f : Vec E) :
    G.boundary f = ∑ e, f e • G.col e := rfl

@[simp] lemma Multi.boundary_one [DecidableEq E] [DecidableEq V] (G : Multi V E)
    (e : E) : G.boundary (atOne e) = G.col e := by
  rw [Multi.boundary_apply, Finset.sum_eq_single e]
  · simp
  · intro i _ hi
    simp [atOne_ne hi.symm]
  · simp

/-- 支撑为非零流经的边。 -/
def edges (x : Vec E) : Finset E := Finset.univ.filter (fun i => x i ≠ 0)

@[simp] lemma mem_edges {x : Vec E} {e : E} : e ∈ edges x ↔ x e ≠ 0 := by
  simp [edges]

lemma edges_nonempty {x : Vec E} (h : x ≠ 0) : (edges x).Nonempty := by
  by_contra hn
  apply h
  ext i
  exact not_not.mp (fun hne => hn ⟨i, mem_edges.mpr hne⟩)

def length (d : E → ℝ) (x : Vec E) : ℝ := ∑ e ∈ edges x, d e

/-- 只用 s 中边的向量空间。 -/
def kept (s : Finset E) : Submodule ℚ (Vec E) where
  carrier := {f | ∀ i, i ∉ s → f i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro f g hf hg i hi
    simp [hf i hi, hg i hi]
  smul_mem' := by
    intro a f hf i hi
    simp [hf i hi]

omit [Fintype E] in
lemma mem_kept {s : Finset E} {x : Vec E} :
    x ∈ kept s ↔ ∀ e, e ∉ s → x e = 0 := Iff.rfl

lemma kept_edges {s : Finset E} {x : Vec E} : x ∈ kept s ↔ edges x ⊆ s := by
  rw [mem_kept]
  constructor
  · intro h e he
    exact of_not_not (fun hn => (mem_edges.mp he) (h e hn))
  · intro h e he
    exact not_not.mp (fun hn => he (h (mem_edges.mpr hn)))

lemma kept_mono {s t : Finset E} (h : s ⊆ t) : kept s ≤ kept t :=
  fun _ hx => kept_edges.mpr ((kept_edges.mp hx).trans h)

@[simp] lemma kept_univ : kept (Finset.univ : Finset E) = ⊤ := by
  ext x
  simp [kept_edges]

def cutSpace (K : Submodule ℚ (Vec E)) (s : Finset E) := K ⊓ kept s

lemma cut_mono (K : Submodule ℚ (Vec E)) {s t : Finset E} (h : s ⊆ t) :
    cutSpace K s ≤ cutSpace K t := inf_le_inf_left _ (kept_mono h)

def Multi.space [DecidableEq V] (G : Multi V E) := LinearMap.ker G.boundary

def Multi.onEdges [DecidableEq V] (G : Multi V E) (s : Finset E) :=
  cutSpace G.space s

lemma Multi.mem_onEdges [DecidableEq V] {G : Multi V E} {s : Finset E} {x : Vec E} :
    x ∈ G.onEdges s ↔ G.boundary x = 0 ∧ edges x ⊆ s :=
  and_congr_right' kept_edges

def Multi.rank [DecidableEq V] (G : Multi V E) : ℕ := finrank ℚ G.space

def Whole (x : Vec E) : Prop := ∀ e, ∃ n : ℤ, (n : ℚ) = x e

def Signed (x : Vec E) : Prop := ∀ e, x e = 0 ∨ x e = 1 ∨ x e = -1

omit [Fintype E] in
lemma Signed.whole {x : Vec E} (h : Signed x) : Whole x := by
  intro e
  rcases h e with h0 | h1 | hm
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩
  · exact ⟨-1, by simp [hm]⟩

omit [Fintype E] in
lemma Whole.sub_mul {x u : Vec E} (hx : Whole x) (hu : Whole u) (e : E) :
    Whole (x - x e • u) := by
  intro i
  obtain ⟨a, ha⟩ := hx i
  obtain ⟨b, hb⟩ := hx e
  obtain ⟨c, hc⟩ := hu i
  exact ⟨a - b * c, by simp [ha, hb, hc]⟩

/-- 极小非零支撑的有向单位圈。几何刻画在图论部分核对。 -/
structure Circuit (K : Submodule ℚ (Vec E)) (x : Vec E) : Prop where
  mem : x ∈ K
  ne : x ≠ 0
  signs : Signed x
  minimal : ∀ y ∈ K, edges y ⊂ edges x → y = 0

/-- 第 86–91 行的一次收费。只记录对原边的约束，不预设后续圈或基。
    blocked 表示抹去标记边会迫使整条二价链的流同时消失。 -/
structure Charge (K : Submodule ℚ (Vec E)) (d c : E → ℝ) (C : ℝ)
    (s : Finset E) where
  D : Finset E
  mark : E
  sub : D ⊆ s
  hit : mark ∈ D
  flow : Vec E
  live : flow ∈ cutSpace K s
  nz : flow mark ≠ 0
  blocked : ∀ x ∈ cutSpace K s, x mark = 0 → ∀ e ∈ D, x e = 0
  cost : length d flow * c mark ≤ C * ∑ e ∈ D, d e * c e

def IntCoords {n : ℕ} (u : Fin n → Vec E) (z : Fin n → ℤ) : Vec E :=
  ∑ i, (z i : ℚ) • u i

/-- 一组输出同时记录整数唯一展开、支撑、标记边三角性和总费用。 -/
structure Certificate (K : Submodule ℚ (Vec E)) (d c : E → ℝ) (C : ℝ)
    (s : Finset E) (n : ℕ) where
  cycle : Fin n → Vec E
  mark : Fin n → E
  circuit : ∀ i, Circuit K (cycle i)
  live : ∀ i, cycle i ∈ cutSpace K s
  diag : ∀ i, cycle i (mark i) = 1
  triangular : ∀ i j, i < j → cycle j (mark i) = 0
  lattice : ∀ x ∈ cutSpace K s, Whole x → ∃! z : Fin n → ℤ, IntCoords cycle z = x
  cost : ∑ i, length d (cycle i) * c (mark i) ≤ C * ∑ e ∈ s, d e * c e

theorem Certificate.distinct {K : Submodule ℚ (Vec E)} {d c : E → ℝ} {C : ℝ}
    {s : Finset E} {n : ℕ} (R : Certificate K d c C s n) :
    Function.Injective R.mark := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · have h0 := R.triangular i j h
    rw [hij, R.diag] at h0
    contradiction
  · exact h
  · have h0 := R.triangular j i h
    rw [← hij, R.diag] at h0
    contradiction


section Elimination
variable [DecidableEq E]
variable {K : Submodule ℚ (Vec E)} {d c : E → ℝ} {C : ℝ}
variable {s : Finset E}

lemma Charge.rest (P : Charge K d c C s) (x : Vec E) (hx : x ∈ cutSpace K s)
    (hz : x P.mark = 0) : x ∈ cutSpace K (s \ P.D) := by
  refine ⟨hx.1, kept_edges.mpr ?_⟩
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨kept_edges.mp hx.2 hi,
    fun hD => mem_edges.mp hi (P.blocked x hx hz i hD)⟩

lemma Charge.at_mark (P : Charge K d c C s) {x : Vec E}
    (hx : x ∈ cutSpace K (s \ P.D)) : x P.mark = 0 := by
  exact mem_kept.mp hx.2 _ (fun h => (Finset.mem_sdiff.mp h).2 P.hit)

lemma Charge.reduce (P : Charge K d c C s) {u x : Vec E}
    (hu : u ∈ cutSpace K s) (hone : u P.mark = 1) (hx : x ∈ cutSpace K s) :
    x - x P.mark • u ∈ cutSpace K (s \ P.D) := by
  apply P.rest _ ((cutSpace K s).sub_mem hx ((cutSpace K s).smul_mem _ hu))
  simp [hone]

/-- 删去整条收费链，圈秩恰好减一，孤立点和无圈树枝不计入。 -/
lemma Charge.rank_drop (P : Charge K d c C s) {u : Vec E}
    (hu : u ∈ cutSpace K s) (hone : u P.mark = 1) :
    finrank ℚ (cutSpace K s) = finrank ℚ (cutSpace K (s \ P.D)) + 1 := by
  have heq : cutSpace K s =
      cutSpace K (s \ P.D) ⊔ Submodule.span ℚ {u} := by
    refine le_antisymm ?_ (sup_le (cut_mono K Finset.sdiff_subset)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)))
    intro x hx
    apply Submodule.mem_sup.mpr
    exact ⟨x - x P.mark • u, P.reduce hu hone hx, x P.mark • u,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
  have hne : u ∉ cutSpace K (s \ P.D) := by
    intro h
    have := P.at_mark h
    rw [hone] at this
    contradiction
  rw [heq, Submodule.finrank_sup_span_singleton hne]

omit [Fintype E] [DecidableEq E] in
lemma coords_cons {n : ℕ} (u : Vec E) (v : Fin n → Vec E) (z : Fin (n+1) → ℤ) :
    IntCoords (Fin.cons u v) z =
      (z 0 : ℚ) • u + IntCoords v (fun i => z i.succ) := by
  simp [IntCoords, Fin.sum_univ_succ]

lemma Charge.coords_tail {n : ℕ} (P : Charge K d c C s)
    (R : Certificate K d c C (s \ P.D) n) (z : Fin n → ℤ) :
    IntCoords R.cycle z P.mark = 0 := by
  simp [IntCoords, Finset.sum_apply, fun i => P.at_mark (R.live i)]

lemma Charge.lattice_cons {n : ℕ} (P : Charge K d c C s)
    (R : Certificate K d c C (s \ P.D) n) {u : Vec E}
    (hu : u ∈ cutSpace K s) (hone : u P.mark = 1) (hz : Whole u) :
    ∀ x ∈ cutSpace K s, Whole x →
      ∃! z : Fin (n+1) → ℤ, IntCoords (Fin.cons u R.cycle) z = x := by
  intro x hx hw
  obtain ⟨a, ha⟩ := hw P.mark
  obtain ⟨z, hrepr, unique⟩ := R.lattice _ (P.reduce hu hone hx) (hw.sub_mul hz _)
  refine ⟨Fin.cons a z, ?_, ?_⟩
  · simp [coords_cons, ha, hrepr]
  · intro w hw'
    change IntCoords (Fin.cons u R.cycle) w = x at hw'
    rw [coords_cons] at hw'
    have h0 : (w 0 : ℚ) = x P.mark := by
      have h := congrFun hw' P.mark
      rw [Pi.add_apply, P.coords_tail R, add_zero, Pi.smul_apply, hone,
        smul_eq_mul, mul_one] at h
      exact h
    have heq : w 0 = a := by exact_mod_cast h0.trans ha.symm
    have ht : (fun i : Fin n => w i.succ) = z := by
      apply unique
      rw [h0, add_comm] at hw'
      exact eq_sub_of_add_eq hw'
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using heq
    · simpa using congrFun ht j

/-- 从每次实际删去的一条链推出全局估计。供下文的图化简与球增长引理调用。
    此层对线性子空间也适用。 -/
theorem eliminate
    (hd : ∀ e, 0 ≤ d e) (hc : ∀ e, 0 ≤ c e) (hC : 0 ≤ C)
    (pivot : ∀ t ⊆ s, cutSpace K t ≠ ⊥ → Nonempty (Charge K d c C t))
    (refineFlow : ∀ (x : Vec E) (p : E), x ∈ K → x p ≠ 0 →
      ∃ u, Circuit K u ∧ u p = 1 ∧ edges u ⊆ edges x)
    (n : ℕ) (hn : finrank ℚ (cutSpace K s) = n) :
    Nonempty (Certificate K d c C s n) := by
  suffices ∀ (t : Finset E), t ⊆ s → finrank ℚ (cutSpace K t) = n →
      Nonempty (Certificate K d c C t n) from this s (Finset.Subset.refl _) hn
  clear hn
  induction n with
  | zero =>
    intro t _ h
    have hbot : cutSpace K t = ⊥ := Submodule.finrank_eq_zero.mp h
    refine ⟨⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩⟩
    · intro x hx _
      rw [hbot, Submodule.mem_bot] at hx
      refine ⟨Fin.elim0, ?_, fun w _ => funext (fun i => Fin.elim0 i)⟩
      simp [IntCoords, hx]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_nonneg hC (sum_nonneg fun e _ => mul_nonneg (hd e) (hc e))
  | succ n ih =>
    intro t ht h
    have hne : cutSpace K t ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at h
      contradiction
    obtain ⟨P⟩ := pivot t ht hne
    obtain ⟨u, cu, hone, hsub⟩ := refineFlow _ P.mark P.live.1 P.nz
    have hu : u ∈ cutSpace K t :=
      ⟨cu.mem, kept_edges.mpr (hsub.trans (kept_edges.mp P.live.2))⟩
    rw [P.rank_drop hu hone] at h
    obtain ⟨R⟩ := ih (t \ P.D) (Finset.sdiff_subset.trans ht) (Nat.succ.inj h)
    refine ⟨⟨Fin.cons u R.cycle, Fin.cons P.mark R.mark, ?_, ?_, ?_, ?_,
      P.lattice_cons R hu hone cu.signs.whole, ?_⟩⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using cu
      · simpa using R.circuit j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu
      · simpa using (cut_mono K Finset.sdiff_subset (R.live j) : R.cycle j ∈ cutSpace K t)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hone
      · simpa using R.diag j
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · refine Fin.cases ?_ (fun a => ?_) i
        · intro _
          simpa using P.at_mark (R.live b)
        · intro hlt
          simpa using R.triangular a b (Fin.succ_lt_succ_iff.mp hlt)
    · have hlen : length d u ≤ length d P.flow :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hd i)
      have hp := (mul_le_mul_of_nonneg_right hlen (hc P.mark)).trans P.cost
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc
        _ ≤ _ := add_le_add hp R.cost
        _ = _ := by rw [← mul_add, add_comm, Finset.sum_sdiff P.sub]

end Elimination

section Minimal
variable [DecidableEq E]

/-- 固定一条非零边，先把它的流量归一，再在可行支撑中取最小者。 -/
lemma minimal_through (K : Submodule ℚ (Vec E)) (x : Vec E) (p : E)
    (hx : x ∈ K) (hp : x p ≠ 0) :
    ∃ u ∈ K, u p = 1 ∧ edges u ⊆ edges x ∧
      ∀ y ∈ K, edges y ⊂ edges u → y = 0 := by
  classical
  let S := (edges x).powerset.filter fun t => ∃ u ∈ K, u p = 1 ∧ edges u = t
  have nonempty : S.Nonempty := by
    let v := (x p)⁻¹ • x
    have hv : v p = 1 := by simp [v, hp]
    refine ⟨edges v, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      v, K.smul_mem _ hx, hv, rfl⟩⟩
    intro e he
    rw [mem_edges] at he ⊢
    exact fun h => he (by simp [v, h])
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image S Finset.card nonempty
  obtain ⟨ht', u, hu, hone, hu'⟩ := Finset.mem_filter.mp ht
  subst t
  have hs := Finset.mem_powerset.mp ht'
  have noSmaller (w : Vec E) (hw : w ∈ K) (ho : w p = 1)
      (hss : edges w ⊂ edges u) : False :=
    (Nat.not_lt.mpr (hmin (edges w) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hss.1.trans hs), w, hw, ho, rfl⟩)))
      (Finset.card_lt_card hss)
  refine ⟨u, hu, hone, hs, ?_⟩
  intro y hy hy'
  by_contra hne
  by_cases hzero : y p = 0
  · obtain ⟨a, ha⟩ := edges_nonempty hne
    have huA := hy'.1 ha
    have hya := mem_edges.mp ha
    let w := u - (u a / y a) • y
    have hw : w ∈ K := K.sub_mem hu (K.smul_mem _ hy)
    have hwp : w p = 1 := by simp [w, hzero, hone]
    have hwa : w a = 0 := by simp [w, div_mul_cancel₀ _ hya]
    have hsub : edges w ⊆ edges u := by
      intro i hi
      by_contra hi'
      have hyi : i ∉ edges y := fun h => hi' (hy'.1 h)
      simp only [mem_edges, ne_eq, not_not] at hi' hyi
      exact mem_edges.mp hi (by simp [w, hi', hyi])
    exact noSmaller w hw hwp ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨a, huA, fun h => mem_edges.mp h hwa⟩)
  · let w := (y p)⁻¹ • y
    have hs' : edges w ⊆ edges y := by
      intro i hi
      rw [mem_edges] at hi ⊢
      exact fun h => hi (by simp [w, h])
    exact noSmaller w (K.smul_mem _ hy) (by simp [w, hzero])
      ⟨hs'.trans hy'.1, fun h => hy'.2 (h.trans hs')⟩

end Minimal

section Cuts
variable [Fintype V] [DecidableEq V]

/-- 势差与边流的配对。 -/
def valueAt (φ : Vec V) : Vec V →ₗ[ℚ] ℚ where
  toFun v := ∑ i, φ i * v i
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma valueAt_unit (φ : Vec V) (i : V) : valueAt φ (atOne i) = φ i := by
  change ∑ j, φ j * atOne i j = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [atOne_ne hj.symm]
  · simp

lemma Multi.balance (G : Multi V E) (x : Vec E) (hx : x ∈ G.space) (φ : Vec V) :
    ∑ e, x e * (φ (G.src e) - φ (G.dst e)) = 0 := by
  have h := congrArg (valueAt φ) (show G.boundary x = 0 from hx)
  simpa [Multi.boundary_apply, Multi.col] using h

variable [DecidableEq E]

omit [Fintype E] in
lemma unit_kept {s : Finset E} {e : E} (he : e ∈ s) : atOne e ∈ kept s := by
  intro i hi
  exact atOne_ne (by rintro rfl; contradiction)

omit [Fintype V] in
/-- 从极小流中去掉两条边，取不经过其他边的割。用关联映射的像识别
    顶点是否在同一块，免去为平行边单独选择一条路。 -/
lemma Multi.cut_for_minimal (G : Multi V E) (u : Vec E) (p a : E)
    (hp : u p = 1) (ha : u a ≠ 0) (hne : a ≠ p)
    (hmin : ∀ y ∈ G.space, edges y ⊂ edges u → y = 0) :
    ∃ φ : Vec V, (∀ v, φ v = 0 ∨ φ v = 1) ∧ φ (G.src a) = 1 ∧
      φ (G.dst a) = 0 ∧
      ∀ e ∈ edges u, e ≠ p → e ≠ a → φ (G.src e) = φ (G.dst e) := by
  let T := ((edges u).erase p).erase a
  let W := (kept T).map G.boundary
  have notin : G.col a ∉ W := by
    rintro ⟨z, hz, hz'⟩
    let v := atOne a - z
    have hv : v ∈ G.space := by
      change G.boundary (atOne a - z) = 0
      rw [map_sub, G.boundary_one, hz', sub_self]
    have hsub : edges v ⊆ (edges u).erase p := by
      apply kept_edges.mp
      exact (kept _).sub_mem (unit_kept (Finset.mem_erase.mpr ⟨hne, mem_edges.mpr ha⟩))
        (kept_mono (Finset.erase_subset _ _) hz)
    have hp' : p ∈ edges u := mem_edges.mpr (by simp [hp])
    have hstrict : edges v ⊂ edges u :=
      ⟨hsub.trans (Finset.erase_subset _ _),
        fun h => Finset.notMem_erase _ _ (hsub (h hp'))⟩
    have h := congrFun (hmin v hv hstrict) a
    have hza : z a = 0 := mem_kept.mp hz a (Finset.notMem_erase _ _)
    simp [v, hza] at h
  classical
  let φ : Vec V := fun v => if atOne (G.src a) - atOne v ∈ W then 1 else 0
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [φ]
    split <;> simp
  · simp [φ]
  · change atOne (G.src a) - atOne (G.dst a) ∉ W at notin
    simp [φ, notin]
  · intro e he hep hea
    have hc : atOne (G.src e) - atOne (G.dst e) ∈ W :=
      ⟨atOne e, unit_kept (Finset.mem_erase.mpr ⟨hea, Finset.mem_erase.mpr ⟨hep, he⟩⟩),
        G.boundary_one e⟩
    have hiff : atOne (G.src a) - atOne (G.src e) ∈ W ↔
        atOne (G.src a) - atOne (G.dst e) ∈ W := by
      constructor
      · intro h
        simpa only [sub_add_sub_cancel] using W.add_mem h hc
      · intro h
        simpa only [sub_sub_sub_cancel_right] using W.sub_mem h hc
    simp only [φ, hiff]

/-- 极小支撑上的流，归一化一条边后所有非零系数均为正负一。
    证明只用既有顶点和边。割上只有两条边可贡献。 -/
theorem Multi.refineFlow (G : Multi V E) (x : Vec E) (p : E)
    (hx : x ∈ G.space) (hp : x p ≠ 0) :
    ∃ u, Circuit G.space u ∧ u p = 1 ∧ edges u ⊆ edges x := by
  obtain ⟨u, hu, h1, hs, hmin⟩ := minimal_through G.space x p hx hp
  have hne : u ≠ 0 := by intro h; simp [h] at h1
  refine ⟨u, ⟨hu, hne, ?_, hmin⟩, h1, hs⟩
  intro a
  by_cases ha : u a = 0
  · exact Or.inl ha
  by_cases hap : a = p
  · exact Or.inr (Or.inl (hap ▸ h1))
  obtain ⟨φ, hb, ht, hh, hc⟩ := G.cut_for_minimal u p a h1 ha hap hmin
  have h := G.balance u hu φ
  rw [← Finset.sum_subset (Finset.subset_univ ({a,p} : Finset E))] at h
  · rw [Finset.sum_pair hap, ht, hh, h1] at h
    rcases hb (G.src p) with hps | hps <;>
      rcases hb (G.dst p) with hpd | hpd <;>
      rw [hps, hpd] at h <;> norm_num at h <;>
      first | left; linarith | right; left; linarith | right; right; linarith
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    by_cases hzero : u i = 0
    · simp [hzero]
    · simp [hc i (mem_edges.mpr hzero) hi.2 hi.1]

end Cuts

section Bounds
variable [DecidableEq E]

/-- 坐标子空间的维数就是允许使用的标签数。 -/
lemma dim_kept (s : Finset E) : finrank ℚ (kept s) = s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have he : kept (∅ : Finset E) = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      rw [Submodule.mem_bot]
      exact funext fun i => mem_kept.mp hx i (by simp)
    rw [he, finrank_bot, card_empty]
  | @insert a s ha ih =>
    have hn : atOne a ∉ kept s := by
      intro h
      simpa using mem_kept.mp h a ha
    have he : kept (insert a s) = kept s ⊔ Submodule.span ℚ {atOne a} := by
      refine le_antisymm ?_ (sup_le (kept_mono (subset_insert _ _))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (unit_kept (by simp))))
      intro x hx
      refine Submodule.mem_sup.mpr ⟨x - x a • atOne a, ?_, x a • atOne a,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
      intro i hi
      by_cases h : a = i
      · subst i; simp
      · have hi' : x i = 0 := mem_kept.mp hx _ (by simp [hi, Ne.symm h])
        simp [hi', atOne_ne h]
    rw [he, Submodule.finrank_sup_span_singleton hn, ih, card_insert_of_notMem ha]

end Bounds

namespace Multi
variable [DecidableEq V]

def vertices (G : Multi V E) (s : Finset E) : Finset V :=
  s.image G.src ∪ s.image G.dst

omit [Fintype E] in
lemma src_mem (G : Multi V E) {e : E} {s : Finset E} (h : e ∈ s) :
    G.src e ∈ G.vertices s := mem_union.mpr (Or.inl (mem_image_of_mem _ h))

omit [Fintype E] in
lemma dst_mem (G : Multi V E) {e : E} {s : Finset E} (h : e ∈ s) :
    G.dst e ∈ G.vertices s := mem_union.mpr (Or.inr (mem_image_of_mem _ h))

def incident (G : Multi V E) (s : Finset E) (v : V) :=
  s.filter fun e => G.src e = v ∨ G.dst e = v

omit [Fintype E] in
lemma vertex_edge (G : Multi V E) {s : Finset E} {v : V} (h : v ∈ G.vertices s) :
    (G.incident s v).Nonempty := by
  rcases mem_union.mp h with h | h
  · obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact ⟨e, mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact ⟨e, mem_filter.mpr ⟨he, Or.inr rfl⟩⟩

/-- 自环在此处计两次。 -/
def degree (G : Multi V E) (s : Finset E) (v : V) : ℕ :=
  (s.filter fun e => G.src e = v).card + (s.filter fun e => G.dst e = v).card

variable [DecidableEq E]

omit [Fintype E] in
lemma inc_le_degree (G : Multi V E) (s : Finset E) (v : V) :
    (G.incident s v).card ≤ G.degree s v := by
  unfold degree
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro e he
  simp only [incident, mem_filter, mem_union] at he ⊢
  tauto

omit [Fintype E] in
lemma handshaking_local (G : Multi V E) (s : Finset E) (t : Finset V) :
    ∑ v ∈ t, G.degree s v =
      (s.filter fun e => G.src e ∈ t ∨ G.dst e ∈ t).card +
      (s.filter fun e => G.src e ∈ t ∧ G.dst e ∈ t).card := by
  let a := s.filter fun e => G.src e ∈ t
  let b := s.filter fun e => G.dst e ∈ t
  have hu : a ∪ b = s.filter fun e => G.src e ∈ t ∨ G.dst e ∈ t := by
    ext e
    simp only [a, b, mem_union, mem_filter]
    tauto
  have hi : a ∩ b = s.filter fun e => G.src e ∈ t ∧ G.dst e ∈ t := by
    ext e
    simp only [a, b, mem_inter, mem_filter]
    tauto
  simp only [degree, Finset.sum_add_distrib, sum_card_fiberwise_eq_card_filter]
  rw [← hu, ← hi]
  exact (card_union_add_card_inter a b).symm

omit [Fintype E] [DecidableEq E] in
lemma handshaking (G : Multi V E) (s : Finset E) :
    ∑ v ∈ G.vertices s, G.degree s v = 2 * s.card := by
  simp only [degree, Finset.sum_add_distrib, sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_true_of_mem (fun e he => G.src_mem he),
      Finset.filter_true_of_mem (fun e he => G.dst_mem he), two_mul]

variable [Fintype V]

/-- 原稿中从次数和推出点数上界的线性代数版本。关联像在顶点坐标中
    至少少一维，因为它的坐标和为零。此处允许有多个连通分支。 -/
lemma rank_bound (G : Multi V E) (s : Finset E) (t : Finset V)
    (ht : t.Nonempty) (ends : ∀ e ∈ s, G.src e ∈ t ∧ G.dst e ∈ t) :
    s.card + 1 ≤ t.card + finrank ℚ (G.onEdges s) := by
  let F := G.boundary.domRestrict (kept s)
  have hk : finrank ℚ (LinearMap.ker F) = finrank ℚ (G.onEdges s) := by
    rw [← Submodule.finrank_map_subtype_eq (kept s) (LinearMap.ker F)]
    rw [show LinearMap.ker F = _ from LinearMap.ker_domRestrict (kept s) G.boundary,
      Submodule.map_comap_subtype, inf_comm]
    rfl
  have hm : LinearMap.range F < kept t := by
    constructor
    · rintro _ ⟨⟨x,hx⟩,rfl⟩
      change G.boundary x ∈ kept t
      rw [G.boundary_apply]
      refine Submodule.sum_mem _ (fun e _ => ?_)
      by_cases he : e ∈ s
      · exact (kept t).smul_mem _ ((kept t).sub_mem
          (unit_kept (ends e he).1) (unit_kept (ends e he).2))
      · simp [mem_kept.mp hx e he]
    · intro h
      obtain ⟨v,hv⟩ := ht
      obtain ⟨x,hx⟩ := h (unit_kept hv)
      change G.boundary (x : Vec E) = atOne v at hx
      have hval := congrArg (valueAt (fun _ : V => 1)) hx
      simp [boundary_apply, col] at hval
  have hr : finrank ℚ (LinearMap.range F) < finrank ℚ (kept t) :=
    Submodule.finrank_strictMono hm
  have hdim := F.finrank_range_add_finrank_ker
  rw [hk, dim_kept] at hdim
  rw [dim_kept] at hr
  omega

lemma active_rank_bound (G : Multi V E) (s : Finset E)
    (h : s.Nonempty) :
    s.card + 1 ≤ (G.vertices s).card + finrank ℚ (G.onEdges s) := by
  obtain ⟨p,hp⟩ := h
  exact G.rank_bound s _ ⟨_, G.src_mem hp⟩ (fun _ he => ⟨G.src_mem he, G.dst_mem he⟩)

/-- 树枝剥离与二价点压缩之后，用于广度优先搜索的顶点数界。 -/
lemma reduced_size (G : Multi V E) (s : Finset E) (h : s.Nonempty)
    (hd : ∀ v ∈ G.vertices s, 3 ≤ G.degree s v) :
    (G.vertices s).card + 2 ≤ 2 * finrank ℚ (G.onEdges s) := by
  have h1 := G.active_rank_bound s h
  have h2 : (∑ _v ∈ G.vertices s, (3 : ℕ)) ≤ ∑ v ∈ G.vertices s, G.degree s v :=
    sum_le_sum hd
  rw [G.handshaking, sum_const, smul_eq_mul] at h2
  omega

end Multi

namespace Multi
variable [DecidableEq V]

/-- 连通的割刻画：沿每条边不变的二值标记，在非孤立顶点上为常值。 -/
def ConnectedOn (G : Multi V E) (s : Finset E) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ s, P (G.src e) ↔ P (G.dst e)) →
    ∀ v ∈ G.vertices s, ∀ w ∈ G.vertices s, P v → P w

/-- 以连通二正则边子图定义简单图圈。允许单自环和两条平行边。 -/
def SimpleCycle (G : Multi V E) (s : Finset E) : Prop :=
  s.Nonempty ∧ G.ConnectedOn s ∧ ∀ v ∈ G.vertices s, G.degree s v = 2

omit [Fintype E] in
lemma col_vanish (G : Multi V E) (e : E) (v : V)
    (h : ¬(G.src e = v ∨ G.dst e = v)) : G.col e v = 0 := by
  rw [not_or] at h
  simp [col, atOne, h.1, h.2]

lemma conservation (G : Multi V E) (x : Vec E) (hx : x ∈ G.space) (v : V) :
    ∑ i, x i * G.col i v = 0 := by
  have h := congrFun (show G.boundary x = 0 from hx) v
  simpa [boundary_apply, Finset.sum_apply] using h

lemma flow_connected (G : Multi V E) {x : Vec E} (h : Circuit G.space x) :
    G.ConnectedOn (edges x) := by
  classical
  intro P hp v hv w hw hvp
  by_contra hwp
  let y : Vec E := fun i => if P (G.src i) then x i else 0
  have aux (i : E) (j : V) :
      y i * G.col i j = (if P j then x i * G.col i j else 0) := by
    by_cases hi : i ∈ edges x
    · by_cases hj : G.src i = j ∨ G.dst i = j
      · have hpj : P (G.src i) ↔ P j := by
          rcases hj with rfl | rfl
          · exact Iff.rfl
          · exact hp i hi
        by_cases hP : P j
        · simp [y, hpj, hP]
        · simp [y, hpj, hP]
      · simp [G.col_vanish i j hj]
    · simp only [mem_edges, ne_eq, not_not] at hi
      simp [y, hi]
  have hy : y ∈ G.space := by
    change G.boundary y = 0
    funext j
    simp only [boundary_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, aux]
    by_cases hj : P j
    · simpa [hj] using G.conservation x h.mem j
    · simp [hj]
  have hs : edges y ⊆ edges x := by
    intro e he
    exact mem_edges.mpr (fun h0 => mem_edges.mp he (by simp [y, h0]))
  obtain ⟨b, hb⟩ := G.vertex_edge hw
  obtain ⟨hb', hbw⟩ := mem_filter.mp hb
  have hpb : ¬P (G.src b) := by
    rcases hbw with rfl | rfl
    · exact hwp
    · exact mt (hp b hb').mp hwp
  have hlt : edges y ⊂ edges x := (Finset.ssubset_iff_of_subset hs).mpr
    ⟨b, hb', fun hnon => mem_edges.mp hnon (by simp [y, hpb])⟩
  obtain ⟨a, ha⟩ := G.vertex_edge hv
  obtain ⟨ha', hav⟩ := mem_filter.mp ha
  have hpa : P (G.src a) := by
    rcases hav with rfl | rfl
    · exact hvp
    · exact (hp a ha').mpr hvp
  have hy0 := congrFun (h.minimal y hy hlt) a
  exact mem_edges.mp ha' (by simpa [y, hpa] using hy0)

variable [DecidableEq E]

lemma flow_degree (G : Multi V E) {x : Vec E} (h : x ∈ G.space)
    (v : V) (hv : v ∈ G.vertices (edges x)) : 2 ≤ G.degree (edges x) v := by
  by_contra! hl
  obtain ⟨e,he⟩ := G.vertex_edge hv
  obtain ⟨he', hev⟩ := mem_filter.mp he
  have hc : (G.incident (edges x) v).card ≤ 1 :=
    (G.inc_le_degree _ _).trans (by omega)
  have hone := G.conservation x h v
  rw [Finset.sum_eq_single e] at hone
  · have hz := (mul_eq_zero.mp hone).resolve_left (mem_edges.mp he')
    have hs : G.src e = v ∧ G.dst e = v := by
      rcases hev with h1 | h1
      · refine ⟨h1, ?_⟩
        by_contra hn
        simp [col, atOne, h1, hn] at hz
      · refine ⟨?_, h1⟩
        by_contra hn
        simp [col, atOne, h1, hn] at hz
    have hsrc : 0 < ((edges x).filter fun i => G.src i = v).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he',hs.1⟩⟩
    have hdst : 0 < ((edges x).filter fun i => G.dst i = v).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he',hs.2⟩⟩
    unfold degree at hl
    omega
  · intro i _ hi
    by_cases hi' : i ∈ edges x
    · have hn : ¬ (G.src i = v ∨ G.dst i = v) :=
        fun hv' => hi (Finset.card_le_one.mp hc i (mem_filter.mpr ⟨hi',hv'⟩) e he)
      simp [G.col_vanish _ _ hn]
    · simp only [mem_edges, ne_eq, not_not] at hi'
      simp [hi']
  · simp

variable [Fintype V]

/-- 代数刻画到实际简单图圈的桥。删去支撑中任何一边后，剩余关联列独立。
    这给出边数不超过点数。守恒排除度一，而次数和迫使每个度恰为二。 -/
theorem circuit_is_simple (G : Multi V E) {x : Vec E} (h : Circuit G.space x) :
    G.SimpleCycle (edges x) := by
  have hs := edges_nonempty h.ne
  refine ⟨hs, G.flow_connected h, ?_⟩
  obtain ⟨p, hp⟩ := hs
  have hzero : G.onEdges ((edges x).erase p) = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨hy', hys⟩ := mem_onEdges.mp hy
    rw [Submodule.mem_bot]
    apply h.minimal y hy'
    exact ⟨hys.trans (erase_subset _ _),
      fun t => Finset.notMem_erase _ _ (hys (t hp))⟩
  have hcard := G.rank_bound ((edges x).erase p) (G.vertices (edges x))
    ⟨_, G.src_mem hp⟩ (fun e he => ⟨G.src_mem (mem_erase.mp he).2, G.dst_mem (mem_erase.mp he).2⟩)
  rw [hzero, finrank_bot, add_zero, card_erase_add_one hp] at hcard
  intro v hv
  have hlo := G.flow_degree h.mem v hv
  by_contra hneq
  have hlt : (∑ _ ∈ G.vertices (edges x), (2 : ℕ)) <
      ∑ w ∈ G.vertices (edges x), G.degree (edges x) w :=
    sum_lt_sum (G.flow_degree h.mem) ⟨v,hv,by omega⟩
  rw [sum_const, smul_eq_mul, G.handshaking] at hlt
  omega

end Multi

theorem Certificate.simple {G : Multi V E} [Fintype V] [DecidableEq V] [DecidableEq E]
    {d c : E → ℝ} {C : ℝ} {s : Finset E} {n : ℕ}
    (R : Certificate G.space d c C s n) (i : Fin n) : G.SimpleCycle (edges (R.cycle i)) :=
  G.circuit_is_simple (R.circuit i)

/-- 原文中的实数对数因子。 -/
def logFactor (r : ℕ) : ℝ := Real.log (2 * (r : ℝ)) / Real.log 2

/-- 采用整数搜索深度 ⌊log₂ r⌋ + 1。总不超过 log₂(2r)。 -/
def depth (r : ℕ) := Nat.log 2 r + 1

lemma depth_pos (r : ℕ) : 1 ≤ depth r := by unfold depth; omega

lemma depth_le_log {r : ℕ} (hr : 0 < r) : (depth r : ℝ) ≤ logFactor r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hp : (2 : ℝ) ^ Nat.log 2 r ≤ r := by
    exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  rw [logFactor, le_div_iff₀ h2, Real.log_mul (by norm_num) hr'.ne']
  unfold depth
  push_cast
  linarith

lemma logFactor_one_le {r : ℕ} (hr : 0 < r) : 1 ≤ logFactor r := by
  exact (show (1 : ℝ) ≤ depth r by exact_mod_cast depth_pos r).trans (depth_le_log hr)

section SupportArithmetic
variable [DecidableEq E]
@[simp] theorem edges_unit (e : E) : edges (atOne e) = {e} := by
  ext i
  by_cases h : e = i
  · subst i; simp
  · simp [atOne_ne h, Ne.symm h]

lemma size_add (x y : Vec E) :
    (edges (x + y)).card ≤ (edges x).card + (edges y).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  by_contra hn
  simp only [mem_union, mem_edges, ne_eq, not_or, not_not] at hn
  exact mem_edges.mp hi (by simp [hn.1, hn.2])

lemma size_sub (x y : Vec E) :
    (edges (x - y)).card ≤ (edges x).card + (edges y).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  by_contra hn
  simp only [mem_union, mem_edges, ne_eq, not_or, not_not] at hn
  exact mem_edges.mp hi (by simp [hn.1, hn.2])
end SupportArithmetic

namespace Multi
variable [DecidableEq V] [DecidableEq E]
open scoped Classical

/-- 广度优先搜索的层球。一个见证流把一单位从根送到给定端点，
    支撑边数不超过层数。球只含非孤立顶点。 -/
def ball (G : Multi V E) (s : Finset E) (root : V) (j : ℕ) : Finset V :=
  (G.vertices s).filter fun v =>
    ∃ x ∈ kept s, G.boundary x = atOne v - atOne root ∧ (edges x).card ≤ j

omit [DecidableEq E] in
lemma root_in (G : Multi V E) {s : Finset E} {o : V} (ho : o ∈ G.vertices s) (j : ℕ) :
    o ∈ G.ball s o j := by
  refine mem_filter.mpr ⟨ho, 0, (kept s).zero_mem, by simp, ?_⟩
  simp [edges]

omit [DecidableEq E] in
lemma ball_mono (G : Multi V E) (s : Finset E) (o : V) (j : ℕ) :
    G.ball s o j ⊆ G.ball s o (j+1) := by
  intro v hv
  obtain ⟨ht, x, hx, hb, hc⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨ht, x, hx, hb, Nat.le_succ_of_le hc⟩

lemma ball_step (G : Multi V E) (s : Finset E) (o : V) (j : ℕ)
    {e : E} (he : e ∈ s) (hv : G.src e ∈ G.ball s o j ∨ G.dst e ∈ G.ball s o j) :
    G.src e ∈ G.ball s o (j+1) ∧ G.dst e ∈ G.ball s o (j+1) := by
  rcases hv with hv | hv
  · obtain ⟨_, x, hx, hb, hc⟩ := mem_filter.mp hv
    refine ⟨G.ball_mono _ _ _ hv, mem_filter.mpr ⟨G.dst_mem he,
      x - atOne e, (kept s).sub_mem hx (unit_kept he), ?_, ?_⟩⟩
    · rw [map_sub, hb, G.boundary_one, col]
      abel
    · have h := size_sub x (atOne e)
      rw [edges_unit, card_singleton] at h
      omega
  · obtain ⟨_, x, hx, hb, hc⟩ := mem_filter.mp hv
    refine ⟨mem_filter.mpr ⟨G.src_mem he, x + atOne e, (kept s).add_mem hx
      (unit_kept he), ?_, ?_⟩, G.ball_mono _ _ _ hv⟩
    · rw [map_add, hb, G.boundary_one, col]
      abel
    · have h := size_add x (atOne e)
      rw [edges_unit, card_singleton] at h
      omega

variable [Fintype V]

/-- 若端点势差恰好恢复每条边的单位向量，则没有非零圈流。 -/
lemma forest_of_potentials (G : Multi V E) (s : Finset E)
    (T : V → Vec E) (ht : ∀ e ∈ s, T (G.src e) - T (G.dst e) = atOne e) :
    G.onEdges s = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  have h := G.balance x hx.1 (fun v => T v i)
  have he : ∀ e, x e * (T (G.src e) i - T (G.dst e) i) = x e * atOne e i := by
    intro e
    by_cases hs : e ∈ s
    · rw [← ht e hs, Pi.sub_apply]
    · simp [mem_kept.mp hx.2 e hs]
  simp_rw [he] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    simp [atOne_ne hj]
  · simp

/-- 若没有短圈，半径 j 的球所接触的全部边组成森林。对每个端点选
    一条根流。若一条边不同于端点两根流之差，就产生至多 2j+2 条边的圈流。 -/
lemma ball_forest (G : Multi V E) (s : Finset E) (o : V) (j : ℕ)
    (hn : ∀ x ∈ G.onEdges s, (edges x).card ≤ 2*j+2 → x = 0) :
    G.onEdges (s.filter fun e => G.src e ∈ G.ball s o j ∨ G.dst e ∈ G.ball s o j) = ⊥ := by
  have choice : ∀ v, ∃ x : Vec E, v ∈ G.ball s o (j+1) →
      x ∈ kept s ∧ G.boundary x = atOne v - atOne o ∧ (edges x).card ≤ j+1 ∧
        (v ∈ G.ball s o j → (edges x).card ≤ j) := by
    intro v
    by_cases hv : v ∈ G.ball s o j
    · obtain ⟨_,x,hx,hb,hc⟩ := mem_filter.mp hv
      exact ⟨x, fun _ => ⟨hx,hb,Nat.le_succ_of_le hc,fun _ => hc⟩⟩
    by_cases hv' : v ∈ G.ball s o (j+1)
    · obtain ⟨_,x,hx,hb,hc⟩ := mem_filter.mp hv'
      exact ⟨x, fun _ => ⟨hx,hb,hc,fun h => (hv h).elim⟩⟩
    exact ⟨0, fun h => (hv' h).elim⟩
  choose T hT using choice
  apply G.forest_of_potentials _ T
  intro e he
  obtain ⟨hs, hball⟩ := mem_filter.mp he
  obtain ⟨hsr, hds⟩ := G.ball_step s o j hs hball
  obtain ⟨hx,hx',hx1,hx2⟩ := hT _ hsr
  obtain ⟨hy,hy',hy1,hy2⟩ := hT _ hds
  apply sub_eq_zero.mp
  apply hn
  · refine ⟨?_, (kept s).sub_mem ((kept s).sub_mem hx hy) (unit_kept hs)⟩
    change G.boundary _ = 0
    rw [map_sub, map_sub, hx', hy', G.boundary_one, col]
    abel
  · have hl := size_sub (T (G.src e)) (T (G.dst e))
    have hu := size_sub (T (G.src e) - T (G.dst e)) (atOne e)
    rw [edges_unit, card_singleton] at hu
    rcases hball with h | h
    · have := hx2 h
      omega
    · have := hy2 h
      omega

/-- 在无短圈的假设下，数球内边和接触球的边。两组都是森林，
    所以 |B(j+1)| ≥ 2|B(j)|+2。这正是原稿的广度优先增长。 -/
lemma ball_grows (G : Multi V E) (s : Finset E) (o : V) (ho : o ∈ G.vertices s)
    (hd : ∀ v ∈ G.vertices s, 3 ≤ G.degree s v) (j : ℕ)
    (hn : ∀ x ∈ G.onEdges s, (edges x).card ≤ 2*j+2 → x = 0) :
    2 * (G.ball s o j).card + 2 ≤ (G.ball s o (j+1)).card := by
  let A := s.filter fun e => G.src e ∈ G.ball s o j ∨ G.dst e ∈ G.ball s o j
  let B := s.filter fun e => G.src e ∈ G.ball s o j ∧ G.dst e ∈ G.ball s o j
  have hA : G.onEdges A = ⊥ := G.ball_forest _ _ _ hn
  have hBA : B ⊆ A := by
    intro e he
    obtain ⟨hs,hsrc,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs,Or.inl hsrc⟩
  have hB : G.onEdges B = ⊥ :=
    le_bot_iff.mp ((cut_mono G.space hBA).trans (le_of_eq hA))
  have a := G.rank_bound A (G.ball s o (j+1)) ⟨o,G.root_in ho _⟩
    (fun _ he => G.ball_step s o j (mem_filter.mp he).1 (mem_filter.mp he).2)
  have b := G.rank_bound B (G.ball s o j) ⟨o,G.root_in ho _⟩ (fun _ he => (mem_filter.mp he).2)
  rw [hA, finrank_bot] at a
  rw [hB, finrank_bot] at b
  have lo : (∑ _ ∈ G.ball s o j, (3 : ℕ)) ≤ ∑ v ∈ G.ball s o j, G.degree s v :=
    Finset.sum_le_sum fun v hv => hd v (mem_filter.mp hv).1
  rw [sum_const, smul_eq_mul, G.handshaking_local] at lo
  change (G.ball s o j).card * 3 ≤ A.card + B.card at lo
  omega

/-- 对所有边端点度至少三的余图，找到一条支撑不超过 2L_r 的非零圈流。
    用整深度先证明更强的离散边数界。 -/
theorem short_flow (G : Multi V E) (s : Finset E) (hs : s.Nonempty)
    (hd : ∀ v ∈ G.vertices s, 3 ≤ G.degree s v) {r : ℕ}
    (hr : finrank ℚ (G.onEdges s) ≤ r) :
    ∃ x ∈ G.onEdges s, x ≠ 0 ∧ (edges x).card ≤ 2 * depth r := by
  by_contra bad
  obtain ⟨p,hp⟩ := hs
  let o := G.src p
  have ho : o ∈ G.vertices s := G.src_mem hp
  have lower : ∀ j ≤ depth r, 2 ^ (j+1) ≤ (G.ball s o j).card + 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := Finset.card_pos.mpr (show (G.ball s o 0).Nonempty from ⟨o,G.root_in ho _⟩)
      exact Nat.add_le_add_right h 1
    | succ j ih =>
      intro h
      have lo := ih (by omega)
      have gr := G.ball_grows s o ho hd j (by
        intro x hx hc
        by_contra hn
        exact bad ⟨x,hx,hn,by omega⟩)
      rw [pow_succ]
      omega
  have hs' := G.reduced_size s ⟨p,hp⟩ hd
  have top : (G.ball s o (depth r)).card ≤ (G.vertices s).card :=
    card_le_card (Finset.filter_subset _ _)
  have endB := lower (depth r) le_rfl
  rw [pow_succ] at endB
  have hpwr : r < 2 ^ depth r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  omega

end Multi

namespace Multi

section Suppression
variable [DecidableEq V] [DecidableEq E]

/-- 从原图的两条二价链边 a,b 中保留 b。把 b 在 v 上的端点移到
    a 的另一个端点。允许两边平行，此时合并后产生一条自环。 -/
def bypass (G : Multi V E) (v : V) (a b : E) : Multi V E :=
  let other := if G.src a = v then G.dst a else G.src a
  ⟨fun i => if i = b ∧ G.src b = v then other else G.src i,
   fun i => if i = b ∧ G.dst b = v then other else G.dst i⟩

/-- 取与 b 同流的 a 的符号。 -/
def sign (G : Multi V E) (v : V) (a b : E) : ℚ :=
  -(G.col b v) * (G.col a v)

omit [Fintype E] in
lemma bypass_col (G : Multi V E) {v : V} {a b : E}
    (ha : G.src a = v ∨ G.dst a = v) (hb : G.src b = v ∨ G.dst b = v)
    (ha' : G.src a ≠ G.dst a) (hb' : G.src b ≠ G.dst b) :
    (G.bypass v a b).col b = G.col b + G.sign v a b • G.col a := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hn : G.dst a ≠ v := ha ▸ ha'.symm
    have hn' : G.dst b ≠ v := hb ▸ hb'.symm
    simp [bypass, sign, col, ha, hb, hn', atOne_ne hn, atOne_ne hn']
  · have hn : G.dst a ≠ v := ha ▸ ha'.symm
    have hn' : G.src b ≠ v := hb ▸ hb'
    simp [bypass, sign, col, ha, hb, hn', atOne_ne hn, atOne_ne hn']
  · have hn : G.src a ≠ v := ha ▸ ha'
    have hn' : G.dst b ≠ v := hb ▸ hb'.symm
    simp [bypass, sign, col, ha, hb, hn, hn', atOne_ne hn, atOne_ne hn']
  · have hn : G.src a ≠ v := ha ▸ ha'
    have hn' : G.src b ≠ v := hb ▸ hb'
    simp [bypass, sign, col, ha, hb, hn, hn', atOne_ne hn, atOne_ne hn']

/-- 把压缩图上的流送回同一边标签空间，补上被抑制的坐标。 -/
def expandAt (a b : E) (σ : ℚ) : Vec E →ₗ[ℚ] Vec E where
  toFun y := y + (σ * y b) • atOne a
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, add_smul]
    abel
  map_smul' z f := by
    simp [smul_add, mul_smul, smul_comm σ z]

/-- 擦除 a 坐标。 -/
def eraseAt (a : E) : Vec E →ₗ[ℚ] Vec E where
  toFun x := x - x a • atOne a
  map_add' f g := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' z f := by simp [smul_sub, mul_smul]

omit [Fintype E] in
lemma expandAt_ne {a b i : E} {σ : ℚ} {x : Vec E} (h : a ≠ i) :
    expandAt a b σ x i = x i := by
  change (x + (σ * x b) • atOne a) i = _
  simp [atOne_ne h]

omit [Fintype E] in
lemma eraseAt_ne {a i : E} {x : Vec E} (h : a ≠ i) :
    eraseAt a x i = x i := by
  change (x - x a • atOne a) i = _
  simp [atOne_ne h]

omit [Fintype E] in
lemma eraseAt_kept {a : E} {s : Finset E} {x : Vec E} (hx : x ∈ kept s) :
    eraseAt a x ∈ kept (s.erase a) := by
  intro i hi
  by_cases he : a = i
  · subst i
    change (x - x a • atOne a) a = _
    simp
  · rw [eraseAt_ne he]
    exact mem_kept.mp hx i (fun h => hi (mem_erase.mpr ⟨Ne.symm he,h⟩))

/-- 压缩仅改动 b 的关联列，展开流的边界与压缩后的边界完全相同。 -/
lemma bypass_boundary (G : Multi V E) {v : V} {a b : E}
    (ha : G.src a = v ∨ G.dst a = v) (hb : G.src b = v ∨ G.dst b = v)
    (ha' : G.src a ≠ G.dst a) (hb' : G.src b ≠ G.dst b) (y : Vec E) :
    (G.bypass v a b).boundary y = G.boundary (expandAt a b (G.sign v a b) y) := by
  change _ = G.boundary (y + (G.sign v a b * y b) • atOne a)
  rw [map_add, map_smul, boundary_one, add_comm, ← sub_eq_iff_eq_add]
  rw [boundary_apply, boundary_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · rw [G.bypass_col ha hb ha' hb', smul_add, add_sub_cancel_left,
      smul_smul, mul_comm]
  · intro i _ h
    have hi : (G.bypass v a b).col i = G.col i := by simp [bypass, col, h]
    rw [hi, sub_self]
  · simp

omit [DecidableEq E] in
lemma vertex_sum (G : Multi V E) {s : Finset E} {x : Vec E}
    (hx : x ∈ G.onEdges s) (v : V) :
    ∑ e ∈ G.incident s v, x e * G.col e v = 0 := by
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · exact G.conservation x hx.1 v
  · intro i _ hi
    by_cases hs : i ∈ s
    · have hn : ¬ (G.src i = v ∨ G.dst i = v) := fun h => hi (mem_filter.mpr ⟨hs, h⟩)
      simp [G.col_vanish i v hn]
    · simp [mem_kept.mp hx.2 i hs]

omit [Fintype E] [DecidableEq E] in
lemma col_sq (G : Multi V E) {v : V} {a : E} (h : G.src a = v ∨ G.dst a = v)
    (hn : G.src a ≠ G.dst a) : G.col a v * G.col a v = 1 := by
  rcases h with h | h
  · have hn' : G.dst a ≠ v := h ▸ hn.symm
    simp [col, h, atOne_ne hn']
  · have hn' : G.src a ≠ v := h ▸ hn
    simp [col, h, atOne_ne hn']

omit [DecidableEq E] in
/-- 一价顶点上的流必为零。 -/
lemma leaf_zero (G : Multi V E) {v : V} {a : E} {s : Finset E}
    (hv : G.incident s v = {a}) (hn : G.src a ≠ G.dst a)
    {x : Vec E} (hx : x ∈ G.onEdges s) : x a = 0 := by
  have ha : a ∈ G.incident s v := by rw [hv]; simp
  have hs := G.col_sq (mem_filter.mp ha).2 hn
  have h := G.vertex_sum hx v
  rw [hv, sum_singleton] at h
  calc
    _ = x a * (G.col a v * G.col a v) := by rw [hs, mul_one]
    _ = 0 := by rw [← mul_assoc, h, zero_mul]

/-- 二价顶点上的两个非自环坐标只差一个符号。 -/
lemma two_relation (G : Multi V E) {s : Finset E} {v : V} {a b : E}
    (hab : a ≠ b) (hv : G.incident s v = {a,b}) (hn : G.src a ≠ G.dst a)
    {x : Vec E} (hx : x ∈ G.onEdges s) :
    x a = G.sign v a b * x b := by
  have ha : a ∈ G.incident s v := by rw [hv]; simp
  have hs := G.col_sq (mem_filter.mp ha).2 hn
  have h := G.vertex_sum hx v
  rw [hv, sum_pair hab] at h
  have he : x a * G.col a v = -(x b * G.col b v) := eq_neg_of_add_eq_zero_left h
  calc
    _ = x a * (G.col a v * G.col a v) := by rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, he]; unfold sign; ring

omit [Fintype E] in
lemma expand_erase {a b : E} {x : Vec E} {σ : ℚ}
    (hab : a ≠ b) (h : x a = σ * x b) :
    expandAt a b σ (eraseAt a x) = x := by
  change eraseAt a x + (σ * eraseAt a x b) • atOne a = x
  rw [eraseAt_ne hab, ← h]
  exact sub_add_cancel _ _

omit [Fintype E] in
lemma erase_expand {a b : E} {y : Vec E} {σ : ℚ} (hy : y a = 0) :
    eraseAt a (expandAt a b σ y) = y := by
  change y + (σ * y b) • atOne a - (y + (σ * y b) • atOne a) a • atOne a = y
  simp [hy]

/-- 压缩的坐标映射在圈空间上是满射且有显式逆。 -/
lemma bypass_space (G : Multi V E) {s : Finset E} {v : V} {a b : E}
    (hab : a ≠ b) (hv : G.incident s v = {a,b})
    (ha' : G.src a ≠ G.dst a) (hb' : G.src b ≠ G.dst b) :
    (G.onEdges s).map (eraseAt a) = (G.bypass v a b).onEdges (s.erase a) := by
  have ha : a ∈ G.incident s v := by rw [hv]; simp
  have hb : b ∈ G.incident s v := by rw [hv]; simp
  have he := G.bypass_boundary (mem_filter.mp ha).2 (mem_filter.mp hb).2 ha' hb'
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_, eraseAt_kept hx.2⟩
    change (G.bypass v a b).boundary _ = 0
    rw [he, expand_erase hab (G.two_relation hab hv ha' hx)]
    exact hx.1
  · intro hy
    have hya := mem_kept.mp hy.2 a (notMem_erase _ _)
    refine ⟨expandAt a b (G.sign v a b) y, ⟨?_, ?_⟩, erase_expand hya⟩
    · change G.boundary _ = 0
      rw [← he]
      exact hy.1
    · exact (kept s).add_mem (kept_mono (erase_subset a s) hy.2)
        ((kept s).smul_mem _ (unit_kept (mem_filter.mp ha).1))

end Suppression
end Multi

section Pull
variable [DecidableEq E]

/-- 合并两条边时保留较便宜的标签 b，同时计入 a 的长度。 -/
def longer (d : E → ℝ) (a b i : E) : ℝ := d i + if i = b then d a else 0

def inflate (a b : E) (D : Finset E) : Finset E := if b ∈ D then insert a D else D

omit [Fintype E] in
lemma inflate_mem {a b i : E} {D : Finset E} :
    i ∈ inflate a b D ↔ i ∈ D ∨ (i = a ∧ b ∈ D) := by
  by_cases h : b ∈ D <;> simp [inflate, h, or_comm]

omit [Fintype E] in
lemma longer_nonneg {d : E → ℝ} (hd : ∀ i, 0 ≤ d i) (a b i : E) :
    0 ≤ longer d a b i := by
  unfold longer
  split
  · exact add_nonneg (hd _) (hd _)
  · simpa using hd i

omit [Fintype E] in
lemma inflate_length (d : E → ℝ) {a b : E} {D : Finset E} (ha : a ∉ D) :
    (∑ i ∈ inflate a b D, d i) = ∑ i ∈ D, longer d a b i := by
  simp only [longer, sum_add_distrib, sum_ite_eq']
  by_cases h : b ∈ D
  · simp [inflate, h, sum_insert ha, add_comm]
  · simp [inflate, h]

omit [Fintype E] in
lemma inflate_budget (d c : E → ℝ) {a b : E} {D : Finset E}
    (ha : a ∉ D) (hd : 0 ≤ d a) (hc : c b ≤ c a) :
    (∑ i ∈ D, longer d a b i * c i) ≤ ∑ i ∈ inflate a b D, d i * c i := by
  simp only [longer, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq']
  by_cases h : b ∈ D
  · simp only [inflate, h, ↓reduceIte, sum_insert ha]
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left hc hd) le_rfl
  · simp [inflate, h]

namespace Multi
variable [DecidableEq V]

/-- 二价压缩不消灭最后一个非零圈。 -/
lemma bypass_nonempty (G : Multi V E) {s : Finset E} {v : V} {a b : E}
    (hab : a ≠ b) (hv : G.incident s v = {a,b})
    (ha' : G.src a ≠ G.dst a) (hb' : G.src b ≠ G.dst b)
    (hk : G.onEdges s ≠ ⊥) : (G.bypass v a b).onEdges (s.erase a) ≠ ⊥ := by
  rw [← G.bypass_space hab hv ha' hb']
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hk
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨eraseAt a x, ⟨x,hx,rfl⟩, ?_⟩
  intro h
  have he := expand_erase hab (G.two_relation hab hv ha' hx)
  rw [h, map_zero] at he
  exact hne he.symm

/-- 把压缩图的一次收费完整拉回。若 b 被收费，则 a 也被收费，
    但 c(b) ≤ c(a)，故较长的新边不会超出原来两条边的预算。 -/
lemma pull_charge (G : Multi V E) {s : Finset E} {v : V} {a b : E}
    {d c : E → ℝ} {C : ℝ}
    (hab : a ≠ b) (hv : G.incident s v = {a,b})
    (ha' : G.src a ≠ G.dst a) (hb' : G.src b ≠ G.dst b)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, 0 ≤ c i) (hC : 0 ≤ C) (hba : c b ≤ c a)
    (P : Charge (G.bypass v a b).space (longer d a b) c C (s.erase a)) :
    Nonempty (Charge G.space d c C s) := by
  have ha : a ∈ G.incident s v := by rw [hv]; simp
  have hsa := (mem_filter.mp ha).1
  have him := G.bypass_space hab hv ha' hb'
  have hflow : P.flow ∈ (G.onEdges s).map (eraseAt a) := by rw [him]; exact P.live
  obtain ⟨x, hx, hxP⟩ := hflow
  have hm : a ≠ P.mark := (mem_erase.mp (P.sub P.hit)).1.symm
  have hproj (i : E) (hi : a ≠ i) : x i = P.flow i := by
    rw [← hxP, eraseAt_ne hi]
  have hsub : edges x ⊆ inflate a b (edges P.flow) := by
    intro i hi
    rw [inflate_mem]
    by_cases h : a = i
    · subst i
      refine Or.inr ⟨rfl, mem_edges.mpr ?_⟩
      rw [← hproj b hab]
      intro hb
      exact mem_edges.mp hi (by rw [G.two_relation hab hv ha' hx, hb, mul_zero])
    · exact Or.inl (mem_edges.mpr (by rw [← hproj i h]; exact mem_edges.mp hi))
  have hno : a ∉ P.D := fun haD => notMem_erase _ _ (P.sub haD)
  have hno' : a ∉ edges P.flow :=
    fun h => notMem_erase _ _ (kept_edges.mp P.live.2 h)
  refine ⟨⟨inflate a b P.D, P.mark, ?_, inflate_mem.mpr (Or.inl P.hit),
    x, hx, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases inflate_mem.mp hi with h | ⟨rfl,_⟩
    · exact (mem_erase.mp (P.sub h)).2
    · exact hsa
  · rw [hproj P.mark hm]
    exact P.nz
  · intro y hy hym i hi
    have hy' : eraseAt a y ∈ (G.bypass v a b).onEdges (s.erase a) := by
      rw [← him]
      exact ⟨y,hy,rfl⟩
    have hb (j : E) (hj : j ∈ P.D) : y j = 0 := by
      have h := P.blocked _ hy' (by rw [eraseAt_ne hm]; exact hym) j hj
      rwa [eraseAt_ne (mem_erase.mp (P.sub hj)).1.symm] at h
    rcases inflate_mem.mp hi with hi' | ⟨rfl,hb'⟩
    · exact hb i hi'
    · rw [G.two_relation hab hv ha' hy, hb _ hb', mul_zero]
  · have hl : length d x ≤ length (longer d a b) P.flow := by
      unfold length
      rw [← inflate_length _ hno']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hd i)
    exact (mul_le_mul_of_nonneg_right hl (hc _)).trans (P.cost.trans
      (mul_le_mul_of_nonneg_left (inflate_budget _ _ hno (hd a) hba) hC))

omit [DecidableEq E] in
/-- 在余图取短流后，给其中最长的一条压缩边收费。反复拉回后，
    标记边就是最长链中费用最低的原边。 -/
lemma charge_short (G : Multi V E) {s : Finset E} {d c : E → ℝ} {C : ℝ}
    (hd : ∀ e, 0 ≤ d e) (hc : ∀ e, 0 ≤ c e) {x : Vec E}
    (hx : x ∈ G.onEdges s) (hne : x ≠ 0) (hsize : ((edges x).card : ℝ) ≤ C) :
    Nonempty (Charge G.space d c C s) := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (edges x) d (edges_nonempty hne)
  have hsa : a ∈ s := kept_edges.mp hx.2 ha
  refine ⟨⟨{a}, a, by simpa using hsa, by simp, x, hx, mem_edges.mp ha, ?_, ?_⟩⟩
  · intro y _ hya i hi
    rwa [mem_singleton.mp hi]
  · have hl := Finset.sum_le_card_nsmul (edges x) d (d a) hmax
    rw [nsmul_eq_mul] at hl
    rw [sum_singleton, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_right hsize (hd a))) (hc a)

end Multi
end Pull

namespace Multi
variable [DecidableEq V] [DecidableEq E]

lemma leaf_space (G : Multi V E) {v : V} {a : E} {s : Finset E}
    (hv : G.incident s v = {a}) (hn : G.src a ≠ G.dst a) :
    G.onEdges (s.erase a) = G.onEdges s := by
  refine le_antisymm (cut_mono _ (erase_subset _ _)) ?_
  intro x hx
  refine ⟨hx.1, kept_edges.mpr ?_⟩
  intro i hi
  refine mem_erase.mpr ⟨?_, kept_edges.mp hx.2 hi⟩
  intro he
  subst i
  exact mem_edges.mp hi (G.leaf_zero hv hn hx)

variable [Fintype V]

/-- 原文第二节的一次收费总能在非零余图中实现。归纳量为还保留的原边数。
    碰到自环就取它。否则剥离一价顶点、压缩二价顶点，或者在最小度三的
    余图上应用广度优先引理。整个归纳过程中 r 是统一的圈秩上界。 -/
theorem find_charge (G : Multi V E) (s : Finset E) (d c : E → ℝ) {r : ℕ}
    (hd : ∀ e, 0 ≤ d e) (hc : ∀ e, 0 ≤ c e) (hr : 0 < r)
    (hrank : finrank ℚ (G.onEdges s) ≤ r) (hK : G.onEdges s ≠ ⊥) :
    Nonempty (Charge G.space d c (2 * logFactor r) s) := by
  have hL := logFactor_one_le hr
  have hC : 0 ≤ 2 * logFactor r := by linarith
  induction s using Finset.strongInductionOn generalizing G d with
  | _ s ih =>
    by_cases hloop : ∃ e ∈ s, G.src e = G.dst e
    · obtain ⟨e,he,hl⟩ := hloop
      have hlive : atOne e ∈ G.onEdges s := by
        refine ⟨?_,unit_kept he⟩
        change G.boundary _ = 0
        simp [col, hl]
      exact G.charge_short hd hc hlive (by intro h; simpa using congrFun h e)
        (by rw [edges_unit, card_singleton]; push_cast; linarith)
    have hn (a : E) (ha : a ∈ s) : G.src a ≠ G.dst a :=
      fun h => hloop ⟨a,ha,h⟩
    by_cases h3 : ∀ v ∈ G.vertices s, 3 ≤ G.degree s v
    · obtain ⟨z,hz,hz0⟩ := (Submodule.ne_bot_iff _).mp hK
      have hs : s.Nonempty := (edges_nonempty hz0).mono (kept_edges.mp hz.2)
      obtain ⟨x,hx,hne,hsz⟩ := G.short_flow s hs h3 hrank
      apply G.charge_short hd hc hx hne
      calc
        ((edges x).card : ℝ) ≤ 2 * (depth r : ℝ) := by exact_mod_cast hsz
        _ ≤ _ := mul_le_mul_of_nonneg_left (depth_le_log hr) (by norm_num)
    push Not at h3
    obtain ⟨v,hv,ht⟩ := h3
    have hpos := Finset.card_pos.mpr (G.vertex_edge hv)
    have hcnt := G.inc_le_degree s v
    have hcase : (G.incident s v).card = 1 ∨ (G.incident s v).card = 2 := by omega
    rcases hcase with h1 | h2
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
      have hsa : a ∈ s := (mem_filter.mp (show a ∈ G.incident s v by rw [ha]; simp)).1
      have he := G.leaf_space ha (hn _ hsa)
      obtain ⟨P⟩ := ih (s.erase a) (erase_ssubset hsa) G d hd (by rwa [he]) (by rwa [he])
      refine ⟨⟨P.D, P.mark, P.sub.trans (erase_subset _ _), P.hit, P.flow,
        cut_mono _ (erase_subset _ _) P.live, P.nz, ?_, P.cost⟩⟩
      intro x hx
      apply P.blocked x
      change x ∈ G.onEdges _
      rw [he]
      exact hx
    · obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp h2
      have ordered : ∃ a b : E, a ≠ b ∧ G.incident s v = {a,b} ∧ c b ≤ c a := by
        rcases le_total (c j) (c i) with h | h
        · exact ⟨i,j,hij,hij',h⟩
        · exact ⟨j,i,hij.symm,hij'.trans (Finset.pair_comm _ _),h⟩
      obtain ⟨a,b,hab,hv',hba⟩ := ordered
      have ha : a ∈ s := (mem_filter.mp (show a ∈ G.incident s v by rw [hv']; simp)).1
      have hb : b ∈ s := (mem_filter.mp (show b ∈ G.incident s v by rw [hv']; simp)).1
      have hlow : finrank ℚ ((G.bypass v a b).onEdges (s.erase a)) ≤ r := by
        rw [← G.bypass_space hab hv' (hn _ ha) (hn _ hb)]
        exact (Submodule.finrank_map_le _ _).trans hrank
      have hnon := G.bypass_nonempty hab hv' (hn _ ha) (hn _ hb) hK
      obtain ⟨P⟩ := ih (s.erase a) (erase_ssubset ha) (G.bypass v a b)
        (longer d a b) (longer_nonneg hd _ _) hlow hnon
      exact G.pull_charge hab hv' (hn _ ha) (hn _ hb) hd hc hC hba P

/-- 第二节图引理。对任意有限多重图、任意非负边费用和正边长，给出
    r 个实际简单圈组成的整数基，互异标记边形成单位三角阵，并满足
    总账上界 2 log₂(2r) ∑ₑ dₑ cₑ。 -/
theorem graph_lemma (G : Multi V E) (d c : E → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, 0 ≤ c i) (hr : 0 < G.rank) :
    Nonempty (Certificate G.space d c (2 * logFactor G.rank) Finset.univ G.rank) := by
  have hd' : ∀ i, 0 ≤ d i := fun i => (hd i).le
  have hL := logFactor_one_le hr
  refine eliminate hd' hc (by linarith) ?_ G.refineFlow G.rank ?_
  · intro t _ hne
    exact G.find_charge t d c hd' hc hr
      (Submodule.finrank_mono (show G.onEdges t ≤ G.space from inf_le_left)) hne
  · rw [cutSpace, kept_univ, inf_top_eq]
    rfl

end Multi


section Integer

/-- 在整数上直接写关联方程，底层向量现在是边上整数函数。 -/
def Multi.cyclesZ [DecidableEq V] (G : Multi V E) : Submodule ℤ (E → ℤ) where
  carrier := {z | ∀ v, ∑ e, z e * ((if G.src e = v then (1 : ℤ) else 0) -
      (if G.dst e = v then (1 : ℤ) else 0)) = 0}
  zero_mem' := by intro v; simp
  add_mem' := by
    intro x y hx hy v
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hx v, hy v, add_zero]
  smul_mem' := by
    intro a x hx v
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx v, mul_zero]

def rational (z : E → ℤ) : Vec E := fun i => (z i : ℚ)

omit [Fintype E] in
lemma rational_inj : Function.Injective (rational (E := E)) := by
  intro x y he
  funext i
  have h : (x i : ℚ) = (y i : ℚ) := congrFun he i
  exact_mod_cast h

variable [DecidableEq V]

lemma Multi.mem_cyclesZ (G : Multi V E) (z : E → ℤ) :
    z ∈ G.cyclesZ ↔ rational z ∈ G.space := by
  change (∀ v, ∑ e, z e * ((if G.src e = v then (1 : ℤ) else 0) -
    (if G.dst e = v then (1 : ℤ) else 0)) = 0) ↔ G.boundary (rational z) = 0
  rw [funext_iff]
  apply forall_congr'
  intro v
  simp only [Multi.boundary_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Multi.col, Pi.sub_apply, rational, atOne, Pi.zero_apply]
  norm_cast

def intEdges (z : E → ℤ) : Finset E := univ.filter fun i => z i ≠ 0

lemma rational_edges (z : E → ℤ) : edges (rational z) = intEdges z := by
  ext i
  simp [rational, intEdges]

namespace Certificate
variable {G : Multi V E} {d c : E → ℝ} {C : ℝ} {n : ℕ}
variable (R : Certificate G.space d c C univ n)

def zcycle (i : Fin n) : G.cyclesZ :=
  ⟨fun e => Classical.choose ((R.circuit i).signs.whole e), by
    apply (G.mem_cyclesZ _).mpr
    have h : rational (fun e => Classical.choose ((R.circuit i).signs.whole e)) =
        R.cycle i := funext fun e => Classical.choose_spec ((R.circuit i).signs.whole e)
    rw [h]
    exact (R.circuit i).mem⟩

lemma rational_zcycle (i : Fin n) : rational (R.zcycle i) = R.cycle i :=
  funext fun e => Classical.choose_spec ((R.circuit i).signs.whole e)

/-- 整数坐标的求和映射。 -/
def expansionZ : (Fin n → ℤ) →ₗ[ℤ] G.cyclesZ where
  toFun z := ∑ i, z i • R.zcycle i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma expansionZ_cast (z : Fin n → ℤ) :
    rational (R.expansionZ z) = IntCoords R.cycle z := by
  funext i
  change ((↑(∑ j, z j • R.zcycle j) : E → ℤ) i : ℚ) = _
  rw [Submodule.coe_sum, Finset.sum_apply, Int.cast_sum]
  unfold IntCoords
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun z' => (z j : ℚ) * z') (congrFun (R.rational_zcycle j) i)

lemma expansionZ_bijective : Function.Bijective R.expansionZ := by
  have lat (x : G.cyclesZ) : ∃! z, IntCoords R.cycle z = rational x := by
    refine R.lattice _ ⟨(G.mem_cyclesZ _).mp x.property, ?_⟩
      (fun e => ⟨x.val e, rfl⟩)
    rw [kept_univ]
    trivial
  constructor
  · intro z w h
    apply (lat (R.expansionZ z)).unique
    · exact (R.expansionZ_cast z).symm
    · rw [h]
      exact (R.expansionZ_cast w).symm
  · intro x
    obtain ⟨z,hz,_⟩ := lat x
    exact ⟨z, Subtype.ext (rational_inj ((R.expansionZ_cast z).trans hz))⟩

/-- 真正的整数模基。任意逐圈反向由 Basis.unitsSMul 实现。 -/
def basisZ : Module.Basis (Fin n) ℤ G.cyclesZ :=
  (Pi.basisFun ℤ (Fin n)).map (LinearEquiv.ofBijective R.expansionZ R.expansionZ_bijective)

lemma basisZ_eval (i : Fin n) : R.basisZ i = R.zcycle i := by
  rw [basisZ, Module.Basis.map_apply, Pi.basisFun_apply]
  change ∑ j, (Pi.single i (1 : ℤ) : Fin n → ℤ) j • R.zcycle j = _
  rw [sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

lemma basisZ_cast (i : Fin n) : rational (R.basisZ i) = R.cycle i := by
  rw [R.basisZ_eval, R.rational_zcycle]

lemma basisZ_edges (i : Fin n) : intEdges (R.basisZ i) = edges (R.cycle i) := by
  rw [← rational_edges, R.basisZ_cast]

end Certificate

variable [DecidableEq E] [Fintype V]

/-- 原文中的整数圈秩与上文用于消元的有理维数一致，包括森林。 -/
theorem Multi.integer_rank (G : Multi V E) :
    finrank ℤ G.cyclesZ = G.rank := by
  by_cases hz : G.rank = 0
  · have hb : G.space = ⊥ := Submodule.finrank_eq_zero.mp hz
    have hZ : G.cyclesZ = ⊥ := by
      apply le_bot_iff.mp
      intro z h
      rw [Submodule.mem_bot]
      have he := (G.mem_cyclesZ z).mp h
      rw [hb, Submodule.mem_bot] at he
      apply rational_inj
      simp [he, show rational (0 : E → ℤ) = 0 from by ext; simp [rational]]
    rw [hZ, finrank_bot, hz]
  · obtain ⟨R⟩ := G.graph_lemma (fun _ => 1) (fun _ => 0)
      (fun _ => by norm_num) (fun _ => le_rfl) (Nat.pos_of_ne_zero hz)
    have h := (LinearEquiv.ofBijective R.expansionZ R.expansionZ_bijective).finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm

end Integer

/-- 对应原稿第二节图引理的完整整数版本。

* G.cyclesZ 是整数关联核。
* SimpleCycle 是非空连通二正则子图。
* 标记边系数归一为 +1，后来选的圈不使用先前标记的边。
* 末项即式 (2)，包括任意非负费用（零费用允许）。
-/
theorem Multi.weighted_cycle_basis [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (d c : E → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, 0 ≤ c i) (hr : 0 < finrank ℤ G.cyclesZ) :
    ∃ (P : Module.Basis (Fin (finrank ℤ G.cyclesZ)) ℤ G.cyclesZ)
      (mark : Fin (finrank ℤ G.cyclesZ) → E),
      Function.Injective mark ∧
      (∀ i, G.SimpleCycle (intEdges (P i))) ∧
      (∀ i e, (P i : E → ℤ) e = 0 ∨ (P i : E → ℤ) e = 1 ∨ (P i : E → ℤ) e = -1) ∧
      (∀ i, (P i : E → ℤ) (mark i) = 1) ∧
      (∀ i j, i < j → (P j : E → ℤ) (mark i) = 0) ∧
      (∑ i, (∑ e ∈ intEdges (P i), d e) * c (mark i)) ≤
        2 * logFactor (finrank ℤ G.cyclesZ) * ∑ e, d e * c e := by
  rw [G.integer_rank] at hr ⊢
  obtain ⟨R⟩ := G.graph_lemma d c hd hc hr
  refine ⟨R.basisZ, R.mark, R.distinct, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [R.basisZ_edges]
    exact R.simple i
  · intro i e
    have ht := (R.circuit i).signs e
    rw [← R.basisZ_cast] at ht
    unfold rational at ht
    exact_mod_cast ht
  · intro i
    have ht := R.diag i
    rw [← R.basisZ_cast] at ht
    unfold rational at ht
    exact_mod_cast ht
  · intro i j hij
    have ht := R.triangular i j hij
    rw [← R.basisZ_cast] at ht
    unfold rational at ht
    exact_mod_cast ht
  · simp_rw [R.basisZ_edges]
    exact R.cost

/-- 独立改变每个圈的朝向仍然给出整数基。 -/
theorem Multi.reorient [DecidableEq V] (G : Multi V E) {ι : Type*}
    (P : Module.Basis ι ℤ G.cyclesZ) (ε : ι → ℤˣ) :
    ∃ Q : Module.Basis ι ℤ G.cyclesZ, ∀ i, Q i = ε i • P i :=
  ⟨P.unitsSMul ε, fun i => Module.Basis.unitsSMul_apply i⟩

end BKP.Graph
