module

public import BKP.CoareaBoundaryEdge

/-!
# 沿共同的有限点集分割简单闭路

在每个源圆上至少标出起点和中点，避免整个圆只被切成一条弧。
把所有曲线上标记的原像排成有序表，就得到端点有标记、
内部无标记的紧嵌入弧。每个未标点属于唯一一条弧。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Singular BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Topology Classical

namespace BKP.Coarea.Contour

variable {M : Type*} [TopologicalSpace M] {D : Set M} {p : RingLoop M}

structure Schedule (p : RingLoop M) (D : Set M) where
  n : ℕ
  t : ℕ → I
  start : t 0 = 0
  stop : t n = 1
  increasing : ∀ i j, i < j → j ≤ n → t i < t j
  marked : ∀ i ≤ n, p.2 (t i) ∈ D
  empty : ∀ i < n, ∀ u ∈ Ioo (t i) (t (i+1)), p.2 u ∉ D
  mid : p.2 half ∈ D
  simple : InjOn p.2 (Iio 1)

theorem schedule_exists (hp : InjOn p.2 (Iio 1)) (hf : D.Finite)
    (h₀ : p.2 0 ∈ D) (hm : p.2 half ∈ D) : Nonempty (Schedule p D) := by
  have h₁ : p.2 1 ∈ D := by rwa [p.2.target,← p.2.source]
  have ht : (p.2 ⁻¹' D).Finite :=
    BKP.Intersection.Sides.finite_preimage _ hp (hf.inter_of_left _)
  let T := ht.toFinset
  have hmem (t : I) : t ∈ T ↔ p.2 t ∈ D := ht.mem_toFinset
  have h0 : (0:I) ∈ T := (hmem _).mpr h₀
  have h1 : (1:I) ∈ T := (hmem _).mpr h₁
  let n := T.card - 1
  have hcard : T.card = n+1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,h0⟩)).symm
  let f := T.orderEmbOfFin hcard
  let t (j : ℕ) := if h : j < n+1 then f ⟨j,h⟩ else (1:I)
  have te (j : ℕ) (hj : j ≤ n) : t j = f ⟨j,Nat.lt_succ_of_le hj⟩ :=
    by unfold t; simp [Nat.lt_succ_of_le hj]
  have range_f : range f = (T : Set I) := T.range_orderEmbOfFin hcard
  have mem_t (j : ℕ) (hj : j ≤ n) : p.2 (t j) ∈ D := by
    rw [te j hj]
    exact (hmem _).mp (T.orderEmbOfFin_mem hcard _)
  refine ⟨⟨n,t,?_,?_,?_,mem_t,?_,hm,hp⟩⟩
  · obtain ⟨i,hi⟩ := (show (0:I) ∈ range f by rw [range_f]; exact h0)
    rw [te 0 (Nat.zero_le _)]
    exact le_antisymm ((f.monotone (show (⟨0,by omega⟩:Fin (n+1)) ≤ i from
      Nat.zero_le i.val)).trans_eq hi) (unitInterval.nonneg _)
  · obtain ⟨i,hi⟩ := (show (1:I) ∈ range f by rw [range_f]; exact h1)
    rw [te n le_rfl]
    exact le_antisymm (unitInterval.le_one _) (hi.symm.trans_le (f.monotone
      (show i ≤ (⟨n,by omega⟩ : Fin (n+1)) from Nat.le_of_lt_succ i.isLt)))
  · intro i j hij hj
    rw [te i (hij.le.trans hj), te j hj]
    exact f.strictMono (Fin.mk_lt_mk.mpr hij)
  · intro j hj u hu h
    obtain ⟨i,hi⟩ := (show u ∈ range f by rw [range_f]; exact (hmem u).mpr h)
    rw [te j hj.le,te (j+1) hj,← hi] at hu
    have lo : j < i.val := f.lt_iff_lt.mp hu.1
    have up : i.val < j+1 := f.lt_iff_lt.mp hu.2
    omega

namespace Schedule

variable (A : Schedule p D)

def arc (i : Fin A.n) : C(I,M) := interval p A.t i

def span (i : Fin A.n) := Icc (A.t i) (A.t (i.val+1))

def inner (i : Fin A.n) := Ioo (A.t i) (A.t (i.val+1))

lemma step (i : Fin A.n) : A.t i < A.t (i.val+1) :=
  A.increasing _ _ (Nat.lt_succ_self _) i.isLt

lemma arc_range (i : Fin A.n) : range (A.arc i) = p.2 '' A.span i := by
  change range (p.2.subpath _ _) = _
  rw [Path.range_subpath,uIcc_of_le (A.step i).le]
  rfl

lemma arc_subset (i : Fin A.n) : range (A.arc i) ⊆ range p.2 := by
  rw [A.arc_range]
  exact image_subset_range _ _

lemma inj_span (i : Fin A.n) : InjOn p.2 (A.span i) := by
  have hno : (0:I) ∈ A.span i → (1:I) ∈ A.span i → False := by
    intro h₀ h₁
    exact A.empty i i.isLt half ⟨h₀.1.trans_lt (by change (0:ℝ) < 1/2; norm_num),
      lt_of_lt_of_le (by change (1:ℝ)/2 < 1; norm_num : half < (1:I)) h₁.2⟩ A.mid
  have hlo {s : I} (h : s ≠ 1) : s ∈ Iio (1:I) :=
    (show s ≤ (1:I) from le_top).lt_of_ne h
  intro x hx y hy h
  by_cases hy' : y = 1
  · subst y
    by_contra he
    have hi := A.simple (hlo he)
      (show (0:I) ∈ Iio 1 from zero_lt_one)
      (h.trans (p.2.target.trans p.2.source.symm))
    exact hno (hi ▸ hx) hy
  by_cases hx' : x = 1
  · subst x
    have hi := A.simple (hlo hy')
      (show (0:I) ∈ Iio 1 from zero_lt_one)
      (h.symm.trans (p.2.target.trans p.2.source.symm))
    exact (hno (hi ▸ hy) hx).elim
  exact A.simple (hlo hx')
    (hlo hy') h


lemma clean (i : Fin A.n) : Clean D (A.arc i) := by
  let t := A.t i
  let u := A.t (i.val+1)
  let r : C(I,I) := ContinuousMap.id I
  have hr : Injective r := injective_id
  have he : t ≠ u := (A.step i).ne
  have hv (s : I) : Icc.convexComb t u s ∈ A.span i := by
    unfold span
    rw [← uIcc_of_le (A.step i).le,← Path.range_subpathAux]
    exact mem_range_self s
  constructor
  · intro s z h
    exact BKP.Line.cut_inj hr he (A.inj_span i (hv s) (hv z) h)
  · exact (p.2.subpath t u).source.symm ▸ A.marked _ i.isLt.le
  · exact (p.2.subpath t u).target.symm ▸ A.marked _ i.isLt
  · intro s hs
    have hh := BKP.Line.cut_inner hr he (Ne.symm hs.1.ne) hs.2.ne
    rw [uIoo_of_lt (show t < u from A.step i)] at hh
    obtain ⟨v,hv,heq⟩ := hh
    change v = Icc.convexComb t u s at heq
    exact A.empty i i.isLt _ (heq ▸ hv)

lemma cover (x : M) (hx : x ∈ range p.2) : ∃ i, x ∈ range (A.arc i) := by
  obtain ⟨u,rfl⟩ := hx
  have hn : 0 < A.n := by
    by_contra! h
    have hstop := A.stop
    rw [Nat.eq_zero_of_le_zero h,A.start] at hstop
    exact zero_ne_one hstop
  have step (k : ℕ) (hk : k ≤ A.n) (hpos : 0 < k) (hu : u ≤ A.t k) :
      ∃ i, p.2 u ∈ range (A.arc i) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases le_total (A.t k) u with h | h
      · refine ⟨⟨k,hk⟩,?_⟩
        rw [A.arc_range]
        exact ⟨u,⟨h,hu⟩,rfl⟩
      by_cases h₀ : k = 0
      · subst k
        refine ⟨⟨0,hk⟩,?_⟩
        rw [A.arc_range]
        exact ⟨u,⟨by change A.t 0 ≤ u; rw [A.start]; exact unitInterval.nonneg u,hu⟩,rfl⟩
      exact ih (by omega) (by omega) h
  exact step A.n le_rfl hn (by rw [A.stop]; exact unitInterval.le_one _)

lemma preimage_unique (x : M) (hx : x ∉ D) (i k : Fin A.n)
    (hi : x ∈ range (A.arc i)) (hk : x ∈ range (A.arc k)) : i = k := by
  rw [A.arc_range] at hi hk
  obtain ⟨u,hu,rfl⟩ := hi
  obtain ⟨v,hv,hv'⟩ := hk
  have inside (j : Fin A.n) (w : I) (hw : w ∈ A.span j) (h : p.2 w ∉ D) : w ∈ A.inner j := by
    exact ⟨hw.1.lt_of_ne (fun he ↦ h (he ▸ A.marked _ j.isLt.le)),
      hw.2.lt_of_ne (fun he ↦ h (he.symm ▸ A.marked _ j.isLt))⟩
  have h₁ := inside i u hu hx
  have h₂ := inside k v hv (by rwa [hv'])
  have he : v = u := A.simple (h₂.2.trans_le (unitInterval.le_one _))
    (h₁.2.trans_le (unitInterval.le_one _)) hv'
  subst v
  have hlt (j l : Fin A.n) (hj : u ∈ A.inner j) (hl : u ∈ A.inner l) : l ≤ j := by
    by_contra! h
    have hle : A.t (j.val+1) ≤ A.t l := by
      rcases (show j.val+1 ≤ l.val from h).eq_or_lt with he|he
      · exact le_of_eq (congrArg A.t he)
      exact (A.increasing _ _ he l.isLt.le).le
    exact (not_lt.mpr hle) (hl.1.trans hj.2)
  exact le_antisymm (hlt k i h₂ h₁) (hlt i k h₁ h₂)

end Schedule

end BKP.Coarea.Contour
