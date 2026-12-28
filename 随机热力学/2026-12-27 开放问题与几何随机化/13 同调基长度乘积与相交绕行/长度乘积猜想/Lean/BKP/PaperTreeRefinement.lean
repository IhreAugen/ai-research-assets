module

public import BKP.PaperTreeCells

/-!
# 展开稿 §3 完整历史的共细分

保留所有标签历史，包括出现过未覆盖标记的历史和不含终端的区域。
若某个点只命中一条水平线，则该点附近其他尺度的历史不能分叉。
据此在唯一可能分叉的尺度上逐点记账，再与终端树实际保留的边对照。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Set Filter MeasureTheory Manifold Bundle BKP.Tree BKP.Tree.Paired
open BKP.Coarea BKP.Coarea.Motion
open scoped Topology ENNReal Bundle ContDiff Classical

variable {m : ℕ} {M : Type*} {f : Fin m → M → ℝ}
  {σ : Equiv.Perm (Fin m)} {R t : ℝ} {j N : ℕ} {x : M}

abbrev History (m j : ℕ) := Fin (j+1) → Option (Fin m)

/-- 同一历史保留其全部连通分量，空历史区贡献为零。 -/
def refined (f : Fin m → M → ℝ) (σ : Equiv.Perm (Fin m)) (R t : ℝ) (h : History m j) :
    Set M := {x | ∀ l, x ∈ cell f σ (t * radius R l.val) (h l)}

section Incidence
variable [TopologicalSpace M] {h : History m j}

theorem refined_open (hc : ∀ i, Continuous (f i)) :
    IsOpen (refined f σ R t h) := by
  simp only [refined,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ ↦ cell_open hc ..

theorem old_closure (hx : x ∈ closure (refined f σ R t h)) (l : Fin (j+1)) :
    x ∈ closure (cell f σ (t * radius R l.val) (h l)) :=
  closure_mono (show refined f σ R t h ⊆ _ from fun _ hy ↦ hy l) hx

theorem old_frontier (hc : ∀ i, Continuous (f i)) (hx : x ∈ frontier (refined f σ R t h)) :
    ∃ l, x ∈ frontier (cell f σ (t * radius R l.val) (h l)) := by
  rw [(refined_open hc).frontier_eq] at hx
  obtain ⟨l,hl⟩ := not_forall.mp (show ¬ ∀ l, x ∈ cell f σ (t * radius R l.val) (h l) from hx.2)
  exact ⟨l,by rw [(cell_open hc _ _ _).frontier_eq]; exact ⟨old_closure hx.1 l,hl⟩⟩

theorem unique_scale (hc : ∀ i, Continuous (f i)) (hx : singleLevel f R t N x)
    (hj : j ≤ N) {l d : Fin (j+1)} {i k : Option (Fin m)}
    (hl : x ∈ frontier (cell f σ (t * radius R l.val) i))
    (hd : x ∈ frontier (cell f σ (t * radius R d.val) k)) : l = d := by
  obtain ⟨p,hp⟩ := exposed_of_frontier hc hl
  obtain ⟨q,hq⟩ := exposed_of_frontier hc hd
  exact Fin.ext (hx _ ((Nat.le_of_lt_succ l.isLt).trans hj) _
    ((Nat.le_of_lt_succ d.isLt).trans hj) p q hp.1 hq.1).1

/-- 共细分的边界历史映到旧尺度边界标签，且该映射是单射。 -/
theorem old_injection (hc : ∀ i, Continuous (f i)) (hx : singleLevel f R t N x) (hj : j ≤ N)
    (hh : x ∈ frontier (refined f σ R t h)) :
    ∃ l : Fin (j+1),
      (∀ g : History m j, x ∈ frontier (refined f σ R t g) →
        x ∈ frontier (cell f σ (t * radius R l.val) (g l))) ∧
      Set.InjOn (fun g ↦ g l) {g : History m j | x ∈ frontier (refined f σ R t g)} := by
  obtain ⟨l,hl⟩ := old_frontier hc hh
  have good {g : History m j} (hg : x ∈ frontier (refined f σ R t g))
      (d : Fin (j+1)) (hd : d ≠ l) : x ∈ cell f σ (t * radius R d.val) (g d) := by
    by_contra hnot
    have hb : x ∈ frontier (cell f σ (t * radius R d.val) (g d)) := by
      rw [(cell_open hc _ _ _).frontier_eq]
      exact ⟨old_closure (frontier_subset_closure hg) d,hnot⟩
    exact hd (unique_scale hc hx hj hb hl)
  refine ⟨l,?_,?_⟩
  · intro g hg
    obtain ⟨d,hd⟩ := old_frontier hc hg
    exact (unique_scale hc hx hj hd hl) ▸ hd
  · intro a ha b hb he
    funext d
    by_cases hd : d = l
    · rwa [hd]
    exact unique (good ha d hd) (good hb d hd)

/-- 逐点比较全部历史的边界重数与各层全部原始单元的边界重数。 -/
theorem count_le (hc : ∀ i, Continuous (f i)) (hx : singleLevel f R t N x)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    (∑ h : History m j, (frontier (refined f σ R t h)).indicator (fun _ ↦ (1:ℝ)) x) ≤
      ∑ l ∈ Finset.range (j+1), ∑ k,
        (frontier (cell f σ (t * radius R l) k)).indicator (fun _ ↦ (1:ℝ)) x := by
  let H := Finset.univ.filter fun h : History m j ↦ x ∈ frontier (refined f σ R t h)
  let A (l : ℕ) := Finset.univ.filter fun k ↦ x ∈ frontier (cell f σ (t * radius R l) k)
  suffices (H.card : ℝ) ≤ ∑ l ∈ Finset.range (j+1), ((A l).card : ℝ) by
    simpa [H,A,Set.indicator] using this
  rcases H.eq_empty_or_nonempty with he | ⟨h,he⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  obtain ⟨l,hmem,hinj⟩ := old_injection hc hx hj (h:=h) (Finset.mem_filter.mp he).2
  have hle : H.card ≤ (A l.val).card := by
    apply Finset.card_le_card_of_injOn (fun g ↦ g l)
    · exact fun g hg ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hmem g (Finset.mem_filter.mp hg).2⟩
    exact hinj.mono fun _ h ↦ (Finset.mem_filter.mp h).2
  exact le_trans (b:=((A l.val).card : ℝ)) (by exact_mod_cast hle)
    (Finset.single_le_sum (f:=fun l ↦ ((A l).card : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr l.isLt))

end Incidence

section Cost
variable [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {ν : Measure M}

/-- 共细分的整层周长。 -/
def refinedCost (ν : Measure M) (f : Fin m → M → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (j : ℕ) :=
  ∑ h : History m j, ν.real (frontier (refined f σ R t h))

omit [TopologicalSpace M] [OpensMeasurableSpace M] in
private theorem finite_union {ι : Type*} [Fintype ι] {s : ι → Set M}
    (hs : ∀ i, ν (s i) ≠ ⊤) : ν (⋃ i, s i) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun i _ ↦ hs i

omit [OpensMeasurableSpace M] in
/-- 每个初始单元都有有限周长，不使用把无穷测度转为实数零的约定。 -/
theorem cell_finite (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) (k) :
    ν (frontier (cell f σ (t * radius R j) k)) ≠ ⊤ := by
  have hs : frontier (cell f σ (t * radius R j) k) ⊆ ⋃ i, {x | f i x = t * radius R j} := by
    intro x hx
    obtain ⟨i,hi⟩ := exposed_of_frontier hc hx
    exact mem_iUnion.mpr ⟨i,hi.1⟩
  exact ne_top_of_le_ne_top (finite_union (hr.finite j hj))
    (measure_mono hs)

omit [OpensMeasurableSpace M] in
theorem refined_finite (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) (h : History m j) :
    ν (frontier (refined f σ R t h)) ≠ ⊤ := by
  have hs : frontier (refined f σ R t h) ⊆ ⋃ l, frontier (cell f σ (t * radius R l.val) (h l)) :=
    fun _ hx ↦ mem_iUnion.mpr (old_frontier hc hx)
  exact ne_top_of_le_ne_top (finite_union
    (fun l : Fin (j+1) ↦ cell_finite hc hr ((Nat.le_of_lt_succ l.isLt).trans hj) σ (h l)))
    (measure_mono hs)

theorem refinedCost_le (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    refinedCost ν f σ R t j ≤ ∑ l ∈ Finset.range (j+1), fullCost ν f R l σ t := by
  let P (h : History m j) := (frontier (refined f σ R t h)).indicator (fun _ ↦ (1:ℝ))
  let Q (l : ℕ) (k) := (frontier (cell f σ (t * radius R l) k)).indicator (fun _ ↦ (1:ℝ))
  have hp (h) : Integrable (P h) ν := (integrable_indicator_iff
    isClosed_frontier.measurableSet).mpr (integrableOn_const (refined_finite hc hr hj σ h))
  have hq (l) (hl : l ∈ Finset.range (j+1)) (k) : Integrable (Q l k) ν :=
    (integrable_indicator_iff isClosed_frontier.measurableSet).mpr (integrableOn_const
      (cell_finite hc hr ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hj) σ k))
  have hs (l) (hl : l ∈ Finset.range (j+1)) :
      Integrable (fun x ↦ ∑ k, Q l k x) ν :=
    integrable_finsetSum _ (fun k _ ↦ hq l hl k)
  have hb := integral_mono_ae (integrable_finsetSum Finset.univ (fun h _ ↦ hp h))
    (integrable_finsetSum _ hs) (hr.unique.mono fun _ hx ↦ count_le hc hx hj σ)
  rw [integral_finsetSum _ (fun h _ ↦ hp h),integral_finsetSum _ hs] at hb
  calc
    _ = ∑ h, ∫ x, P h x ∂ν := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      unfold P
      rw [integral_indicator_const _ isClosed_frontier.measurableSet,smul_eq_mul,mul_one]
    _ ≤ _ := hb
    _ = _ := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [integral_finsetSum _ (fun k _ ↦ hq l hl k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold Q
      rw [integral_indicator_const _ isClosed_frontier.measurableSet,smul_eq_mul,mul_one]

theorem dyadic (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hR : 0 < R) (σ : Equiv.Perm (Fin m)) :
    (∑ j ∈ Finset.range (N+1), radius R j * refinedCost ν f σ R t j) ≤
      2 * ∑ j ∈ Finset.range (N+1), radius R j * fullCost ν f R j σ t := by
  let B := fun j ↦ fullCost ν f R j σ t
  have hn : 0 ≤ ∑ j ∈ Finset.range (N+1), B j :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (radius_pos hR _).le) hn))
    (refine_with_tail R hR B _ (N+1)
      (fun _ h ↦ refinedCost_le hc hr (Nat.le_of_lt_succ h) σ))

end Cost

section Retained
variable {a : ℕ → Fin m → Fin m}

/-- 取某个终端代表来读出节点的完整历史。 -/
def report (a : ℕ → Fin m → Fin m) (j : ℕ) (C : ↥(nodes a j)) : History m j :=
  fun l ↦ some (a l.val (rep (a:=a) (J:=j) ⟨Fin.last j,C⟩))

theorem report_eq (C : ↥(nodes a j)) :
    C.val = cluster a j (rep (a:=a) (J:=j) ⟨Fin.last j,C⟩) :=
  below_eq (a:=a) (J:=j) ⟨Fin.last j,C⟩

theorem report_injective (a : ℕ → Fin m → Fin m) (j : ℕ) : Function.Injective (report a j) := by
  intro C D he
  apply Subtype.ext
  rw [report_eq C,report_eq D,cluster_eq_iff]
  exact fun l hl ↦ Option.some.inj (congrFun he ⟨l,Nat.lt_succ_of_le hl⟩)

theorem retained (C : ↥(nodes a j)) :
    nodeRegion f σ R t a j C.val 0 = refined f σ R t (report a j C) := by
  rw [report_eq C,nodeRegion_cluster]
  ext x
  rw [mem_region]
  simp only [mul_zero]
  constructor
  · exact fun h l ↦ h l.val (Nat.le_of_lt_succ l.isLt)
  · exact fun h l hl ↦ h ⟨l,Nat.lt_succ_of_le hl⟩

variable [TopologicalSpace M] [MeasurableSpace M]

/-- 实际树删去不含终端的全部历史后，周长只可能进一步降低。 -/
theorem retained_le (ν : Measure M) (f : Fin m → M → ℝ) (σ : Equiv.Perm (Fin m))
    (R t : ℝ) (a : ℕ → Fin m → Fin m) (j : ℕ) :
    levelPerim ν f σ R t a 0 j ≤ refinedCost ν f σ R t j := by
  let P := fun h : History m j ↦ ν.real (frontier (refined f σ R t h))
  calc
    _ = ∑ C : ↥(nodes a j), P (report a j C) := by
      unfold levelPerim
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [retained C]
    _ = ∑ h ∈ Finset.univ.image (report a j), P h :=
      (Finset.sum_image (report_injective a j).injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ measureReal_nonneg)

end Retained

section Unretained
variable {ι : Type*} {c : ℝ} {s : Fin m → ℝ}

def active (σ : Equiv.Perm (Fin m)) (r : Option (Fin m)) (k : Fin m) : Prop :=
  ∀ i, r = some i → σ k ≤ σ i

abbrev Guard (σ : Equiv.Perm (Fin m)) (h : ι → Option (Fin m)) :=
  {q : ι × Fin m // active σ (h q.1) q.2}

/-- 星号决定意味着对所有标签都取下界。每一对（尺度，标签）最多出现一次。 -/
def walls (f : Fin m → M → ℝ) (σ : Equiv.Perm (Fin m)) (R c : ℝ) (s : Fin m → ℝ)
    (t : ℝ) (d : ι → ℕ) (h : ι → Option (Fin m)) : Walls (Guard σ h) M where
  f q := f q.1.2
  a q _ := t * radius R (d q.1.1) - c * s q.1.2
  upper q := h q.1.1 = some q.1.2

theorem wall_sign {h : ι → Option (Fin m)} {d : ι → ℕ} (q : Guard σ h) :
    0 < (walls f σ R c s t d h).gap q 0 x ↔
      if h q.1.1 = some q.1.2 then moved f c s q.1.2 x < t * radius R (d q.1.1)
      else t * radius R (d q.1.1) < moved f c s q.1.2 x := by
  by_cases he : h q.1.1 = some q.1.2 <;>
    simp only [Walls.gap,walls,moved,he,↓reduceIte] <;> constructor <;> intro <;> linarith

theorem walls_eq (d : ι → ℕ) (h : ι → Option (Fin m)) :
    (walls f σ R c s t d h).cell 0 =
      {x | ∀ l, x ∈ cell (moved f c s) σ (t * radius R (d l)) (h l)} := by
  ext x
  constructor
  · intro hx l
    cases e : h l with
    | none =>
      intro i
      let q : Guard σ h := ⟨(l,i),by simp [active,e]⟩
      simpa [q,e] using (wall_sign q).mp (hx q)
    | some k =>
      apply in_label.mpr
      constructor
      · let q : Guard σ h := ⟨(l,k),by simp [active,e]⟩
        simpa [q,e] using (wall_sign q).mp (hx q)
      · intro i hi
        let q : Guard σ h := ⟨(l,i),by simpa [active,e] using hi.le⟩
        have hn : k ≠ i := fun he ↦ hi.ne (congrArg σ he.symm)
        simpa [q,e,hn] using (wall_sign q).mp (hx q)
  · intro hx q
    have hh := hx q.1.1
    rw [wall_sign]
    cases e : h q.1.1 with
    | none =>
      rw [e] at hh
      simpa using hh q.1.2
    | some k =>
      rw [e,in_label] at hh
      by_cases he : k = q.1.2
      · simpa [he] using hh.1
      have hi := lt_of_le_of_ne (q.property k e) (fun h ↦ he (σ.injective h).symm)
      simpa [he] using hh.2 _ hi

variable [MetricSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Plane) x)] {F : Finset M}

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

set_option backward.isDefEq.respectTransparency false in
theorem transverse (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hR : 0 < R) (ht : 0 < t) (hp : InPosition F f R c s t)
    (σ : Equiv.Perm (Fin m)) {d : ι → ℕ} (hd : Function.Injective d)
    (h : ι → Option (Fin m)) : (walls f σ R c s t d h).Transverse F 0 := by
  let W := walls f σ R c s t d h
  have hq (q : Guard σ h) (x : M) (hz : W.gap q 0 x = 0) :
      moved f c s q.1.2 x = t * radius R (d q.1.1) :=
    eq_sub_iff_add_eq.mp (W.gap_zero.mp hz)
  have hne {q r : Guard σ h} (hqr : q ≠ r) {x} (hq' : W.gap q 0 x = 0)
      (hr' : W.gap r 0 x = 0) : q.1.2 ≠ r.1.2 := by
    intro he
    have hh := hq q x hq'
    rw [he] at hh
    exact hqr (Subtype.ext (Prod.ext (hd ((radius_strictAnti hR).injective
      (mul_left_cancel₀ ht.ne' (hh.symm.trans (hq r x hr'))))) he))
  constructor
  · intro q x h
    have hx := hp.single _ _ x (hq q x h)
    have hn : slope (f q.1.2) x ≠ 0 := fun he ↦ hx.1
      ((mfderiv J L₁ (f q.1.2) x).opNorm_zero_iff.mp he)
    exact ⟨smooth_adapted (hf q.1.2) hn,hx.2⟩
  · intro q r hqr x b a
    let e := twoLabels q.1.2 r.1.2 (hne hqr b a)
    let n (u : Fin 2) := if u = 0 then d q.1.1 else d r.1.1
    have he := hp.pair e n x (by intro v; fin_cases v; exact hq q x b; exact hq r x a)
    exact twoChart_of_pair (Sard.smooth_joint hf e) he
  · intro q r u hqr hqu hru x b a g
    let e := tripleLabels q.1.2 r.1.2 u.1.2 (hne hqr b a) (hne hqu b g) (hne hru a g)
    let n : Fin 3 → ℕ := ![d q.1.1,d r.1.1,d u.1.1]
    exact hp.triple e n x (by
      intro v
      fin_cases v
      · exact hq q x b
      · exact hq r x a
      · exact hq u x g)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 任意有限尺度的任意历史，包括不保留的部分，均得到同一光滑局部模型。 -/
theorem good_all [Fintype ι] (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hR : 0 < R) (ht : 0 < t) (hp : InPosition F f R c s t)
    (σ : Equiv.Perm (Fin m)) {d : ι → ℕ} (hd : Function.Injective d)
    (h : ι → Option (Fin m)) :
    Good {x | ∀ l, x ∈ cell (moved f c s) σ (t * radius R (d l)) (h l)} := by
  rw [← walls_eq]
  have H := transverse hf hR ht hp σ hd h
  exact ⟨H.piecewise (fun q ↦ (hf q.1.2).continuous),H.circles (fun q ↦ hf q.1.2)⟩

theorem good_cell (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hR : 0 < R) (ht : 0 < t) (hp : InPosition F f R c s t)
    (σ : Equiv.Perm (Fin m)) (j : ℕ) (k : Option (Fin m)) :
    Good (cell (moved f c s) σ (t * radius R j) k) := by
  simpa using good_all hf hR ht hp σ (d:=fun _ : Unit ↦ j)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ k)

theorem good_refined (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hR : 0 < R) (ht : 0 < t) (hp : InPosition F f R c s t)
    (σ : Equiv.Perm (Fin m)) (h : History m j) :
    Good (refined (moved f c s) σ R t h) :=
  good_all hf hR ht hp σ Fin.val_injective h

end Unretained

end BKP.PaperTree
