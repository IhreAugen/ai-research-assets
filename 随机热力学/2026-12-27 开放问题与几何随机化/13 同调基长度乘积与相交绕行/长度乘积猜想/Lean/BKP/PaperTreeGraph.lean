module

public import BKP.GraphPath
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# 展开稿 §2 的图论核对

连通分量是把每条边两端识别后得到的商集，孤立顶点各自保留一个分量。
把点势经关联矩阵转置送到各边的势差，核恰由分量上的函数给出。
因而无需先选生成森林就能获得任意域和整数上的圈秩公式。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Graph Graph.Multi Matrix Module Finset
open scoped Classical

variable {V E : Type*} (G : Multi V E)

/-- 方向仅用于写出一列。取商时自动按对称、传递、自反闭包识别。 -/
def relation (x y : V) : Prop := ∃ e, G.src e = x ∧ G.dst e = y

abbrev Component := Quot (relation G)

variable [Fintype V] [Fintype E] [DecidableEq V] (K : Type*) [Field K]

/-- 直接使用原图的关联列，允许重边及零列。 -/
def columns : Matrix V E K := Matrix.of fun v e ↦ G.vector K e v

omit [Fintype V] in
theorem columns_incidence : (columns G K).mulVecLin = G.incidence K := by
  apply LinearMap.ext
  intro x
  funext v
  rw [G.incidence_sum]
  simp [columns,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

omit [Fintype E] in
theorem potential (p : V → K) (e : E) :
    (columns G K)ᵀ.mulVecLin p e = p (G.src e) - p (G.dst e) := by
  have h := show (columns G K)ᵀ.mulVecLin p e = evaluate K p (G.vector K e) by
    simp [columns,Matrix.mulVec,dotProduct,evaluate,mul_comm]
  rw [h,vector,map_sub,eval_delta,eval_delta]

omit [Fintype E] in
theorem locally_constant (p : V → K) :
    p ∈ LinearMap.ker (columns G K)ᵀ.mulVecLin ↔ ∀ e, p (G.src e) = p (G.dst e) := by
  rw [LinearMap.mem_ker,funext_iff]
  simp only [potential,Pi.zero_apply,sub_eq_zero]

/-- 分量上任意取值，恰好给出在所有边上势差为零的点势。 -/
def potentials : (Component G → K) ≃ₗ[K] LinearMap.ker (columns G K)ᵀ.mulVecLin where
  toFun g := ⟨g ∘ Quot.mk (relation G), (locally_constant G K _).mpr
    (fun e ↦ congrArg g (Quot.sound ⟨e,rfl,rfl⟩))⟩
  invFun p := Quot.lift p.val (by
    rintro _ _ ⟨e,rfl,rfl⟩
    exact (locally_constant G K _).mp p.property e)
  left_inv g := by
    funext c
    exact Quot.inductionOn c (fun _ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 圈秩公式写作 r + v = a + s，避免自然数减法的截断。
也适用于空图、孤立点、自环及多分量。 -/
theorem rank_count :
    finrank K (G.cycles K) + Fintype.card V = Fintype.card E + Nat.card (Component G) := by
  let _ : Finite (Component G) := Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype (Component G) := Fintype.ofFinite _
  have hc := (potentials G K).finrank_eq
  rw [Module.finrank_pi] at hc
  have hv := (columns G K)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have he := (columns G K).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, ← hc] at hv
  rw [Module.finrank_pi] at he
  rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose] at hv
  rw [Matrix.finrank_range_mulVecLin,columns_incidence] at he
  rw [Nat.card_eq_fintype_card,cycles]
  omega

theorem integer_count :
    finrank ℤ G.cyclesZ + Fintype.card V = Fintype.card E + Nat.card (Component G) := by
  rw [G.integer_rank, ← G.finrank_cycles ℚ]
  exact rank_count G ℚ

section Forest

variable {G} [DecidableEq E]

/-- 单圈必有非零环流。仅用次数和与关联秩上界即可证明。 -/
theorem cycle_has_flow {s : Finset E} (h : G.SimpleCycle s) :
    ∃ x ∈ G.space, x ≠ 0 ∧ edges x = s := by
  have hn := G.active_rank_bound s h.1
  have hc := G.handshaking s
  rw [Finset.sum_congr rfl h.2.2,Finset.sum_const,smul_eq_mul] at hc
  have ht : G.onEdges s ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hn
    omega
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp ht
  exact ⟨x,hx.1,hne,G.simple_support h hx.1 (kept_edges.mp hx.2) (edges_nonempty hne)⟩

/-- 以无环流表述森林，等价于不含非空连通二正则子图。 -/
theorem forest_iff (G : Multi V E) (s : Finset E) :
    G.onEdges s = ⊥ ↔ ∀ t ⊆ s, ¬ G.SimpleCycle t := by
  constructor
  · intro he t ht h
    obtain ⟨x,hx,hne,hxt⟩ := cycle_has_flow h
    have hm : x ∈ G.onEdges s := ⟨hx,kept_edges.mpr (hxt ▸ ht)⟩
    rw [he,Submodule.mem_bot] at hm
    exact hne hm
  · intro hf
    by_contra hne
    obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨e,he⟩ := edges_nonempty hne
    obtain ⟨u,hu,_,hsub⟩ := G.refineFlow x e hx.1 (mem_edges.mp he)
    exact hf _ (hsub.trans (kept_edges.mp hx.2)) (G.circuit_is_simple hu)

/-- 极大森林及每条非森林边归一化的基本圈。 -/
structure Forest (G : Multi V E) where
  S : Finset E
  free : G.onEdges S = ⊥
  u : ↥(Sᶜ) → Vec E
  basic : ∀ i, Circuit G.space (u i)
  diag : ∀ i, u i i = 1
  sub : ∀ i, edges (u i) ⊆ insert (i:E) S

theorem forest_exists (G : Multi V E) : Nonempty (Forest G) := by
  let A := (Finset.univ : Finset (Finset E)).filter fun s ↦ G.onEdges s = ⊥
  have he : G.onEdges ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    exact funext fun i ↦ mem_kept.mp hx.2 i (by simp)
  have ha : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image A Finset.card ha
  have hfree := (mem_filter.mp hs).2
  have hcycle (i : ↥(sᶜ)) :
      ∃ u, Circuit G.space u ∧ u i = 1 ∧ edges u ⊆ insert (i:E) s := by
    have hi : (i:E) ∉ s := mem_compl.mp i.property
    have hnot : G.onEdges (insert (i:E) s) ≠ ⊥ := by
      intro h
      have hh := hmax _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [card_insert_of_notMem hi] at hh
      omega
    obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hnot
    have hxi : x i ≠ 0 := by
      intro hz
      have hm : x ∈ G.onEdges s := by
        refine ⟨hx.1,kept_edges.mpr ?_⟩
        intro j hj
        rcases mem_insert.mp (kept_edges.mp hx.2 hj) with rfl | h
        · exact False.elim (mem_edges.mp hj hz)
        · exact h
      rw [hfree,Submodule.mem_bot] at hm
      exact hne hm
    obtain ⟨u,hu,h1,hsub⟩ := G.refineFlow x i hx.1 hxi
    exact ⟨u,hu,h1,hsub.trans (kept_edges.mp hx.2)⟩
  choose u hu h1 hsub using hcycle
  exact ⟨⟨s,hfree,u,hu,h1,hsub⟩⟩

namespace Forest

variable (F : Forest G)

omit [Fintype V] in
theorem off_diagonal {i j : ↥(F.Sᶜ)} (h : j ≠ i) : F.u j i = 0 := by
  by_contra hn
  rcases mem_insert.mp (F.sub j (mem_edges.mpr hn)) with he | he
  · exact h (Subtype.ext he.symm)
  · exact mem_compl.mp i.property he

omit [Fintype V] in
theorem determined {x y : Vec E} (hx : x ∈ G.space) (hy : y ∈ G.space)
    (h : ∀ i : ↥(F.Sᶜ), x i = y i) : x = y := by
  have hm : x-y ∈ G.onEdges F.S := by
    refine ⟨G.space.sub_mem hx hy,mem_kept.mpr ?_⟩
    intro i hi
    exact sub_eq_zero.mpr (h ⟨i,mem_compl.mpr hi⟩)
  rw [F.free,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

omit [Fintype V] in
/-- 对任意环流，基本圈展开的系数恰为非森林边坐标。
对整数环流，这个等式右端的每一项都是整数。 -/
theorem expand {x : Vec E} (hx : x ∈ G.space) :
    x = ∑ i : ↥(F.Sᶜ), x i • F.u i := by
  apply F.determined hx (G.space.sum_mem fun i _ ↦
    G.space.smul_mem _ (F.basic i).mem)
  intro i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [F.diag]
  · intro j _ h
    simp [F.off_diagonal h]
  · simp

omit [Fintype V] in
/-- 不引入通分分母。每个有整数系数的环流具有唯一的整数展开。 -/
theorem integral_expansion {x : Vec E} (hx : x ∈ G.space) (hw : Whole x) :
    ∃! z : ↥(F.Sᶜ) → ℤ, ∑ i, (z i : ℚ) • F.u i = x := by
  choose n hn using hw
  refine ⟨fun i ↦ n i,?_,?_⟩
  · simp_rw [hn]
    exact (F.expand hx).symm
  · intro z hz
    funext i
    have h := congrFun hz (i:E)
    rw [Finset.sum_apply,Finset.sum_eq_single i] at h
    · rw [Pi.smul_apply,F.diag,smul_eq_mul,mul_one,← hn] at h
      exact_mod_cast h
    · intro j _ h
      simp [F.off_diagonal h]
    · simp

/-- 自由弦坐标是全图圈空间的坐标。 -/
def isomorphism : G.space ≃ₗ[ℚ] (↥(F.Sᶜ) → ℚ) where
  toFun x i := x.val i
  invFun g := ⟨∑ i, g i • F.u i, G.space.sum_mem fun i _ ↦
    G.space.smul_mem _ (F.basic i).mem⟩
  left_inv x := Subtype.ext (F.expand x.property).symm
  right_inv g := by
    funext i
    change (∑ j, g j • F.u j) (i:E) = g i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [F.diag]
    · intro j _ h
      simp [F.off_diagonal h]
    · simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 限制到弦坐标在任意域均为同构，所以同一个森林也给出模二基本圈基。 -/
def restriction (K : Type*) [Field K] : G.cycles K ≃ₗ[K] (↥(F.Sᶜ) → K) := by
  let L : G.cycles K →ₗ[K] (↥(F.Sᶜ) → K) := {
    toFun := fun x i ↦ x.val i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hz : G.cyclesOn K F.S = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [G.finrank_cyclesOn,F.free,finrank_bot]
  have hi : Function.Injective L := by
    intro x y h
    have hxy : x.val - y.val ∈ G.cyclesOn K F.S :=
      ⟨(G.cycles K).sub_mem x.property y.property,fun i hi ↦
        sub_eq_zero.mpr (congrFun h ⟨i,mem_compl.mpr hi⟩)⟩
    rw [hz,Submodule.mem_bot] at hxy
    exact Subtype.ext (sub_eq_zero.mp hxy)
  have hn : finrank K (G.cycles K) = finrank K (↥(F.Sᶜ) → K) := by
    rw [G.finrank_cycles,Graph.Multi.rank,F.isomorphism.finrank_eq,finrank_pi,finrank_pi]
  exact LinearEquiv.ofBijective L ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hn).mp hi⟩

/-- 每个原分量在删去非森林边后仍然是一个分量。
用任意二值标记的沿边不变性表述，包含孤立点。 -/
theorem spanning (P : V → Prop) (h : ∀ e ∈ F.S, P (G.src e) ↔ P (G.dst e)) (e : E) :
    P (G.src e) ↔ P (G.dst e) := by
  by_cases he : e ∈ F.S
  · exact h _ he
  let i : ↥(F.Sᶜ) := ⟨e,mem_compl.mpr he⟩
  let φ : Vec V := fun v ↦ if P v then 1 else 0
  have hp := G.balance _ (F.basic i).mem φ
  rw [Finset.sum_eq_single (i:E)] at hp
  · rw [F.diag,one_mul,sub_eq_zero] at hp
    change φ (G.src e) = φ (G.dst e) at hp
    by_cases hs : P (G.src e) <;> by_cases hd : P (G.dst e) <;> simp_all [φ]
  · intro j _ hj
    by_cases ht : j ∈ F.S
    · simp [φ,h j ht]
    · simp [F.off_diagonal (i:=⟨j,mem_compl.mpr ht⟩) (j:=i) (fun he ↦
        hj (congrArg Subtype.val he.symm))]
  · simp

/-- 每条非森林边只补出一个简单圈，简单圈的朝向按该边取正号。 -/
theorem unique_cycle (i : ↥(F.Sᶜ)) (s : Finset E) (hi : (i:E) ∈ s)
    (hs : s ⊆ insert (i:E) F.S) (hc : G.SimpleCycle s) : s = edges (F.u i) := by
  obtain ⟨x,hx,_,hxt⟩ := cycle_has_flow hc
  have hn : x i ≠ 0 := mem_edges.mp (hxt.symm ▸ hi)
  obtain ⟨u,hu,h1,hsub⟩ := G.refineFlow x i hx hn
  rw [hxt] at hsub
  have he : u = F.u i := by
    apply F.determined hu.mem (F.basic i).mem
    intro j
    by_cases hj : i = j
    · subst j
      rw [h1,F.diag]
    rw [F.off_diagonal hj]
    by_contra hn'
    rcases mem_insert.mp (hs (hsub (mem_edges.mpr hn'))) with h | h
    · exact hj (Subtype.ext h.symm)
    · exact mem_compl.mp j.property h
  rw [← he]
  exact (G.simple_support hc hu.mem hsub (edges_nonempty hu.ne)).symm

end Forest
end Forest

section Growth
variable [DecidableEq E]

/-- 只假设长度不超过 2h 的简单圈不存在，按逐层关联秩计数，
每一层得到展开稿的精确增长下界 3·2^j - 2。 -/
theorem growth (s : Finset E) (o : V) (ho : o ∈ G.vertices s)
    (hd : ∀ v ∈ G.vertices s, 3 ≤ G.degree s v)
    (h : ℕ) (hn : ∀ u ⊆ s, G.SimpleCycle u → u.card ≤ 2*h → False)
    (j : ℕ) (hj : j ≤ h) : 3 * 2^j ≤ (G.ball s o j).card + 2 := by
  induction j with
  | zero =>
    have hh := Finset.card_pos.mpr (show (G.ball s o 0).Nonempty from ⟨o,G.root_in ho _⟩)
    rw [pow_zero,mul_one]
    omega
  | succ j ih =>
    have hl := ih (by omega)
    have hg := G.ball_grows s o ho hd j (by
      intro x hx hsize
      by_contra hne
      obtain ⟨e,he⟩ := edges_nonempty hne
      obtain ⟨u,hu,_,hs⟩ := G.refineFlow x e hx.1 (mem_edges.mp he)
      exact hn _ (hs.trans (kept_edges.mp hx.2)) (G.circuit_is_simple hu)
        (le_trans (card_le_card hs) (by omega)))
    rw [pow_succ, ← mul_assoc]
    omega

/-- 取 h=⌈log₂ r⌉ 时可找到含至多 2h 条边的实际简单圈。 -/
theorem short_cycle (s : Finset E) (hs : s.Nonempty)
    (hd : ∀ v ∈ G.vertices s, 3 ≤ G.degree s v)
    {r : ℕ} (hr : finrank ℚ (G.onEdges s) ≤ r) :
    2 ≤ r ∧ (Nat.clog 2 r : ℝ) ≤ logFactor r ∧
      ∃ u ⊆ s, G.SimpleCycle u ∧ u.card ≤ 2 * Nat.clog 2 r := by
  obtain ⟨e,he⟩ := hs
  have ho := G.src_mem he
  have hv := Finset.card_pos.mpr (show (G.vertices s).Nonempty from ⟨_,ho⟩)
  have hsize := G.reduced_size s ⟨e,he⟩ hd
  have hr' : 2 ≤ r := by omega
  refine ⟨hr',?_,?_⟩
  · have hc : Nat.clog 2 r ≤ depth r :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
    exact le_trans (by exact_mod_cast hc) (depth_le_log (by omega : 0 < r))
  · by_contra! hbad
    have hg := growth G s _ ho hd (Nat.clog 2 r)
      (fun u hu hc hl ↦ (hbad u hu hc).not_ge hl) _ le_rfl
    have htop : (G.ball s (G.src e) (Nat.clog 2 r)).card ≤ (G.vertices s).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hp := Nat.le_pow_clog (by decide : 1 < 2) r
    omega

end Growth

section Payment

/-- 先选最长链，再选该链成本最低的原边。分别列出纸稿的两个乘法不等式；
链长或最小费用均可为零。链本身由原边组成，所有求和都指原边坐标。 -/
theorem payment {E ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (D : ι → Finset E) (hne : ∀ i ∈ s, (D i).Nonempty) (d c : E → ℝ)
    (hd : ∀ e, 0 ≤ d e) (hc : ∀ e, 0 ≤ c e)
    {C : ℝ} (hC : (s.card : ℝ) ≤ C) :
    ∃ i ∈ s, ∃ e ∈ D i,
      (∀ j ∈ s, ∑ a ∈ D j, d a ≤ ∑ a ∈ D i, d a) ∧
      (∀ a ∈ D i, c e ≤ c a) ∧
      (∑ j ∈ s, ∑ a ∈ D j, d a) ≤ C * ∑ a ∈ D i, d a ∧
      c e * (∑ a ∈ D i, d a) ≤ ∑ a ∈ D i, d a * c a ∧
      (∑ j ∈ s, ∑ a ∈ D j, d a) * c e ≤ C * ∑ a ∈ D i, d a * c a := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i ↦ ∑ a ∈ D i, d a) hs
  obtain ⟨e,he,hmin⟩ := Finset.exists_min_image (D i) c (hne i hi)
  have h₁ := Finset.sum_le_card_nsmul s (fun j ↦ ∑ a ∈ D j, d a)
    (∑ a ∈ D i, d a) hmax
  rw [nsmul_eq_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun a _ ↦ hd a))
  have h₃ : (∑ a ∈ D i, d a) * c e ≤ ∑ a ∈ D i, d a * c a := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hmin a ha) (hd a)
  refine ⟨i,hi,e,he,hmax,hmin,h₂,(mul_comm ..).trans_le h₃,?_⟩
  exact (mul_le_mul_of_nonneg_right h₂ (hc e)).trans
    ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left h₃ ((Nat.cast_nonneg _).trans hC)))

end Payment

end BKP.PaperTree
