module

public import BKP.PaperTreeBudget

/-!
# 展开稿 §3 根、叶、行走与边的真实长度

树的顶点是 root 或在某一深度出现的终端簇。这里直接对树边定义有限行走及其长度，
验证按割求和的树距是这些行走的最小长度，并识别全部叶与全部终端。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Set MeasureTheory BKP.Tree BKP.Tree.Paired BKP.Lattice
open scoped Classical

variable {m J : ℕ} {a : ℕ → Fin m → Fin m} {R : ℝ} {u v : Vertex a J}

/-- 根深度为零，第一层子节点的深度为一。 -/
def height : Vertex a J → ℕ
  | none => 0
  | some e => depth e + 1

theorem parent_height (e : Branch a J) : height (parent e) = depth e := by
  rw [parent]
  split
  · change depth e - 1 + 1 = depth e
    omega
  · change 0 = _
    omega

theorem proper_parent (e : Branch a J) :
    height (parent e) + 1 = height (some e) := by
  rw [parent_height]
  rfl

def up (u : Vertex a J) : Vertex a J := u.bind parent

/-- 父链严格下降，恰好在规定的步数后到根。 -/
theorem reaches_root (v : Vertex a J) : up^[height v] v = none := by
  suffices ∀ k, ∀ z : Vertex a J, height z = k → up^[k] z = none from this _ _ rfl
  intro k
  induction k with
  | zero =>
    rintro (_|e) h
    · rfl
    · simp [height] at h
  | succ k ih =>
    rintro (_|e) h
    · simp [height] at h
    rw [Function.iterate_succ_apply]
    apply ih
    change height (parent e) = _
    exact Nat.succ.inj ((proper_parent e).trans h)

theorem other_side (e : Branch a J) (hv : height v ≤ height (some e)) (hne : v ≠ some e) :
    v ∉ side e := by
  cases v with
  | none => exact root_not_mem e
  | some b =>
    intro h
    obtain ⟨hdep,hsub⟩ := (some_mem e b).mp h
    have he : depth b = depth e := le_antisymm (Nat.le_of_succ_le_succ hv) hdep
    apply hne
    apply congrArg some
    apply branch_ext he
    rw [below_eq b, (node_mem_iff (below_mem e)).mp (hsub (rep_mem b)),he]

/-- 最深端点向父节点走一步，恰好少掉本边的长度。 -/
theorem remove_step (R : ℝ) (e : Branch a J) (h : v ∉ side e) :
    treeDist R (some e) v = 4 * radius R (depth e) + treeDist R (parent e) v := by
  unfold treeDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  conv_rhs => rhs; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have h₁ : splitBy (side e) (some e) v := .inl ⟨self_in e,h⟩
  have h₂ : ¬ splitBy (side e) (parent e) v := by simp [splitBy,h]
  rw [ite_eq_left h₁,ite_eq_right h₂,zero_add]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun b hb ↦ by
    rw [show splitBy (side b) (parent e) v ↔ splitBy (side b) (some e) v by
      simp only [splitBy,same_side (Finset.mem_erase.mp hb).1.symm]])

/-- 允许任意往返的有限树边行走，长度按行走重数累加。 -/
inductive Walk (R : ℝ) : Vertex a J → Vertex a J → ℝ → Prop
  | stay (u : Vertex a J) : Walk R u u 0
  | step (e : Branch a J) : Walk R (parent e) (some e) (4 * radius R (depth e))
  | reverse {u v : Vertex a J} {d : ℝ} : Walk R u v d → Walk R v u d
  | join {u v w : Vertex a J} {d c : ℝ} : Walk R u v d → Walk R v w c → Walk R u w (d+c)

theorem Walk.bound {d : ℝ} (p : Walk R u v d) (hR : 0 < R) :
    treeDist R u v ≤ d := by
  induction p with
  | stay => exact (treeDist_self ..).le
  | step => exact (treeDist_branch ..).le
  | reverse _ ih => exact (treeDist_symm ..).trans_le ih
  | join _ _ hi hj => exact (treeDist_triangle hR _ _ _).trans (add_le_add hi hj)

theorem shortest (R : ℝ) (u v : Vertex a J) : Walk R u v (treeDist R u v) := by
  suffices ∀ n, ∀ y z : Vertex a J, height y + height z ≤ n →
      Walk R y z (treeDist R y z) from this _ _ _ le_rfl
  intro n
  induction n with
  | zero =>
    rintro (_|y) (_|z) h <;> simp [height] at h
    rw [treeDist_self]
    exact .stay _
  | succ n ih =>
    have hstep (e : Branch a J) (z : Vertex a J)
        (h : height (some e) + height z ≤ n+1) (hz : height z ≤ height (some e))
        (hne : z ≠ some e) : Walk R (some e) z (treeDist R (some e) z) := by
      rw [remove_step R e (other_side e hz hne)]
      have hp := proper_parent e
      exact (Walk.step e).reverse.join (ih _ _ (by omega))
    intro y z h
    by_cases he : y = z
    · subst y
      rw [treeDist_self]
      exact .stay _
    rcases le_total (height z) (height y) with hz | hy
    · cases y with
      | none => cases z <;> simp [height] at hz he
      | some e => exact hstep e z h hz (Ne.symm he)
    · rw [treeDist_symm]
      apply Walk.reverse
      cases z with
      | none => cases y <;> simp [height] at hy he
      | some e => exact hstep e y (by omega) hy he

theorem shortest_distance (hR : 0 < R) (u v : Vertex a J) :
    IsLeast {d | Walk R u v d} (treeDist R u v) :=
  ⟨shortest R u v, fun _ h ↦ Walk.bound h hR⟩

theorem walk_nonneg {d : ℝ} (p : Walk R u v d) (hR : 0 < R) : 0 ≤ d ∧ (d = 0 → u = v) := by
  induction p with
  | stay => exact ⟨le_rfl,fun _ ↦ rfl⟩
  | step e =>
    have hp := mul_pos (by norm_num : (0:ℝ) < 4) (radius_pos hR (depth e))
    exact ⟨hp.le,fun h ↦ (hp.ne' h).elim⟩
  | reverse _ ih => exact ⟨ih.1,fun h ↦ (ih.2 h).symm⟩
  | join _ _ hi hj =>
    exact ⟨add_nonneg hi.1 hj.1,fun h ↦ (hi.2 (by linarith [hi.1,hj.1])).trans
      (hj.2 (by linarith [hi.1,hj.1]))⟩

theorem positive_distance (hR : 0 < R) (hne : u ≠ v) : 0 < treeDist R u v := by
  have h := walk_nonneg (shortest R u v) hR
  exact lt_of_le_of_ne h.1 (fun he ↦ hne (h.2 he.symm))

/-- 在任意终端的祖先链上，去掉最后一个标签恰好得到父节点。 -/
theorem parent_via (a : ℕ → Fin m → Fin m) {j : ℕ} (hj : j < J) (i : Fin m) :
    parent (via a (J:=J) ⟨j+1,by omega⟩ i) = some (via a ⟨j,by omega⟩ i) := by
  let e := via a (J:=J) ⟨j+1,by omega⟩ i
  have hr : rep e ∈ cluster a (j+1) i := rep_mem e
  have he := (node_mem_iff (cluster_mem_nodes a j i)).mp
    (cluster_nested a i (Nat.le_succ j) hr)
  change parent e = _
  unfold parent
  rw [dite_eq_left (show 0 < depth e from Nat.succ_pos _)]
  apply congrArg some
  exact branch_ext rfl he.symm

def IsLeaf (v : Vertex a J) : Prop := ∀ e, parent e ≠ v

theorem leaf_has_no_children (a : ℕ → Fin m → Fin m) (J : ℕ) (i : Fin m) :
    IsLeaf (leaf a J i) := by
  intro e he
  have h := parent_height e
  rw [he] at h
  change J + 1 = depth e at h
  exact (Nat.not_succ_le_self J) (h.trans_le (depth_le e))

/-- 每个有向叶在最后一级；即便同一标签集重复出现也保留其间的边。 -/
theorem leaf_iff (hm : 0 < m) (v : Vertex a J) :
    IsLeaf v ↔ ∃ i, leaf a J i = v := by
  constructor
  · intro h
    cases v with
    | none =>
      let e := via a (J:=J) ⟨0,Nat.succ_pos _⟩ ⟨0,hm⟩
      exact False.elim (h e (by rw [parent,dite_eq_right]; exact Nat.lt_irrefl 0))
    | some e =>
      have he : some (via a (J:=J) e.1 (rep e)) = some e :=
        congrArg some (branch_ext rfl (below_eq e).symm)
      have hd : depth e = J := by
        by_contra hn
        have hlt : depth e < J := lt_of_le_of_ne (depth_le e) hn
        exact h _ ((parent_via a hlt (rep e)).trans he)
      refine ⟨rep e,?_⟩
      rw [leaf,← he,show Fin.last J = e.1 from Fin.ext hd.symm]
  · rintro ⟨i,rfl⟩
    exact leaf_has_no_children a J i

section Actual
variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {ν : Measure M} {T : Terminals M m} {W : ℝ} {F : Finset M} (Z : Construction T ν W F)

theorem terminal_leaves (hm : 0 < m) (v : Vertex Z.a T.J) :
    IsLeaf v ↔ ∃! i, leaf Z.a T.J i = v := by
  rw [leaf_iff hm]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,fun j hj ↦ leaf_injective Z (hj.trans hi.symm)⟩
  · exact ExistsUnique.exists

/-- 顶点承载的开域，根不另设一条入边。 -/
def domain (e : Branch Z.a T.J) := Z.domain (depth e) (below e)

/-- 某终端属于开域，当且仅当对应树叶被该树边切到下方。 -/
theorem terminal (e : Branch Z.a T.J) (i : Fin m) :
    T.p i ∈ domain Z e ↔ leaf Z.a T.J i ∈ side e := by
  rw [domain,leaf_mem,Z.terminal_iff (depth_le e) (below_mem e)]

theorem branches_disjoint :
    Pairwise (fun e u : Branch Z.a T.J ↦ Disjoint (frontier (domain Z e)) (frontier (domain Z u))) :=
  fun e u h ↦ Z.frontiers_disjoint (below_mem e) (below_mem u) (fun h' ↦ h (branch_ext h'.1 h'.2))

theorem below_closure {e u : Branch Z.a T.J} (hu : some u ∈ side e) (hne : u ≠ e) :
    closure (domain Z u) ⊆ domain Z e := by
  have hlt := ((parent_mem e u).mp ((same_side hne).mpr hu)).1
  exact Z.nested hlt (below_mem u) (below_mem e) ((some_mem e u).mp hu).2

theorem incomparable {e u : Branch Z.a T.J} (hu : some u ∉ side e) (he : some e ∉ side u) :
    Disjoint (closure (domain Z u)) (closure (domain Z e)) := by
  apply Z.separate (below_mem u) (below_mem e)
  by_contra h
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp h
  have h₁ := (node_mem_iff (below_mem u)).mp hi
  have h₂ := (node_mem_iff (below_mem e)).mp hi'
  rcases le_total (depth u) (depth e) with h | h
  · exact he ((some_mem u e).mpr ⟨h,by rw [h₁,h₂]; exact cluster_nested Z.a i h⟩)
  · exact hu ((some_mem e u).mpr ⟨h,by rw [h₁,h₂]; exact cluster_nested Z.a i h⟩)

theorem all_legs (i j : Fin m) {d : ℝ} (h : Walk T.R (leaf Z.a T.J i) (leaf Z.a T.J j) d) :
    dist (T.p i) (T.p j) ≤ d := (terminal_distance Z i j).trans (h.bound T.positive)

/-- 周长按真正的父子距离取权。 -/
theorem total :
    ∑ e : Branch Z.a T.J, treeDist T.R (parent e) (some e) *
      ν.real (frontier (domain Z e)) ≤ 26 * (harmonic m : ℝ) * W := by
  simp_rw [treeDist_branch,domain]
  rw [sum_branches Z.a T.J (fun d C ↦ 4 * radius T.R d * ν.real (frontier (Z.domain d C)))]
  exact Z.budget

end Actual

end BKP.PaperTree
