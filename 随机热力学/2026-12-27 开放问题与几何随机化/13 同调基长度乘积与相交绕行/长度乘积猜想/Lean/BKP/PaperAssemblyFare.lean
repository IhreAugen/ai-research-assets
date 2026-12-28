module

public import BKP.TreeGraph

/-!
# 文稿第 5 节引理 18，按弦之间的树距逐段精确计长

从图圈中取出一条有向弦。对余下的路径剥去首边，记录当前起点到下一条弦入口
的所有分离割都仍在未消耗边集中。于是剥去一条树边时，恰少经过一个割。
-/

@[expose] public noncomputable section

open Finset MeasureTheory BKP.Graph BKP.Lattice
open scoped Classical

namespace BKP.Tree.Paired

variable {m k : ℕ} {a : ℕ → Fin m → Fin m} {J : ℕ}
  {p n : Fin k → Fin m} {x : Vec (Edge a J k)}

/-- 一条树边不能改变另一条树边所对应割的侧别。 -/
theorem branch_same {b e : Branch a J} (h : b ≠ e) :
    srcFlow p n x (.inl b) ∈ side e ↔ dstFlow p n x (.inl b) ∈ side e := by
  simp only [srcFlow,dstFlow,graph,Sum.elim_inl]
  split
  · exact same_side h
  · exact (same_side h).symm

theorem branch_advance (R : ℝ) (b : Branch a J) (v : Vertex a J)
    (h : dstFlow p n x (.inl b) ∈ side b ↔ v ∈ side b) :
    treeDist R (srcFlow p n x (.inl b)) v =
      4 * radius R (depth b) + treeDist R (dstFlow p n x (.inl b)) v := by
  rw [← branch_flow (p := p) (n := n) (x := x)]
  unfold treeDist
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases he : b = e
  · subst e
    simp only [splitBy, h, not_and_self, and_not_self, or_self, ite_false,add_zero]
    split_ifs with ht
    · exact ite_eq_left ht
    · exact ite_eq_right ht
  have hh := branch_same (p := p) (n := n) (x := x) he
  simp only [splitBy,hh,not_and_self,and_not_self,or_self,ite_false,zero_add]
  split_ifs with ht
  · exact (ite_eq_left ht).symm
  · exact (ite_eq_right ht).symm

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) (p n : Fin k → Fin m)
  (l : Fin k → ℝ)

/-- 第一段纯树行程的终点。空列表时就是最终目标。 -/
def nextLeaf (x : Vec (Edge Z.a T.J k)) (t : Fin m) : List (Fin k) → Vertex Z.a T.J
  | [] => leaf Z.a T.J t
  | j :: _ => leaf Z.a T.J (enter p n x j)

/-- 从一个任意树顶点起，走到各条弦的入口、经过弦，最后走树路到 t。 -/
def treeFare (x : Vec (Edge Z.a T.J k)) (t : Fin m) : List (Fin k) → Vertex Z.a T.J → ℝ
  | [], v => treeDist T.R v (leaf Z.a T.J t)
  | j :: r, v => treeDist T.R v (leaf Z.a T.J (enter p n x j)) + l j +
      treeFare x t r (leaf Z.a T.J (leave p n x j))

variable {x : Vec (Edge Z.a T.J k)}

theorem pole_fare_le (t : Fin m) (r : List (Fin k)) (i : Fin m) :
    fare Z p n l x t r i ≤ treeFare Z p n l x t r (leaf Z.a T.J i) := by
  induction r generalizing i with
  | nil => exact terminal_distance Z i t
  | cons j r ih =>
    rw [fare,treeFare]
    exact add_le_add (add_le_add_left (terminal_distance Z _ _) _) (ih _)

theorem ordered_tree_segment (hx : Signed x) (s : Finset (Edge Z.a T.J k))
    (hs : s ⊆ edges x) (u : Vertex Z.a T.J) (t : Fin m)
    (hbal : net p n x s = atOne u - atOne (leaf Z.a T.J t)) :
    ∃ D ⊆ s, net p n x D = atOne u - atOne (leaf Z.a T.J t) ∧
      ∃ r : List (Fin k), r.Nodup ∧ (∀ j, j ∈ r ↔ chord Z.a T.J k j ∈ D) ∧
      (∀ b, Sum.inl b ∉ D → (u ∈ side b ↔ nextLeaf Z p n x t r ∈ side b)) ∧
      treeFare Z p n l x t r u = ∑ e ∈ D, edgeLen Z l e := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases heq : u = leaf Z.a T.J t
    · subst u
      exact ⟨∅,empty_subset _,by simp [net],[],List.nodup_nil,
        fun _ ↦ by simp,fun _ _ ↦ Iff.rfl,by simp [treeFare]⟩
    obtain ⟨e,he,hau⟩ := outgoing p n hx hs heq hbal
    subst u
    have hnext := net_erase p n hx hs he hbal
    obtain ⟨D,hD,hnet,r,hn,hr,hcut,hfee⟩ :=
      ih _ (erase_ssubset he) ((erase_subset e s).trans hs) _ hnext
    have hf : e ∉ D := fun h ↦ notMem_erase e s (hD h)
    refine ⟨insert e D,insert_subset he (hD.trans (erase_subset _ _)),?_,?_⟩
    · rw [net_insert p n hx (hs he) hf,hnet,sub_add_sub_cancel]
    rw [sum_insert hf]
    cases e with
    | inl b =>
      refine ⟨r,hn,fun j ↦ ?_,?_,?_⟩
      · rw [hr,mem_insert]
        simp [chord]
      · intro c hc
        have hbc : b ≠ c := fun h ↦ hc (h ▸ mem_insert_self _ _)
        exact (branch_same hbc).trans (hcut c (fun h ↦ hc (mem_insert_of_mem h)))
      · have h := branch_advance T.R b _ (hcut b hf)
        rw [← hfee]
        change _ = 4 * radius T.R (depth b) + _
        cases r with
        | nil => exact h
        | cons j r =>
          rw [nextLeaf] at h
          rw [treeFare,treeFare,h]
          simp only [add_assoc]
    | inr j =>
      change chord Z.a T.J k j ∉ D at hf
      refine ⟨j :: r,List.nodup_cons.mpr ⟨fun h ↦ hf ((hr j).mp h),hn⟩,
        fun c ↦ ?_,?_,?_⟩
      · rw [List.mem_cons,hr,mem_insert]
        simp [chord]
      · intro c _
        rw [show Sum.inr j = chord Z.a T.J k j from rfl,src_chord,nextLeaf]
      · rw [show Sum.inr j = chord Z.a T.J k j from rfl,dst_chord] at hfee
        rw [show Sum.inr j = chord Z.a T.J k j from rfl,src_chord,treeFare,treeDist_self,
          zero_add,hfee]
        rfl

/-- 任一有向图圈按经过次序串联的弦和中间树段，恰好用尽原图的边长。 -/
theorem ordered_tree_circuit (hx : Circuit (graph Z.a T.J p n).space x) :
    ∃ (j : Fin k) (r : List (Fin k)), (j :: r).Nodup ∧
      (∀ i, i ∈ j :: r ↔ x (chord Z.a T.J k i) ≠ 0) ∧
      treeFare Z p n l x (enter p n x j) (j :: r) (leaf Z.a T.J (enter p n x j)) =
        Graph.length (edgeLen Z l) x := by
  obtain ⟨j,_,_,hj,_⟩ := ordered_circuit Z p n l hx
  let e := chord Z.a T.J k j
  have he : e ∈ edges x := mem_edges.mpr ((hj j).mp (List.mem_cons_self ..))
  have hnext : net p n x ((edges x).erase e) =
      atOne (leaf Z.a T.J (leave p n x j)) - atOne (leaf Z.a T.J (enter p n x j)) := by
    have h := net_erase p n hx.signs (Finset.Subset.refl _) he
      (v := srcFlow p n x e) (by rw [net_support p n hx.mem, sub_self])
    simpa only [e,src_chord,dst_chord] using h
  obtain ⟨D,hD,hnet,r,hn,hr,_,hfee⟩ :=
    ordered_tree_segment Z p n l hx.signs _ (erase_subset _ _) _ _ hnext
  have hf : e ∉ D := fun h ↦ notMem_erase e (edges x) (hD h)
  have hall : insert e D = edges x := by
    apply circuit_support p n hx (insert_subset he (hD.trans (erase_subset _ _)))
      (insert_nonempty _ _)
    rw [net_insert p n hx.signs he hf,hnet]
    simp only [e,src_chord,dst_chord,sub_add_sub_cancel,sub_self]
  refine ⟨j,r,List.nodup_cons.mpr ⟨fun h ↦ hf ((hr j).mp h),hn⟩,fun i ↦ ?_,?_⟩
  · rw [List.mem_cons,hr,← mem_edges,← hall,mem_insert]
    simp [e,chord]
  rw [treeFare,treeDist_self,zero_add,hfee,Graph.length,← hall,sum_insert hf]
  rfl

end BKP.Tree.Paired
