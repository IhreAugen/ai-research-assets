module

public import BKP.IntersectionFree

/-!
# 删去一链核上的边而不损失同调

保留全部顶点。若当前子图存在一条非零模二边关系，选择其系数为一的边，
从每条闭链减去该边的系数乘以此关系。奇异链的像不变，且不引入已删除的边。
-/

@[expose] public noncomputable section

namespace BKP.CoreIntegral.Drawing

open Set Filter unitInterval Singular Segments Graph
open scoped Topology

open scoped ENNReal


variable {X V E : Type*} [MetricSpace X] (D : Drawing X V E) [Fintype E]
  [DecidableEq V] [DecidableEq E]

def pad (s : Finset E) (v : ↥s → F₂) : E → F₂ :=
  fun e => if h : e ∈ s then v ⟨e,h⟩ else 0

omit [DecidableEq V] in
theorem pathMap_pad (s : Finset E) (v : ↥s → F₂) :
    D.graph.pathMap F₂ D.pos D.path (pad s v) =
      (D.shrink s).graph.pathMap F₂ (D.shrink s).pos (D.shrink s).path v := by
  let f := fun e => pad s v e • edge F₂ (D.path e).toContinuousMap
  have h : ∑ e : ↥s, f e.val = ∑ e, f e := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) f]
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by simp [f,pad,he])
  rw [Graph.Multi.pathMap_apply,Graph.Multi.pathMap_apply]
  refine h.symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,pad,dite_eq_left i.property]
  rfl

theorem erase_relation {s : Finset E} (hs : D.Spans s) {b : E → F₂}
    (hb : ∀ i ∉ s, b i = 0) (hz : D.graph.pathMap F₂ D.pos D.path b = 0)
    (e : E) (he : b e = 1) : D.Spans (s.erase e) := by
  have hc := (D.graph.in_cyclesMod_iff D.pos D.path D.inj b).mp
    (by rw [hz]; exact Submodule.zero_mem _)
  intro y
  obtain ⟨v,hv,hy⟩ := hs y
  refine ⟨v - v e • b, ⟨(D.graph.cycles F₂).sub_mem hv.1
    ((D.graph.cycles F₂).smul_mem _ hc),?_⟩,?_⟩
  · intro i hi
    by_cases hie : i = e
    · subst i
      simp [he]
    have hn : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hie,h⟩)
    simp [hv.2 i hn,hb i hn]
  rw [map_sub,map_smul,hz,smul_zero,sub_zero,hy]


theorem prune_on {s : Finset E} (hs : D.Spans s) :
    ∃ t ⊆ s, Function.Injective ((D.shrink t).graph.pathMap F₂
      (D.shrink t).pos (D.shrink t).path) ∧ D.Spans t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let F := (D.shrink s).graph.pathMap F₂ (D.shrink s).pos (D.shrink s).path
    by_cases h : Function.Injective F
    · exact ⟨s,Finset.Subset.rfl,h,hs⟩
    have hn : ∃ v : ↥s → F₂, F v = 0 ∧ v ≠ 0 := by
      by_contra! hh
      exact h (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hh))
    obtain ⟨v,hv,hne⟩ := hn
    obtain ⟨e,he⟩ := Function.ne_iff.mp hne
    have he' : v e = 1 := (show ∀ a : F₂, a ≠ 0 → a = 1 by decide) (v e) he
    have hz : D.graph.pathMap F₂ D.pos D.path (pad s v) = 0 :=
      (D.pathMap_pad s v).trans hv
    have hs' : D.Spans (s.erase e.val) := D.erase_relation hs
      (fun i hi => by simp [pad,hi]) hz e.val (by simp [pad,e.property,he'])
    obtain ⟨t,ht,hi,hm⟩ := ih _ (Finset.erase_ssubset e.property) hs'
    exact ⟨t,ht.trans (Finset.erase_subset _ _),hi,hm⟩

/-- 这里的单射是在全部边系数上，结论强于只在圈空间上的单射。 -/
theorem prune (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj)) :
    ∃ s : Finset E,
      Function.Injective ((D.shrink s).graph.pathMap F₂ (D.shrink s).pos (D.shrink s).path) ∧
      Function.Surjective ((D.shrink s).graph.toHomology
        (D.shrink s).pos (D.shrink s).path (D.shrink s).inj) := by
  obtain ⟨s,_,hi,hs⟩ := D.prune_on (spans_all hon)
  exact ⟨s,hi,hs.surjective⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem regular_shrink (s : Finset E) (hr : Geometric.Regular D) :
    Geometric.Regular (D.shrink s) :=
  ⟨fun i => hr.inj i.val,fun i => hr.avoid i.val⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem minimizing_shrink (s : Finset E) (hm : ∀ i, Minimizing (D.path i)) :
    ∀ i, Minimizing ((D.shrink s).path i) := fun i => hm i.val

omit [DecidableEq V] [DecidableEq E] in
theorem length_shrink (s : Finset E) :
    ∑ i, ((D.shrink s).path i).length ≤ ∑ e, (D.path e).length := by
  change ∑ i : ↥s, (D.path i.val).length ≤ _
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun e => (D.path e).length)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

end BKP.CoreIntegral.Drawing
