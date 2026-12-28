module

public import BKP.ActualSeam

/-!
# 封帽路径替换的相对版本

X 为封帽面，M 为原曲面。留在闭底面内的路径 q 的费用，是通过粘合映射
回到 M 后的实际弧长。赤道两侧允许粘回同一点，不能只估计这两个端点
在 M 中的距离。这里把传送长度界加强为同一条路径和它的模边界一链等式。
-/

@[expose] public noncomputable section
namespace BKP.Tree.Paired.Caps
open Set Function unitInterval Singular
open scoped Topology ENNReal Classical

variable {X M C : Type*} [MetricSpace X] [MetricSpace M] {m : ℕ}
  {T : Terminals X m} (B : Caps T C M) {x y z : X}

def cost (p : Path x y) := eVariationOn (B.lift ∘ p) univ

theorem cost_map (h : ContinuousOn B.lift B.base) (p : Path x y) (hp : range p ⊆ B.base) :
    B.cost p = (p.map' (h.mono hp)).length := by
  rw [Path.length_eq_eVariationOn]
  rfl

theorem cost_symm (h : ContinuousOn B.lift B.base) (p : Path x y) (hp : range p ⊆ B.base) :
    B.cost p.symm = B.cost p := by
  rw [B.cost_map h p hp, B.cost_map h _ (by rwa [Path.symm_range])]
  exact Path.length_symm (p.map' (h.mono hp))

theorem cost_trans (h : ContinuousOn B.lift B.base) (p : Path x y) (q : Path y z)
    (hp : range p ⊆ B.base) (hq : range q ⊆ B.base) :
    B.cost (p.trans q) = B.cost p + B.cost q := by
  have he : range (p.trans q) ⊆ B.base := by rw [Path.trans_range]; exact union_subset hp hq
  rw [B.cost_map h _ he,B.cost_map h _ hp,B.cost_map h _ hq,← Path.length_trans]
  congr 1
  ext t
  change B.lift ((p.trans q) t) = _
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

/-- 对每个子区间应用底面的端点估计，再对任意分割求和。 -/
theorem cost_bound (p : Path x y) (hp : range p ⊆ B.base) : B.cost p ≤ p.length := by
  unfold cost eVariationOn
  apply iSup_le
  rintro ⟨n,u,hu,_⟩
  change ∑ i ∈ Finset.range n, edist (B.lift (p (u (i+1)))) (B.lift (p (u i))) ≤ _
  refine le_trans (b := ∑ i ∈ Finset.range n, eVariationOn p (Icc (u i) (u (i+1)))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [edist_comm]
    have h := B.outside (p.subpath (u i) (u (i+1))) (by
      intro c
      rw [Path.range_subpath]
      apply disjoint_left.mpr
      rintro _ ⟨t,_,rfl⟩
      exact B.base_iff.mp (hp (mem_range_self _)) _)
    rwa [length_subpath p (hu (Nat.le_succ i))] at h
  rw [eVariationOn.sum' p hu,Path.length_eq_eVariationOn]
  exact eVariationOn.mono _ (subset_univ _)

/-- 额外几何数据只涉及回投、赤道和单个闭帽的收缩。 -/
structure Rims : Prop where
  cont : ContinuousOn B.lift B.base
  arc : ∀ c {a b}, a ∈ frontier (B.cap c) → b ∈ frontier (B.cap c) →
    ∃ q : Path a b, range q ⊆ frontier (B.cap c) ∧
      B.cost q ≤ ENNReal.ofReal (shortArc (B.circ c) (B.phase c a) (B.phase c b))
  null : ∀ c, ∃ z, ∃ H : C(I × ↥(closure (B.cap c)),X),
    (∀ x, H (0,x) = x.val) ∧ ∀ x, H (1,x) = z

theorem rim_base (c : C) : frontier (B.cap c) ⊆ B.base :=
  fun _ hx => B.rings_base (mem_iUnion.mpr ⟨c,hx⟩)

variable {B} (R : Type) [CommRing R]

theorem Rims.vanish (H : B.Rims) (c : C) (p : Path x x) (hp : range p ⊆ closure (B.cap c)) :
    loopClass R p = 0 := by
  obtain ⟨z,G,h₀,h₁⟩ := H.null c
  let a : ↥(closure (B.cap c)) := ⟨x,hp p.source_mem_range⟩
  let q : Path a a := ⟨⟨fun t => ⟨p t,hp (mem_range_self _)⟩,
    p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  have h := induced_null R (f := Seam.into _) z G h₀ h₁
  have he := DFunLike.congr_fun h (loopClass R q)
  rw [induced_loop] at he
  exact he

theorem Rims.same (H : B.Rims) (c : C) (p q : Path x y)
    (hp : range p ⊆ closure (B.cap c)) (hq : range q ⊆ closure (B.cap c)) :
    edge R p.toContinuousMap = edge R q.toContinuousMap := by
  have hz := H.vanish R c (p.trans q.symm) (by
    rw [Path.trans_range,Path.symm_range]; exact union_subset hp hq)
  have he : edge R (p.trans q.symm).toContinuousMap = 0 := congrArg Subtype.val hz
  rwa [Singular.join,Singular.reverse,← sub_eq_add_neg,sub_eq_zero] at he

def Gate (B : Caps T C M) (x u : X) (e : ℝ≥0∞) : Prop :=
  (x ∈ B.base ∧ u = x ∧ e = 0) ∨
    ∃ i, x = T.p i ∧ u = B.matchPt i ∧ e = ENNReal.ofReal (B.half i)

theorem Gate.bottom {e : ℝ≥0∞} (h : B.Gate x y e) (hx : x ∈ B.base) :
    y = x ∧ e = 0 := by
  rcases h with h|⟨i,rfl,_⟩
  · exact h.2
  · exact False.elim (B.base_iff.mp hx _ (B.pole i))

variable {u v : X} {e f : ℝ≥0∞}

/-- 两端在底面上时记录相对链等式。在极点开始或结束时只需回投长度。 -/
def Route (B : Caps T C M) (R : Type) [CommRing R] (p : Path x y)
    (u v : X) (e f : ℝ≥0∞) : Prop :=
  ∃ q : Path u v, range q ⊆ B.base ∧ B.cost q ≤ e + p.length + f ∧
    (x ∈ B.base → y ∈ B.base → edge R q.toContinuousMap = edge R p.toContinuousMap)

theorem Rims.half_arc (H : B.Rims) (i : Fin m) (hx : x ∈ frontier (B.cap (B.code i))) :
    ∃ q : Path (B.matchPt i) x, range q ⊆ B.base ∧ B.cost q ≤ ENNReal.ofReal (B.half i) := by
  obtain ⟨q,hq,hl⟩ := H.arc _ (B.matchOn i) hx
  exact ⟨q,hq.trans (B.rim_base _),hl.trans (ENNReal.ofReal_le_ofReal
    (shortArc_half (B.nonneg _) _ _))⟩

theorem Rims.local_route (H : B.Rims) (p : Path x y) (ha : B.Gate x u e) (hb : B.Gate y v f)
    (h : range p ⊆ B.base ∨ ∃ c, range p ⊆ closure (B.cap c)) :
    B.Route R p u v e f := by
  rcases h with h|⟨c,h⟩
  · obtain ⟨rfl,rfl⟩ := ha.bottom (h p.source_mem_range)
    obtain ⟨rfl,rfl⟩ := hb.bottom (h p.target_mem_range)
    exact ⟨p,h,by simpa using B.cost_bound p h,fun _ _ => rfl⟩
  have hx := h p.source_mem_range
  have hy := h p.target_mem_range
  rcases ha with ⟨ha,rfl,rfl⟩|⟨i,rfl,rfl,rfl⟩ <;>
    rcases hb with ⟨hb,rfl,rfl⟩|⟨j,rfl,rfl,rfl⟩
  · have ax := B.on_ring ha hx
    have ay := B.on_ring hb hy
    obtain ⟨q,hq,hl⟩ := H.arc _ ax ay
    refine ⟨q,hq.trans (B.rim_base _),?_,fun _ _ => H.same R c q p
      (hq.trans frontier_subset_closure) h⟩
    rw [zero_add,add_zero]
    exact hl.trans (B.hemisphere _ ax ay p h)
  · have ax := B.on_ring ha hx
    rw [← B.pole_code hy] at ax
    obtain ⟨q,hq,hl⟩ := H.half_arc j ax
    refine ⟨q.symm,by rwa [Path.symm_range],?_,fun _ ht =>
      False.elim (B.base_iff.mp ht _ (B.pole j))⟩
    rw [B.cost_symm H.cont q hq]
    exact hl.trans (le_add_self)
  · have ay := B.on_ring hb hy
    rw [← B.pole_code hx] at ay
    obtain ⟨q,hq,hl⟩ := H.half_arc i ay
    refine ⟨q,hq,?_,fun ht _ => False.elim (B.base_iff.mp ht _ (B.pole i))⟩
    rw [add_zero]
    exact hl.trans le_self_add
  have hij := B.code.injective ((B.pole_code hx).trans (B.pole_code hy).symm)
  subst j
  have hm : range (Path.refl (B.matchPt i)) ⊆ B.base :=
    range_subset_iff.mpr (fun _ => B.rim_base _ (B.matchOn i))
  refine ⟨_,hm,?_,fun ht _ => False.elim (B.base_iff.mp ht _ (B.pole i))⟩
  rw [B.cost_map H.cont _ hm]
  change (Path.refl _).length ≤ _
  simp

theorem Rims.split_route (H : B.Rims) {x y : X} (q : Path x y) (s : Finset I)
    {a b : I} (hab : a < b)
    (hs : ∀ t ∈ Set.Ioo a b, q t ∈ B.rings → t ∈ s)
    (ha : B.Gate (q a) u e) (hb : B.Gate (q b) v f) :
    B.Route R (q.subpath a b) u v e f := by
  induction s using Finset.strongInductionOn generalizing a b u v e f with
  | _ s ih =>
    by_cases h : ∀ t ∈ Set.Ioo a b, q t ∉ B.rings
    · exact H.local_route R _ ha hb (B.classify q hab h)
    push Not at h
    obtain ⟨t, ht, hq⟩ := h
    have hsub := Finset.erase_ssubset (hs t ht hq)
    have hstop : B.Gate (q t) (q t) 0 := Or.inl ⟨B.rings_base hq, rfl, rfl⟩
    obtain ⟨r,hr,lr,er⟩ := ih _ hsub ht.1 (fun z hz he ↦ Finset.mem_erase.mpr
      ⟨hz.2.ne, hs z ⟨hz.1, hz.2.trans ht.2⟩ he⟩) ha hstop
    obtain ⟨p,hp,lp,ep⟩ := ih _ hsub ht.2 (fun z hz he ↦ Finset.mem_erase.mpr
      ⟨hz.1.ne', hs z ⟨ht.1.trans hz.1, hz.2⟩ he⟩) hstop hb
    rw [add_zero] at lr
    rw [zero_add] at lp
    refine ⟨r.trans p,?_,?_,?_⟩
    · rw [Path.trans_range]
      exact union_subset hr hp
    · rw [B.cost_trans H.cont _ _ hr hp]
      apply (add_le_add lr lp).trans
      rw [← BKP.subpath_add q ht.1.le ht.2.le, add_assoc e, add_assoc e, add_assoc]
    intro hx hy
    rw [Singular.join,er hx (B.rings_base hq),ep (B.rings_base hq) hy,split_path]

theorem Rims.route (H : B.Rims) (p : Path x y) (hp : {t | p t ∈ B.rings}.Finite)
    (hx : B.Gate x u e) (hy : B.Gate y v f) : B.Route R p u v e f := by
  obtain ⟨q,hq,hl,he⟩ := H.split_route R p hp.toFinset (show (0 : I) < 1 from zero_lt_one)
    (fun _ _ h => hp.mem_toFinset.mpr h) (u := u) (v := v) (e := e) (f := f)
    (by rwa [p.source]) (by rwa [p.target])
  rw [Path.subpath_zero_one] at he hl
  exact ⟨q,hq,hl,fun ha hb => he (p.source.symm ▸ ha) (p.target.symm ▸ hb)⟩

theorem Rims.replace (H : B.Rims) (p : Path x y) (hp : {t | p t ∈ B.rings}.Finite)
    (hx : x ∈ B.base) (hy : y ∈ B.base) :
    ∃ q : Path x y, range q ⊆ B.base ∧ B.cost q ≤ p.length ∧
      edge R q.toContinuousMap = edge R p.toContinuousMap := by
  obtain ⟨q,hq,hl,he⟩ := H.route R p hp (.inl ⟨hx,rfl,rfl⟩) (.inl ⟨hy,rfl,rfl⟩)
  exact ⟨q,hq,by simpa using hl,he hx hy⟩

end BKP.Tree.Paired.Caps
