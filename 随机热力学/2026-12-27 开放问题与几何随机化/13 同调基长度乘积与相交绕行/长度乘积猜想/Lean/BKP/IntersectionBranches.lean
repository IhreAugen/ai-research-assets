module

public import BKP.IntersectionBends

/-!
# 闭路参数和折线分支的对应

半开周期的单射性保证同一个几何分支只出现一次。由此将沿路径参数的
两次单侧极限与局部图中两个半轴的读数对应起来。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


open PlaneRays

namespace FlatLoop

variable {X : Type*} [MetricSpace X] (c : FlatLoop X)
  {x : X} {j : I} {e : OpenPartialHomeomorph X P} {m n : ℝ}

/-- 两个参数侧的性质可以传到像中的去心邻域，包括参数接缝。 -/
theorem both_sides (hj : j < 1) (hx : c.path j = x) {Q : X → Prop}
    (hl : ∀ᶠ t in 𝓝 (incoming j), t < incoming j → Q (c.path t))
    (hr : ∀ᶠ t in 𝓝 j, j < t → Q (c.path t)) :
    ∀ᶠ y in 𝓝 x, y ∈ c.carrier → y ≠ x → Q y := by
  have germ (u : I) (hu : c.path u = x) : ∀ᶠ v in 𝓝 u, c.path v ≠ x → Q (c.path v) := by
    have hcy : cyclic u = j :=
      c.simple (cyclic_lt _) hj ((eval_cyclic c.path u).trans (hu.trans hx.symm))
    have hleft : ∀ᶠ v in 𝓝 u, v < u → Q (c.path v) := by
      by_cases h0 : u = 0
      · exact Eventually.of_forall fun v hv => (hv.not_ge (h0 ▸ bot_le)).elim
      have heu : incoming j = u := by
        rw [← hcy]
        by_cases h1 : u = 1
        · simp [cyclic,incoming,h1]
        · simp [cyclic,incoming,h1,h0]
      rwa [heu] at hl
    have hright : ∀ᶠ v in 𝓝 u, u < v → Q (c.path v) := by
      by_cases h1 : u = 1
      · exact Eventually.of_forall fun v hv => (hv.not_ge (h1 ▸ le_top)).elim
      have heu : j = u := by simpa [cyclic,h1] using hcy.symm
      rwa [heu] at hr
    filter_upwards [hleft,hright] with v hv hv' hvc
    rcases lt_trichotomy v u with hvu | rfl | huv
    · exact hv hvu
    · exact (hvc hu).elim
    · exact hv' huv
  let K := closure {v : I | c.path v ≠ x ∧ ¬ Q (c.path v)}
  have hk : IsClosed (c.path '' K) :=
    (isClosed_closure.isCompact.image c.path.continuous).isClosed
  have hnx : x ∈ (c.path '' K)ᶜ := by
    rintro ⟨u,hu,he⟩
    obtain ⟨v,hv,hv',hn⟩ := mem_closure_iff_nhds.mp hu
      {v | c.path v ≠ x → Q (c.path v)} (germ u he)
    exact hn (hv hv')
  filter_upwards [hk.isOpen_compl.mem_nhds hnx] with y hy hy' hn
  obtain ⟨v,rfl⟩ := hy'
  exact by_contra (fun h => hy ⟨v,subset_closure ⟨hn,h⟩,rfl⟩)

theorem isolated_param (j : I) :
    ∀ᶠ u in 𝓝 j, u ≠ j → c.path u ≠ c.path j := by
  have hfin : (c.path ⁻¹' {c.path j}).Finite :=
    Sides.finite_preimage c.path c.simple ((Set.finite_singleton _).inter_of_left _)
  have hc : IsClosed ((c.path ⁻¹' {c.path j}) \ {j}) := hfin.sdiff.isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds (x := j) (by simp)] with u hu hn he
  exact hu ⟨he,hn⟩

def horizontal (e : OpenPartialHomeomorph X P) (y : X) : F₂ := PlaneRays.sign (e y).1

private theorem fixed_sign {J : Set I} (hJ : IsPreconnected J)
    (hs : ∀ u ∈ J, c.path u ∈ e.source ∧ (e (c.path u)).1 ≠ 0) :
    ∃ a : F₂, ∀ u ∈ J, horizontal e (c.path u) = a := by
  rcases J.eq_empty_or_nonempty with h|⟨v,hv⟩
  · exact ⟨0,by simp [h]⟩
  refine ⟨horizontal e (c.path v),fun u hu =>
    constant_on hJ (fun w => horizontal e (c.path w)) ?_ hu hv⟩
  intro w hw
  have ht := ((e.continuousAt (hs w hw).1).fst.comp
    (c.path.continuous.continuousAt (x := w))).tendsto
  exact (ht.eventually (sign_near (hs w hw).2)).filter_mono nhdsWithin_le_nhds

theorem adjacent (h : BendAt c.carrier x e m n) (hx : c.path j = x) :
    ∃ a b : F₂, (∀ᶠ u in 𝓝 j, u < j → horizontal e (c.path u) = a) ∧
      (∀ᶠ u in 𝓝 j, j < u → horizontal e (c.path u) = b) := by
  subst x
  have hz : ∀ᶠ u in 𝓝 j, u ≠ j → c.path u ∈ e.source ∧ (e (c.path u)).1 ≠ 0 := by
    filter_upwards [c.path.continuous.continuousAt.eventually (e.open_source.mem_nhds h.mem),
      c.path.continuous.continuousAt.eventually h.punctured,c.isolated_param j]
      with u hu he hn hu'
    exact ⟨hu,he ⟨u,rfl⟩ (hn hu')⟩
  obtain ⟨l,r,hj,hJ,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hz
  obtain ⟨a,ha⟩ := c.fixed_sign (e := e) (J := Ico l j) isPreconnected_Ico
    (fun v hv => hsub (show v ∈ Icc l r from ⟨hv.1,hv.2.le.trans hj.2⟩) hv.2.ne)
  obtain ⟨b,hb⟩ := c.fixed_sign (e := e) (J := Ioc j r) isPreconnected_Ioc
    (fun v hv => hsub (show v ∈ Icc l r from ⟨hj.1.trans hv.1.le,hv.2⟩) hv.1.ne')
  refine ⟨a,b,?_,?_⟩
  · filter_upwards [hJ] with v hv hlt
    exact ha v ⟨hv.1,hlt⟩
  · filter_upwards [hJ] with v hv hgt
    exact hb v ⟨hgt,hv.2⟩

theorem incoming_eq (j : I) : c.path (incoming j) = c.path j := by
  unfold incoming
  split
  · subst j
    rw [c.path.source,c.path.target]
  rfl

theorem branches (h : BendAt c.carrier x e m n) (hj : j < 1) (hx : c.path j = x) :
    ∃ a : F₂, (∀ᶠ t in 𝓝 (incoming j), t < incoming j → horizontal e (c.path t) = a) ∧
      (∀ᶠ t in 𝓝 j, j < t → horizontal e (c.path t) = a+1) := by
  obtain ⟨a,_,hl,_⟩ := c.adjacent h ((c.incoming_eq j).trans hx)
  obtain ⟨_,b,_,hr⟩ := c.adjacent h hx
  refine ⟨a,hl,?_⟩
  suffices hn : a ≠ b by
    rwa [← (show ∀ r s : F₂, r ≠ s → s = r+1 by decide) a b hn]
  intro he
  subst b
  have ha := c.both_sides hj hx (Q := fun y => horizontal e y = a) hl hr
  obtain ⟨y,hy,hc,hne,hv⟩ := h.sign_occurs (a+1) ha
  have h' : a = a+1 := (hy hc hne).symm.trans hv
  exact (show ∀ a : F₂, a ≠ a+1 by decide) a h'


/-- 修正后的第一条圈在自身每一支有固定的势值。它们可以不同，
例如单侧曲线的参数接缝。 -/
theorem first_branches (h : BendAt c.carrier x e m n) (hj : j < 1) (hx : c.path j = x)
    (i : c.Index) (hi : x ∈ c.sides.U i) :
    ∃ f : F₂ → F₂, ∀ᶠ y in 𝓝 x, y ∈ c.carrier → y ≠ x →
      c.first.value i y = f (horizontal e y) := by
  obtain ⟨a,hl,hr⟩ := c.branches h hj hx
  obtain ⟨b,hb⟩ := c.first_along i (incoming j) (by rwa [c.incoming_eq,hx])
  obtain ⟨d,hd⟩ := c.first_along i j (by rwa [hx])
  let f := fun r : F₂ => if r = a then b else d
  refine ⟨f,c.both_sides hj hx ?_ ?_⟩
  · filter_upwards [hl,hb] with t ht he hlt
    rw [ht hlt,he (hlt.trans_le le_top)]
    simp [f]
  filter_upwards [hr,hd,Iio_mem_nhds hj] with t ht he ht₁ hgt
  rw [ht hgt,he ht₁]
  simp [f]

/-- 若势值在两支分别为 f(0), f(1)，则跳跃就是二者之和，
与闭路的行进方向无关。 -/
theorem jumps_branches {ι : Type*} (h : BendAt c.carrier x e m n) (hj : j < 1)
    (hx : c.path j = x) (A : Potential X ι F₂) (i : ι) (hi : x ∈ A.U i)
    (f : F₂ → F₂) (hf : ∀ᶠ y in 𝓝 x, y ∈ c.carrier → y ≠ x →
      A.value i y = f (horizontal e y)) : A.Jumps c.path j (f 0 + f 1) := by
  obtain ⟨a,hl,hr⟩ := c.branches h hj hx
  have hm : f (a+1) = f a + (f 0 + f 1) := by
    rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) a with rfl|rfl
    · simpa using ((show ∀ a b : F₂, b = a + (a + b) by decide) (f 0) (f 1))
    · rw [show (1:F₂)+1 = 0 by decide]
      exact (show ∀ a b : F₂, a = b + (a+b) by decide) _ _
  refine ⟨i,by rwa [hx],f a,?_,?_⟩
  · have hinc := (c.incoming_eq j).trans hx
    have hf' := hf
    rw [← hinc] at hf'
    filter_upwards [c.path.continuous.continuousAt.eventually hf',c.isolated_param (incoming j),hl]
      with t ht ht' he hlt
    rw [ht ⟨t,rfl⟩ (ht' hlt.ne),he hlt]
  rw [← hx] at hf
  filter_upwards [c.path.continuous.continuousAt.eventually hf,c.isolated_param j,hr]
    with t ht ht' he hgt
  rw [ht ⟨t,rfl⟩ (ht' hgt.ne'),he hgt,hm]

end FlatLoop

end BKP.Intersection
