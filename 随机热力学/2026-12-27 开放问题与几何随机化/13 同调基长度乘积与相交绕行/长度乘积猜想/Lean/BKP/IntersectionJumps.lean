module

public import BKP.IntersectionNormal

/-!
# 局部跳跃公式的几何点版本

选择曲线上的参照值只改变沿开路的端点项。每个参数处若左右极限都存在，
则除去有限个参数外局部常值。相同几何点上的跳跃可直接相加。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


variable {X ι κ R : Type*} [TopologicalSpace X] [CommRing R]

namespace Potential

variable (A : Potential X ι R) (g : X → R) {x : X} (p : Path x x)

/-- 允许用任意点函数更换参照。在闭路上首尾的改变量抵消。 -/
def shift : Potential X ι R where
  U := A.U
  isOpen := A.isOpen
  cover := A.cover
  value i y := A.value i y - g y
  shifts i j y hi hj := by
    filter_upwards [A.shifts i j y hi hj] with z hz
    linear_combination hz

theorem shift_loop :
    (A.shift g).functional (loopClass R p) = A.functional (loopClass R p) := by
  let u := A.primitive p.toContinuousMap
  let v := (A.shift g).primitive p.toContinuousMap
  have h (t : I) : ∀ᶠ s in 𝓝 t, v s - u s + g (p s) = v t - u t + g (p t) := by
    obtain ⟨i,hi⟩ := A.cover (p t)
    filter_upwards [A.primitive_fits p.toContinuousMap t i hi,
      (A.shift g).primitive_fits p.toContinuousMap t i hi] with s hs ht
    change u s - u t = A.value i (p s) - A.value i (p t) at hs
    change v s - v t = A.value i (p s) - g (p s) - (A.value i (p t) - g (p t)) at ht
    linear_combination ht - hs
  have he := constant_of_local (fun t => v t - u t + g (p t)) h 1 0
  rw [p.target,p.source] at he
  rw [eval_loop,eval_loop]
  change v 1 - v 0 = u 1 - u 0
  linear_combination he

theorem near_jump {t : I} {w : R} (h : A.Jumps p (cyclic t) w) :
    ∀ᶠ s in 𝓝 t, s ≠ t → A.Quiet p s := by
  obtain ⟨i,hi,a,hl,hr⟩ := h
  rw [eval_cyclic] at hi
  have h₁ : ∀ᶠ s in 𝓝 t, s < t → A.value i (p s) = a := by
    by_cases h₀ : t = 0
    · exact Eventually.of_forall fun _ h => (h.not_ge (h₀ ▸ bot_le)).elim
    have he : incoming (cyclic t) = t := by
      by_cases h' : t = 1
      · simp [cyclic,incoming,h']
      simp [cyclic,incoming,h',h₀]
    rwa [he] at hl
  have h₂ : ∀ᶠ s in 𝓝 t, t < s → A.value i (p s) = a+w := by
    by_cases h₀ : t = 1
    · exact Eventually.of_forall fun _ h => (h.not_ge (h₀ ▸ le_top)).elim
    rwa [show cyclic t = t by simp [cyclic,h₀]] at hr
  filter_upwards [p.continuous.continuousAt.eventually ((A.isOpen i).mem_nhds hi),
    eventually_eventually_nhds.mpr h₁,eventually_eventually_nhds.mpr h₂]
    with s hs hleft hright hne
  refine ⟨i,hs,?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [hleft,Iio_mem_nhds hlt] with u hu hu'
    exact (hu hu').trans (hleft.self_of_nhds hlt).symm
  filter_upwards [hright,Ioi_mem_nhds hgt] with u hu hu'
  exact (hu hu').trans (hright.self_of_nhds hgt).symm

theorem near_quiet {t : I} (h : A.Quiet p t) : ∀ᶠ s in 𝓝 t, A.Quiet p s := by
  obtain ⟨i,hi,he⟩ := h
  filter_upwards [p.continuous.continuousAt.eventually ((A.isOpen i).mem_nhds hi),
    eventually_eventually_nhds.mpr he] with s hs h'
  exact ⟨i,hs,h'.mono fun _ hu => hu.trans h'.self_of_nhds.symm⟩

theorem exceptions_finite (h : ∀ t, ¬ A.Quiet p t → ∃ w, A.Jumps p (cyclic t) w) :
    {t | ¬ A.Quiet p t}.Finite := by
  have hc : IsClosed {t | ¬ A.Quiet p t} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    have ht' : A.Quiet p t := not_not.mp ht
    filter_upwards [A.near_quiet p ht'] with s hs
    exact fun h => h hs
  apply hc.isCompact.finite
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  obtain ⟨w,hw⟩ := h t ht
  rw [inf_principal_eq_bot]
  filter_upwards [(A.near_jump p hw).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hs'
  exact fun h => h (hs hs')


/-- 按几何顶点计数。一个顶点最多有一个半开参数原像。 -/
theorem count_vertices (hp : InjOn p (Iio 1)) (V : Finset X) (w : X → R)
    (hc : ∀ y ∈ V, y ∈ Set.range p)
    (hj : ∀ t, t < 1 → p t ∈ V → A.Jumps p t (w (p t)))
    (hq : ∀ t, p t ∉ V → A.Quiet p t) :
    A.functional (loopClass R p) = ∑ y ∈ V, w y := by
  classical
  let T := {t : I | t < 1 ∧ p t ∈ V}
  have ht : T.Finite := Set.Finite.of_finite_image
    (V.finite_toSet.subset (by rintro _ ⟨u,hu,rfl⟩; exact hu.2))
    (hp.mono (fun _ hu => hu.1))
  have hm (t : I) : t ∈ ht.toFinset ↔ t < 1 ∧ p t ∈ V := Set.Finite.mem_toFinset _
  rw [A.count_jumps p ht.toFinset (fun t => w (p t)) (fun t h => ((hm t).mp h).1)
    (fun t h => hj t ((hm t).mp h).1 ((hm t).mp h).2)
    (fun t h => hq t (fun hv => h ((hm _).mpr ⟨cyclic_lt _,by rwa [eval_cyclic]⟩)))]
  refine Finset.sum_bij (fun t _ => p t) (fun t h => ((hm t).mp h).2) ?_ ?_ (fun _ _ => rfl)
  · exact fun a ha b hb he => hp ((hm _).mp ha).1 ((hm _).mp hb).1 he
  intro y hy
  obtain ⟨t,rfl⟩ := hc _ hy
  exact ⟨cyclic t,(hm _).mpr ⟨cyclic_lt _,by rwa [eval_cyclic]⟩,eval_cyclic _ _⟩

end Potential


namespace Potential

variable {x y : X} (A : Potential X ι R) (B : Potential X κ R)
    (p : Path x x) (q : Path y y)

/-- 两条圈若在相同的几何点产生相同的跳跃，积分就相等。
公共点本身可以有无穷多个，只有跳跃点需要计数。 -/
theorem compare (hp : InjOn p (Iio 1)) (hq : InjOn q (Iio 1))
    (ap : ∀ t, p t ∉ Set.range q → A.Quiet p t)
    (bq : ∀ s, q s ∉ Set.range p → B.Quiet q s)
    (ab : ∀ t s, t < 1 → s < 1 → p t = q s →
      ∃ w, A.Jumps p t w ∧ B.Jumps q s w) :
    A.functional (loopClass R p) = B.functional (loopClass R q) := by
  classical
  have h (z : X) (hz : z ∈ Set.range p ∩ Set.range q) :
      ∃ w, (∀ t, t < 1 → p t = z → A.Jumps p t w) ∧
        (∀ s, s < 1 → q s = z → B.Jumps q s w) := by
    obtain ⟨⟨t,rfl⟩,s,hs⟩ := hz
    obtain ⟨w,ha,hb⟩ := ab _ _ (cyclic_lt t) (cyclic_lt s)
      (by rw [eval_cyclic,eval_cyclic,hs])
    refine ⟨w,?_,?_⟩
    · intro t' ht' he
      rwa [hp ht' (cyclic_lt t) (he.trans (eval_cyclic p t).symm)]
    intro s' hs' he
    rwa [hq hs' (cyclic_lt s) (he.trans ((eval_cyclic q s).trans hs).symm)]
  let w := fun z => if hz : z ∈ Set.range p ∩ Set.range q then (h z hz).choose else 0
  have hw (z : X) (hz : z ∈ Set.range p ∩ Set.range q) :
      (∀ t, t < 1 → p t = z → A.Jumps p t (w z)) ∧
      (∀ s, s < 1 → q s = z → B.Jumps q s (w z)) := by
    simp only [w,dite_eq_left hz]
    exact (h z hz).choose_spec
  let U := {t | ¬ A.Quiet p t}
  let V := {s | ¬ B.Quiet q s}
  have hU : p '' U ⊆ Set.range p ∩ Set.range q := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨⟨t,rfl⟩,by_contra (fun hn => ht (ap t hn))⟩
  have hV : q '' V ⊆ Set.range p ∩ Set.range q := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨by_contra (fun hn => hs (bq s hn)),s,rfl⟩
  have huf : U.Finite := A.exceptions_finite p fun t ht =>
    ⟨w (p t),(hw _ (hU ⟨t,ht,rfl⟩)).1 _ (cyclic_lt _) (eval_cyclic p t)⟩
  have hvf : V.Finite := B.exceptions_finite q fun s hs =>
    ⟨w (q s),(hw _ (hV ⟨s,hs,rfl⟩)).2 _ (cyclic_lt _) (eval_cyclic q s)⟩
  let F := (huf.image p).union (hvf.image q)
  have hF (z) (hz : z ∈ F.toFinset) := union_subset hU hV (F.mem_toFinset.mp hz)
  rw [A.count_vertices p hp F.toFinset w (fun z hz => (hF z hz).1)
        (fun t ht hz => (hw _ (hF _ hz)).1 t ht rfl)
        (fun t ht => by_contra fun hn => ht (F.mem_toFinset.mpr (Or.inl ⟨t,hn,rfl⟩))),
      B.count_vertices q hq F.toFinset w (fun z hz => (hF z hz).2)
        (fun s hs hz => (hw _ (hF _ hz)).2 s hs rfl)
        (fun s hs => by_contra fun hn => hs (F.mem_toFinset.mpr (Or.inr ⟨s,hn,rfl⟩)))]

end Potential


/-! ## 两条曲线的配套参照值 -/

namespace FlatLoop

variable [T2Space X] (c d : FlatLoop X)

abbrev Index := Option (↥(Set.range c.path))

omit [T2Space X] in
theorem indexed {z : X} (hz : z ∈ c.carrier) : ∃ t, t < 1 ∧ c.path t = z := by
  obtain ⟨t,rfl⟩ := hz
  exact ⟨cyclic t,cyclic_lt _,eval_cyclic _ _⟩

open Classical in
/-- 沿第一条圈的半开参数取原函数值作为参照。接缝处允许一次跳跃。 -/
def refValue (z : X) : F₂ :=
  if h : z ∈ c.carrier then
    c.sides.potential.primitive c.path.toContinuousMap (c.indexed h).choose
  else 0

theorem ref_apply {t : I} (ht : t < 1) :
    c.refValue (c.path t) = c.sides.potential.primitive c.path.toContinuousMap t := by
  have h : c.path t ∈ c.carrier := ⟨t,rfl⟩
  rw [refValue,dite_eq_left h,c.simple (c.indexed h).choose_spec.1 ht (c.indexed h).choose_spec.2]

/-- 在重合弧内部，同一点附近两套参照图的侧标记之和为常数。其余点
如果没有这样的常数，置零即可，跳跃公式不依赖跳跃点单独的值。 -/
def Agrees (z : X) (a : F₂) : Prop :=
  ∀ᶠ y in 𝓝 z, y ∉ c.carrier → c.sides.gauge z y + d.sides.gauge z y = a

open Classical in
def offset (z : X) : F₂ :=
  if h : ∃ a, c.Agrees d z a then h.choose else 0

theorem offset_eq {z : X} {a : F₂} (h : c.Agrees d z a) : c.offset d z = a := by
  have he : ∃ b, c.Agrees d z b := ⟨a,h⟩
  rw [offset,dite_eq_left he]
  have hh : ∀ᶠ y in 𝓝 z, y ∉ c.carrier →
      c.sides.gauge z y + d.sides.gauge z y = he.choose := he.choose_spec
  obtain ⟨y,hy,h₁,h₂⟩ := c.sides.dense_off.inter_nhds_nonempty (hh.and h)
  exact (h₁ hy).symm.trans (h₂ hy)

open Classical in
/-- 重合时的额外一位保证同一半轴上的两次读数之和，与两条弧上下
分离时相同。 -/
def partnerValue (z : X) : F₂ :=
  if z ∈ c.carrier ∩ d.carrier then c.refValue z + c.offset d z + 1 else 0

def first : Potential X c.Index F₂ := c.sides.potential.shift c.refValue
def second : Potential X d.Index F₂ := d.sides.potential.shift (c.partnerValue d)

theorem side_gauge (i : c.Index) (x : X) (hi : x ∈ c.sides.U i) :
    ∀ᶠ y in 𝓝 x, y ∉ c.carrier → c.sides.side i y - c.sides.gauge x y =
      c.sides.potentialValue i x := by
  rw [Sides.potentialValue,dite_eq_left hi]
  exact Classical.choose_spec (c.sides.germ i x hi)

theorem common_value (i : c.Index) (j : d.Index) {z : X}
    (hi : z ∈ c.sides.U i) (hj : z ∈ d.sides.U j)
    (hc : z ∈ c.carrier) (hd : z ∈ d.carrier)
    {a : F₂} (h : ∀ᶠ y in 𝓝 z, y ∉ c.carrier →
      y ∉ d.carrier ∧ c.sides.side i y + d.sides.side j y = a) :
    c.first.value i z + (c.second d).value j z = a + 1 := by
  have hok : c.Agrees d z (a - c.sides.potentialValue i z - d.sides.potentialValue j z) := by
    filter_upwards [c.side_gauge i z hi,d.side_gauge j z hj,h] with y hy hy' hne hcy
    obtain ⟨hdy,hval⟩ := hne hcy
    linear_combination -(hy hcy) - (hy' hdy) + hval
  change c.sides.potentialValue i z - c.refValue z +
    (d.sides.potentialValue j z - c.partnerValue d z) = _
  rw [partnerValue,ite_eq_left (show z ∈ c.carrier ∩ d.carrier from ⟨hc,hd⟩),c.offset_eq d hok]
  exact (show ∀ a b r s : F₂, b - r + (s - (r + (a-b-s) + 1)) = a+1 by decide) _ _ _ _

theorem first_off {i : c.Index} {z : X} (hi : z ∈ c.sides.U i) (hz : z ∉ c.carrier) :
    c.first.value i z = c.sides.side i z := by
  change c.sides.potentialValue i z - c.refValue z = _
  rw [c.sides.value_off i _ hi hz,refValue,dite_eq_right hz,sub_zero]

theorem second_off {j : d.Index} {z : X} (hj : z ∈ d.sides.U j) (hz : z ∉ d.carrier) :
    (c.second d).value j z = d.sides.side j z := by
  change d.sides.potentialValue j z - c.partnerValue d z = _
  rw [d.sides.value_off j _ hj hz,partnerValue,
    ite_eq_right (show z ∉ c.carrier ∩ d.carrier from fun h => hz h.2),sub_zero]

/-- 第一条圈上半开参数区间内的参照值抵消势增量。 -/
theorem first_along (i : c.Index) (t : I) (hi : c.path t ∈ c.sides.U i) :
    ∃ a, ∀ᶠ s in 𝓝 t, s < 1 → c.first.value i (c.path s) = a := by
  let f := c.sides.potential.primitive c.path.toContinuousMap
  refine ⟨c.sides.potential.value i (c.path t) - f t,?_⟩
  filter_upwards [c.sides.potential.primitive_fits c.path.toContinuousMap t i hi] with s hs hs'
  change c.sides.potential.value i (c.path s) - c.refValue (c.path s) = _
  rw [c.ref_apply hs']
  change f s - f t = c.sides.potential.value i (c.path s) -
    c.sides.potential.value i (c.path t) at hs
  change c.sides.potential.value i (c.path s) - f s = _
  linear_combination -hs


theorem exchange_by_jumps
    (h : ∀ u v, u < 1 → v < 1 → c.path u = d.path v →
      ∃ a, (c.second d).Jumps c.path u a ∧ c.first.Jumps d.path v a) :
    d.value c.cls = c.value d.cls := by
  have h₁ (t : I) (ht : c.path t ∉ d.carrier) : (c.second d).Quiet c.path t := by
    obtain ⟨i,hi⟩ := d.sides.cover (c.path t)
    refine ⟨i,hi,?_⟩
    filter_upwards [c.path.continuous.continuousAt.eventually ((d.sides.isOpen i).mem_nhds hi),
      c.path.continuous.continuousAt.eventually (d.sides.off i _ hi ht)] with s hs h'
    rw [c.second_off d hs h'.1,c.second_off d hi ht,h'.2]
  have h₂ (t : I) (ht : d.path t ∉ c.carrier) : c.first.Quiet d.path t := by
    obtain ⟨i,hi⟩ := c.sides.cover (d.path t)
    refine ⟨i,hi,?_⟩
    filter_upwards [d.path.continuous.continuousAt.eventually ((c.sides.isOpen i).mem_nhds hi),
      d.path.continuous.continuousAt.eventually (c.sides.off i _ hi ht)] with s hs h'
    rw [c.first_off hs h'.1,c.first_off hi ht,h'.2]
  have he := (c.second d).compare c.first c.path d.path c.simple d.simple h₁ h₂ h
  rw [first,second,Potential.shift_loop,Potential.shift_loop] at he
  exact he

end FlatLoop

end BKP.Intersection
