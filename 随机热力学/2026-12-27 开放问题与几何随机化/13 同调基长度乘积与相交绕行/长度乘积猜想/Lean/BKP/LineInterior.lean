module

public import BKP.Segments
public import Mathlib.Topology.Order.IntermediateValue

/-!
# 紧的一维无边流形由有限条圆组成

下面只用拓扑。每一点附近有一条嵌入弧穿过它。紧性给出有限子覆盖，
将所有弧的端点标为顶点。沿弧走到下一个标记，若没有封口就严格增加
已经到过的顶点数。一个局部实坐标和介值定理保证不会在弧的内部岔开。

本文件证明局部论断。用 I 表示闭单位区间，端点也在路径的定义域内。
-/

@[expose] public noncomputable section
namespace BKP.Line
open Set Filter unitInterval Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- 点 x 的邻域由一条经过 x 的嵌入弧覆盖，且 x 不是端点。 -/
def Charts (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ p : C(I, X), Injective p ∧ range p ∈ 𝓝 x ∧
    ∃ s ∈ Ioo (0:I) 1, p s = x

lemma inner_interval {s : I} (hs : s ∈ Ioo (0:I) 1) {U : Set I} (hU : U ∈ 𝓝 s) :
    ∃ a b, a < s ∧ s < b ∧ Icc a b ⊆ U := by
  obtain ⟨l,r,⟨hl,hr⟩,h⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0,hs.1⟩ ⟨1,hs.2⟩).mp hU
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  exact ⟨a,b,ha',hb,fun _ hx => h ⟨ha.trans_le hx.1,hx.2.trans_lt hb'⟩⟩

lemma real_interior {g : I → ℝ} {s : I} (hs : s ∈ Ioo (0:I) 1)
    {U : Set I} (hU : U ∈ 𝓝 s) (h : ContinuousOn g U) (hi : InjOn g U) :
    g '' U ∈ 𝓝 (g s) := by
  obtain ⟨a,b,ha,hb,hsub⟩ := inner_interval hs hU
  have hab := (ha.trans hb).le
  have hc := h.mono hsub
  have ha' := left_mem_Icc.mpr hab
  have hb' := right_mem_Icc.mpr hab
  have hs' : s ∈ Icc a b := ⟨ha.le,hb.le⟩
  have H := image_mono (f := g) (Ioo_subset_Icc_self.trans hsub)
  rcases hc.strictMonoOn_of_injOn_Icc' hab (hi.mono hsub) with hm | hm
  · exact mem_of_superset (Ioo_mem_nhds (hm ha' hs' ha) (hm hs' hb' hb))
      ((intermediate_value_Ioo hab hc).trans H)
  · exact mem_of_superset (Ioo_mem_nhds (hm hs' hb' hb) (hm ha' hs' ha))
      ((intermediate_value_Ioo' hab hc).trans H)

variable [T2Space X] {p : I → X}

/-- 任意嵌入弧在自身的像上给出单值连续实坐标。 -/
lemma arc_coordinate (hp : Continuous p) (hi : Injective p) :
    ∃ e : X → ℝ, ContinuousOn e (range p) ∧ InjOn e (range p) ∧
      (∀ t, e (p t) = t) ∧ ∀ x, e x ≤ 1 := by
  let e : X → ℝ := fun x => (invFun p x).val
  have he : ContinuousOn (invFun p) (range p) := by
    rw [(hp.isClosedEmbedding hi).isEmbedding.continuousOn_iff]
    exact continuousOn_id.congr fun _ hx => invFun_eq hx
  have h (t : I) : e (p t) = t := congrArg Subtype.val (leftInverse_invFun hi t)
  refine ⟨e,continuous_subtypeVal.comp_continuousOn he,?_,h,fun x => (invFun p x).property.2⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ huv
  rw [h,h] at huv
  exact congrArg p (Subtype.ext huv)

omit [T2Space X] in
lemma coord_interior {q : I → X} (hq : Continuous q)
    {s : I} (hs : s ∈ Ioo (0:I) 1) (hi : InjOn q (Iio 1))
    {e : X → ℝ} {V : Set X} (hv : V ∈ 𝓝 (q s)) (hc : ContinuousOn e V) (hj : InjOn e V) :
    e '' (V ∩ range q) ∈ 𝓝 (e (q s)) := by
  let U := q ⁻¹' V ∩ Iio 1
  have hu : U ∈ 𝓝 s :=
    inter_mem (hq.continuousAt.preimage_mem_nhds hv) (Iio_mem_nhds hs.2)
  have hm : MapsTo q U V := fun _ h => h.1
  apply mem_of_superset (real_interior hs hu (hc.comp hq.continuousOn hm)
    (hj.comp (hi.mono inter_subset_right) hm))
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨q a,⟨ha.1,mem_range_self a⟩,rfl⟩

theorem Charts.interior (H : Charts X) (hp : Continuous p)
    (hi : InjOn p (Iio 1)) {s : I} (hs : s ∈ Ioo (0:I) 1) : range p ∈ 𝓝 (p s) := by
  obtain ⟨q,hq,hv,_⟩ := H (p s)
  obtain ⟨e,he,hj,_⟩ := arc_coordinate q.continuous hq
  have hn := coord_interior hp hs hi hv he hj
  filter_upwards [hv,(he.continuousAt hv).preimage_mem_nhds hn] with z hz hz'
  obtain ⟨y,⟨hy,hyp⟩,hey⟩ := hz'
  exact (hj hy hz hey) ▸ hyp

/-- 嵌入弧不能覆盖其终点的邻域，否则逆坐标应越过 1。 -/
theorem Charts.no_end (H : Charts X) (hp : Continuous p) (hi : Injective p) :
    range p ∉ 𝓝 (p 1) := by
  intro hv
  obtain ⟨q,hq,_,s,hs,heq⟩ := H (p 1)
  obtain ⟨e,he,hj,heq',hb⟩ := arc_coordinate hp hi
  rw [← heq] at hv
  have hn := coord_interior q.continuous hs hq.injOn hv he hj
  rw [heq,heq',show ((1:I):ℝ) = 1 from rfl] at hn
  have : Iic (1:ℝ) ∈ 𝓝 1 := mem_of_superset hn (by
    rintro _ ⟨x,_,rfl⟩
    exact hb x)
  simp [← mem_interior_iff_mem_nhds] at this

/-- 一条简单弧的两端是唯一可能的边界点。连通集避开这两点后，
一旦含有弧外的点就全部在弧外。 -/
theorem Charts.avoid (H : Charts X) (hp : Continuous p) (hi : Injective p)
    {S : Set X} (hs : IsPreconnected S) (h0 : p 0 ∉ S) (h1 : p 1 ∉ S)
    (he : ¬ S ⊆ range p) : Disjoint S (range p) := by
  obtain ⟨y,hy,hy'⟩ := not_subset.mp he
  have hu : S ⊆ (range p)ᶜ ∪ _root_.interior (range p) := by
    intro x hx
    by_cases ha : x ∈ range p
    · obtain ⟨s,rfl⟩ := ha
      have hl : 0 < s := lt_of_le_of_ne (unitInterval.nonneg s) (by
        rintro rfl
        exact h0 hx)
      have hr : s < 1 := lt_of_le_of_ne (unitInterval.le_one s) (by
        rintro rfl
        exact h1 hx)
      exact .inr (mem_interior_iff_mem_nhds.mpr (H.interior hp hi.injOn ⟨hl,hr⟩))
    exact .inl ha
  have hh := hs.subset_left_of_subset_union (isCompact_range hp).isClosed.isOpen_compl
    isOpen_interior (disjoint_compl_left.mono_right interior_subset) hu ⟨y,hy,hy'⟩
  exact disjoint_left.mpr fun x hx => hh hx

/-- 有限子覆盖只用于记录端点。曲面本身无需预先给出三角剖分。 -/
theorem Charts.finite_marks [CompactSpace X] (H : Charts X) :
    ∃ V : Set X, V.Finite ∧ ∀ x : X, ∃ p : C(I,X), Injective p ∧
      p 0 ∈ V ∧ p 1 ∈ V ∧ ∃ s ∈ Ioo (0:I) 1, p s = x := by
  choose p hi hn s hs he using H
  let U := fun x => range (p x) \ {p x 0,p x 1}
  have hu (x : X) : U x ∈ 𝓝 x := by
    have hz : x ∉ ({p x 0,p x 1} : Set X) := by
      rw [mem_insert_iff,mem_singleton_iff]
      exact not_or_intro (fun h => (hs x).1.ne' (hi x ((he x).trans h)))
        (fun h => (hs x).2.ne (hi x ((he x).trans h)))
    exact inter_mem (hn x) ((isClosed_singleton.insert _).isOpen_compl.mem_nhds hz)
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hu x)
  refine ⟨(fun y => p y 0) '' t ∪ (fun y => p y 1) '' t,
    ((t.finite_toSet).image _).union ((t.finite_toSet).image _),?_⟩
  intro x
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  obtain ⟨⟨u,rfl⟩,h⟩ := hx
  refine ⟨p y,hi y,.inl ⟨y,hy,rfl⟩,.inr ⟨y,hy,rfl⟩,u,⟨?_,?_⟩,rfl⟩
  · exact lt_of_le_of_ne (unitInterval.nonneg u) fun hu' =>
      h (.inl (congrArg (p y) hu'.symm))
  · exact lt_of_le_of_ne (unitInterval.le_one u) fun hu' =>
      h (.inr (congrArg (p y) hu'))

theorem Charts.interval (H : Charts X) (hp : Continuous p) (hi : Injective p)
    {a s b : I} (hl : a < s) (hr : s < b) : p '' Ioo a b ∈ 𝓝 (p s) := by
  have hs : s ∈ Ioo (0:I) 1 :=
    ⟨(unitInterval.nonneg a).trans_lt hl,hr.trans_le (unitInterval.le_one b)⟩
  have h := image_mem_map (m := p) (Ioo_mem_nhds hl hr)
  rwa [(hp.isClosedEmbedding hi).isEmbedding.map_nhds_eq,
    nhdsWithin_eq_nhds.mpr (H.interior hp hi.injOn hs)] at h

lemma neighbours {S : Set I} (h : S.Finite) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {s : I} (hs : s ∈ Ioo (0:I) 1) :
    ∃ a b, a < s ∧ s < b ∧ a ∈ S ∧ b ∈ S ∧
      Disjoint (Ioo a s) S ∧ Disjoint (Ioo s b) S := by
  obtain ⟨a,ha,hh⟩ := (h.inter_of_left (Iio s)).exists_maximal ⟨0,h0,hs.1⟩
  obtain ⟨b,hb,hk⟩ := (h.inter_of_left (Ioi s)).exists_minimal ⟨1,h1,hs.2⟩
  refine ⟨a,b,ha.2,hb.2,ha.1,hb.1,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro v hv hv'
    exact hv.1.not_ge (hh ⟨hv',hv.2⟩ hv.1.le)
  · intro v hv hv'
    exact hv.2.not_ge (hk ⟨hv',hv.1⟩ hv.2.le)

/-- 终点左右的开子弧中至少有一条完全不和原弧相遇。 -/
theorem Charts.free_side (H : Charts X) (hp : Continuous p) (hi : Injective p)
    {q : I → X} (hq : Continuous q) (hj : Injective q) {s : I} (hs : s ∈ Ioo (0:I) 1)
    (he : q s = p 1) {V : Set X} (hv : V.Finite)
    (h0 : q 0 ∈ V) (h1 : q 1 ∈ V) (hx : p 0 ∈ V) (hy : p 1 ∈ V) :
    ∃ t : I, s ≠ t ∧ q t ∈ V ∧ Disjoint (q '' uIoo s t) (range p) := by
  let S := q ⁻¹' V
  have hfin : S.Finite := hv.preimage hj.injOn
  obtain ⟨a,b,ha,hb,ha',hb',hd,he'⟩ := neighbours hfin h0 h1 hs
  have step {u v : I} (hdis : Disjoint (Ioo u v) S) (hno : ¬ q '' Ioo u v ⊆ range p) :
      Disjoint (q '' Ioo u v) (range p) := by
    have hmiss : Disjoint (q '' Ioo u v) V := by
      apply disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩
      exact disjoint_left.mp hdis hz
    exact H.avoid hp hi (isPreconnected_Ioo.image q hq.continuousOn)
      (fun h => disjoint_left.mp hmiss h hx) (fun h => disjoint_left.mp hmiss h hy) hno
  by_cases hleft : q '' Ioo a s ⊆ range p
  · refine ⟨b,hb.ne,hb',?_⟩
    rw [uIoo_of_lt hb]
    apply step he'
    intro hright
    apply H.no_end hp hi
    have hv' := H.interval hq hj ha hb
    rw [he] at hv'
    refine mem_of_superset hv' ?_
    rintro _ ⟨v,hv₁,rfl⟩
    rcases lt_trichotomy v s with h | rfl | h
    · exact hleft ⟨v,⟨hv₁.1,h⟩,rfl⟩
    · exact ⟨1,he.symm⟩
    · exact hright ⟨v,⟨h,hv₁.2⟩,rfl⟩
  · refine ⟨a,ha.ne',ha',?_⟩
    rw [uIoo_of_gt ha]
    exact step hd hleft

end BKP.Line
