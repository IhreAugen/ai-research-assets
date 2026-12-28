module

public import BKP.LineInterior

/-!
# 标记有限个端点后将弧延长至封口

在从 x 出发的所有嵌入弧中，找一条使已访问的标记集按包含关系极大的弧。
终点附近有一个空方向。走到下一标记，若仍是一条嵌入弧就与极大性矛盾。
所以这一步恰好返回 x。封闭弧的像同时开闭，再用一次紧性。
-/

@[expose] public noncomputable section
namespace BKP.Line
open Set Filter unitInterval Function
open scoped Topology

variable {X : Type*} [MetricSpace X]

def cut (q : C(I,X)) (s t : I) : Path (q s) (q t) where
  toFun := q ∘ Icc.convexComb s t
  continuous_toFun := q.continuous.comp (Icc.continuous_convexComb s t)
  source' := by simp
  target' := by simp

theorem cut_inj {q : C(I,X)} (hi : Injective q) {s t : I} (hn : s ≠ t) :
    Injective (cut q s t) := by
  intro u v h
  have he : Icc.convexComb s t u = Icc.convexComb s t v := hi h
  have hh := congrArg Subtype.val he
  rw [Icc.coe_convexComb,Icc.coe_convexComb] at hh
  have ht : (s:ℝ) - t ≠ 0 := sub_ne_zero.mpr fun e => hn (Subtype.ext e)
  apply Subtype.ext
  apply mul_left_cancel₀ ht
  linarith

lemma cut_inner {q : C(I,X)} (hi : Injective q) {s t : I} (hn : s ≠ t)
    {u : I} (hu : u ≠ 0) (hu' : u ≠ 1) : cut q s t u ∈ q '' uIoo s t := by
  have ha : Icc.convexComb s t u ∈ uIcc s t := by
    rw [← Path.range_subpathAux]
    exact mem_range_self _
  have h0 : Icc.convexComb s t u ≠ s := by
    intro h
    apply hu
    apply cut_inj hi hn
    exact (congrArg q h).trans (cut q s t).source.symm
  have h1 : Icc.convexComb s t u ≠ t := by
    intro h
    apply hu'
    apply cut_inj hi hn
    exact (congrArg q h).trans (cut q s t).target.symm
  refine ⟨Icc.convexComb s t u,?_,rfl⟩
  rcases hn.lt_or_gt with h | h
  · rw [uIcc_of_le h.le] at ha
    rw [uIoo_of_lt h]
    exact ⟨ha.1.lt_of_ne h0.symm,ha.2.lt_of_ne h1⟩
  · rw [uIcc_of_ge h.le] at ha
    rw [uIoo_of_gt h]
    exact ⟨ha.1.lt_of_ne h1.symm,ha.2.lt_of_ne h0⟩

variable {x y z : X}

lemma Charts.next {V : Set X} (H : Charts X) (hv : V.Finite)
    (hV : ∀ x : X, ∃ q : C(I,X), Injective q ∧ q 0 ∈ V ∧ q 1 ∈ V ∧
      ∃ s ∈ Ioo (0:I) 1, q s = x)
    {p : Path x y} (hi : Injective p) :
    ∃ z, z ∈ insert y (insert x V) ∧ ∃ q : Path y z, Injective q ∧
      (∀ u ∈ Ioo (0:I) 1, q u ∉ range p) := by
  obtain ⟨e,he,h0,h1,s,hs,hs'⟩ := hV y
  obtain ⟨t,hne,ht,hd⟩ := H.free_side p.continuous hi e.continuous he hs
    (hs'.trans p.target.symm) ((hv.insert x).insert y) (.inr (.inr h0)) (.inr (.inr h1))
    (by simp) (by simp)
  refine ⟨e t,ht,(cut e s t).cast hs'.symm rfl,cut_inj he hne,?_⟩
  intro u hu
  exact disjoint_left.mp hd (cut_inner he hne hu.1.ne' hu.2.ne)

lemma Charts.close_or_new (H : Charts X) {p : Path x y} {q : Path y z}
    (hi : Injective p) (hj : Injective q)
    (hd : ∀ u ∈ Ioo (0:I) 1, q u ∉ range p) (hz : z ∈ range p) : z = x := by
  have hy : y ≠ z := fun h => zero_ne_one (hj (q.source.trans (h.trans q.target.symm)))
  obtain ⟨s,hs⟩ := hz
  by_contra hx
  have h0 : 0 < s := lt_of_le_of_ne (unitInterval.nonneg s) (by
    rintro rfl
    exact hx (hs.symm.trans p.source))
  have h1 : s < 1 := lt_of_le_of_ne (unitInterval.le_one s) (by
    rintro rfl
    exact hy (p.target.symm.trans hs))
  have hn := H.interior p.continuous hi.injOn ⟨h0,h1⟩
  rw [hs,← q.target] at hn
  have hc : (1:I) ∈ closure (Ioo (0:I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_nhds.mp hc _
    (q.continuous.continuousAt.preimage_mem_nhds hn)
  exact hd u hu' hu

/-- 每一点都能作为两条只在端点相交的嵌入弧的公共端点。 -/
theorem Charts.two_arcs [CompactSpace X] (H : Charts X) (x : X) :
    ∃ y, ∃ p : Path x y, ∃ q : Path y x, Injective p ∧ Injective q ∧
      ∀ u ∈ Ioo (0:I) 1, q u ∉ range p := by
  obtain ⟨V,hv,hV⟩ := H.finite_marks
  let F : Set (Set X) := {A | ∃ y, ∃ p : Path x y, Injective p ∧ A = V ∩ range p}
  have hf : F.Finite := hv.powerset.subset (by
    rintro _ ⟨y,p,_,rfl⟩
    exact inter_subset_left)
  have hn : F.Nonempty := by
    obtain ⟨e,he,_,_,s,hs,rfl⟩ := hV x
    exact ⟨_,e 1,cut e s 1,cut_inj he hs.2.ne,rfl⟩
  obtain ⟨A,⟨y,p,hi,rfl⟩,hh⟩ := hf.exists_maximal hn
  obtain ⟨z,hz,q,hj,hd⟩ := H.next hv hV hi
  by_cases h : z ∈ range p
  · obtain rfl := H.close_or_new hi hj hd h
    exact ⟨y,p,q,hi,hj,hd⟩
  have hm : z ∈ V := by
    rcases hz with rfl | rfl | hz
    · exact (h p.target_mem_range).elim
    · exact (h p.source_mem_range).elim
    · exact hz
  have hk : Injective (p.trans q) := by
    apply injOn_univ.mp
    apply Segments.splice_inj hi hj
    intro u v he
    by_cases h₀ : v = 0
    · exact .inl h₀
    by_cases h₁ : v = 1
    · subst v
      exact (h ⟨u,he.trans q.target⟩).elim
    exact (hd v ⟨(show (0:I) ≤ v from unitInterval.nonneg v).lt_of_ne (Ne.symm h₀),
      (show v ≤ (1:I) from unitInterval.le_one v).lt_of_ne h₁⟩ ⟨u,he⟩).elim
  have hw : V ∩ range (p.trans q) ∈ F := ⟨z,p.trans q,hk,rfl⟩
  have hsub : V ∩ range p ⊆ V ∩ range (p.trans q) := by
    rw [Path.trans_range]
    exact inter_subset_inter_right _ subset_union_left
  have ht : z ∈ V ∩ range p := hh hw hsub (show z ∈ V ∩ range (p.trans q)
    from ⟨hm,(p.trans q).target_mem_range⟩)
  exact (h ht.2).elim

lemma reverse_missing {p : Path x y} {q : Path y x} (hi : Injective p)
    (hd : ∀ u ∈ Ioo (0:I) 1, q u ∉ range p) :
    ∀ u ∈ Ioo (0:I) 1, p u ∉ range q := by
  rintro u hu ⟨v,he⟩
  by_cases h₀ : v = 0
  · subst v
    exact hu.2.ne (hi (he.symm.trans (q.source.trans p.target.symm)))
  by_cases h₁ : v = 1
  · subst v
    exact hu.1.ne' (hi (he.symm.trans (q.target.trans p.source.symm)))
  exact hd v ⟨(show (0:I) ≤ v from unitInterval.nonneg v).lt_of_ne (Ne.symm h₀),
      (show v ≤ (1:I) from unitInterval.le_one v).lt_of_ne h₁⟩ ⟨u,he.symm⟩

lemma splice_simple {p : Path x y} {q : Path y x} (hi : Injective p) (hj : Injective q)
    (hd : ∀ u ∈ Ioo (0:I) 1, q u ∉ range p) : InjOn (p.trans q) (Iio 1) := by
  apply Segments.splice_inj hi hj
  intro u v he
  by_cases h₀ : v = 0
  · exact .inl h₀
  by_cases h₁ : v = 1
  · exact .inr ⟨by simp,h₁⟩
  exact (hd v ⟨(show (0:I) ≤ v from unitInterval.nonneg v).lt_of_ne (Ne.symm h₀),
    (show v ≤ (1:I) from unitInterval.le_one v).lt_of_ne h₁⟩ ⟨u,he⟩).elim

lemma Charts.arc_end (H : Charts X) {p : Path x y} {q : Path y x}
    (hi : Injective p) (hj : Injective q)
    (hd : ∀ u ∈ Ioo (0:I) 1, q u ∉ range p) : range p ∪ range q ∈ 𝓝 y := by
  let t : I := ⟨1/2,by norm_num,by norm_num⟩
  have ht : t ∈ Ioo (0:I) 1 :=
    ⟨show (0:ℝ) < 1/2 by norm_num,show (1:ℝ)/2 < 1 by norm_num⟩
  have h := H.interior (p.trans q).continuous (splice_simple hi hj hd) ht
  have he : p.trans q t = y := by
    rw [Path.trans_apply,dite_eq_left (show (t:ℝ) ≤ 1/2 from le_rfl)]
    exact (congrArg p (Subtype.ext (show (2:ℝ) * (1/2) = 1 by norm_num))).trans p.target
  rwa [he,Path.trans_range] at h

/-- 每个连通分支有一条闭路参数化，除首尾外处处单射。 -/
theorem Charts.component [CompactSpace X] (H : Charts X) (x : X) :
    ∃ p : Path x x, InjOn p (Iio 1) ∧ IsOpen (range p) ∧ range p = connectedComponent x := by
  obtain ⟨y,p,q,hi,hj,hd⟩ := H.two_arcs x
  have he := splice_simple hi hj hd
  have hx : range (p.trans q) ∈ 𝓝 x := by
    rw [Path.trans_range, union_comm]
    exact H.arc_end hj hi (reverse_missing hi hd)
  have ho : IsOpen (range (p.trans q)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨s,rfl⟩
    by_cases h₀ : s = 0
    · rwa [h₀,Path.source]
    by_cases h₁ : s = 1
    · rwa [h₁,Path.target]
    exact H.interior (p.trans q).continuous he ⟨lt_of_le_of_ne
      (unitInterval.nonneg s) (Ne.symm h₀),lt_of_le_of_ne (unitInterval.le_one s) h₁⟩
  refine ⟨p.trans q,he,ho,Subset.antisymm ?_ ?_⟩
  · exact (isPreconnected_range (p.trans q).continuous).subset_connectedComponent
      (p.trans q).source_mem_range
  · exact isPreconnected_connectedComponent.subset_isClopen
      ⟨(isCompact_range (p.trans q).continuous).isClosed,ho⟩
      ⟨x,mem_connectedComponent,(p.trans q).source_mem_range⟩

theorem Charts.finite_components [CompactSpace X] (H : Charts X) :
    (range (connectedComponent : X → Set X)).Finite := by
  have ho (x : X) : IsOpen (connectedComponent x) := by
    obtain ⟨p,_,h,hp⟩ := H.component x
    rwa [← hp]
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover connectedComponent ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  apply ((s.finite_toSet).image connectedComponent).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨y,hy,connectedComponent_eq hxy⟩

theorem Charts.circles [CompactSpace X] (H : Charts X) :
    ∃ (n : ℕ) (x : Fin n → X) (p : ∀ i, Path (x i) (x i)),
      (∀ i, InjOn (p i) (Iio 1)) ∧
      (Pairwise fun i j => Disjoint (range (p i)) (range (p j))) ∧
      ∀ y : X, ∃ i, y ∈ range (p i) := by
  classical
  let A := range (connectedComponent : X → Set X)
  let _ : Fintype A := H.finite_components.fintype
  let e := (Fintype.equivFin A).symm
  have hx (i : Fin (Fintype.card A)) : ∃ x, connectedComponent x = (e i).val :=
    (e i).property
  choose x h using hx
  choose p hi ho he using fun i => H.component (x i)
  refine ⟨_,x,p,hi,?_,?_⟩
  · intro i j hij
    rw [he i, he j]
    refine connectedComponent_disjoint fun h' => hij (e.injective ?_)
    exact Subtype.ext ((h i).symm.trans (h'.trans (h j)))
  · intro y
    obtain ⟨i,hi'⟩ := e.surjective ⟨connectedComponent y,y,rfl⟩
    exact ⟨i,by rw [he,h,hi']; exact mem_connectedComponent⟩

end BKP.Line
