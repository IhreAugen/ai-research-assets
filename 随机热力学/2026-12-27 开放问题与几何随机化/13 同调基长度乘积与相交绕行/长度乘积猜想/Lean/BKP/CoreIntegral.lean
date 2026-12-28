module

public import BKP.Skeleton
public import BKP.Represent
public import BKP.Lattice
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# 第 6 节厚核的整系数提升

从一张有限图及其实际补域的闭包、边两侧的面标签出发。先合并补域，保持模二
同调满射，再在连通的补集中闭合小横截弧。图引理的标记边给出的交数矩阵是
对角为一的上三角阵，扮演原文生成森林的基本圈与横截对偶的角色。

几何输入为初始图及面关联、初始补域的模二边界在曲面上为零、局部横截弧的
有向交数规则，以及定向闭曲面的整同调自由性。这里不构造一般位置扰动，
也不从三角剖分构造初始补域的二维链。
-/

@[expose] public noncomputable section

namespace BKP.CoreIntegral

open Graph Graph.Multi Singular Module Set Metric Filter
open scoped ENNReal Topology

/-! ## 曲面去掉有限顶点后仍然连通 -/

section Punctured

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]

/-- 每个点有任意小的平面坐标邻域。删去任意可数集之后该邻域仍连通。 -/
theorem connected_patch {T : Set X} (ht : T.Countable) (x : X) {U : Set X}
    (hu : U ∈ 𝓝 x) : ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsConnected (W ∩ Tᶜ) := by
  let c := chartAt Plane x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hcx : c x ∈ c.target := c.map_source hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds hcx)
    (c.image_mem_nhds hx (inter_mem hu (c.open_source.mem_nhds hx))))
  let d : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univBall (c x) r
  have hd (y : Plane) : y ∈ d.source := by simp [d]
  have hdt : d.target = ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hdc (y : Plane) : d y ∈ c.target := (hsub (hdt ▸ d.map_source (hd y))).1
  let f : Plane → X := c.symm ∘ d
  have hinj : Function.Injective f := by
    intro y z hyz
    exact d.injOn (hd y) (hd z) (c.symm.injOn (hdc y) (hdc z) hyz)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (c.symm.continuousAt (hdc y)).comp (d.continuousAt (hd y))
  have hw : Set.range f = c.symm '' ball (c x) r := by
    rw [← hdt, ← d.image_source_eq_target, Set.image_image]
    simp [d, f]
    rfl
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rw [hw]
    have h := c.symm.image_mem_nhds hcx (ball_mem_nhds _ hr)
    rwa [c.left_inv hx] at h
  · rw [hw]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := (hsub hy).2
    rwa [c.left_inv hz']
  · have hdim : 1 < Module.rank ℝ Plane := by
      rw [← Module.finrank_eq_rank]
      simp [Plane]
    have h := (ht.preimage hinj).isConnected_compl_of_one_lt_rank hdim
    have hc := h.image f hf.continuousOn
    rw [Set.image_compl_preimage] at hc
    exact hc

/-- 避开顶点的依据。若补集可分离，两块的闭包覆盖整个曲面。
它们相遇处的穿孔小坐标邻域会被分离，矛盾。 -/
theorem punctured_preconnected [ConnectedSpace X] {T : Set X} (ht : T.Countable) :
    IsPreconnected Tᶜ := by
  have hd : Dense Tᶜ := by
    intro x
    apply mem_closure_iff_nhds.mpr
    intro U hu
    obtain ⟨W, _, hw, ⟨y, hy⟩, _⟩ := connected_patch ht x hu
    exact ⟨y, hw hy.1, hy.2⟩
  apply isPreconnected_closed_iff.mpr
  intro A B ha hb hc hu hv
  have hcover : (Set.univ : Set X) ⊆ closure (Tᶜ ∩ A) ∪ closure (Tᶜ ∩ B) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hc]
    exact fun x _ => hd x
  obtain ⟨x, _, hx, hy⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hcover
    (by rw [univ_inter]; exact hu.mono subset_closure)
    (by rw [univ_inter]; exact hv.mono subset_closure)
  obtain ⟨W, hw, _, hW⟩ := connected_patch ht x (univ_mem : Set.univ ∈ 𝓝 x)
  obtain ⟨z, hz, ht', ha'⟩ := mem_closure_iff_nhds.mp hx _ hw
  obtain ⟨w, hw', hw'', hb'⟩ := mem_closure_iff_nhds.mp hy _ hw
  obtain ⟨u, hu', hu''⟩ := isPreconnected_closed_iff.mp hW.isPreconnected _ _ ha hb
    (fun _ h => hc h.2) ⟨z, ⟨hz, ht'⟩, ha'⟩ ⟨w, ⟨hw', hw''⟩, hb'⟩
  exact ⟨u, hu'.2, hu''⟩

end Punctured

/-! ## 嵌入图与补域

只要求不同边的内点不相交，顶点互异，每条边有内点。
同端点的平行边和自环均允许。顶点总是保留，包括成为孤立点的顶点。
-/

variable {X V E F : Type*} [MetricSpace X]

structure Drawing (X V E : Type*) [MetricSpace X] where
  graph : Multi V E
  pos : V → X
  path : ∀ e, Path (pos (graph.src e)) (pos (graph.dst e))
  inj : Function.Injective pos
  inner : ∀ e, (Set.range (path e) \ Set.range pos).Nonempty
  meet : ∀ e e', e ≠ e' → Set.range (path e) ∩ Set.range (path e') ⊆ Set.range pos

namespace Drawing

variable (D : Drawing X V E)

def interiorEdge (e : E) : Set X := Set.range (D.path e) \ Set.range D.pos

def outside (s : Finset E) : Set X :=
  {x | x ∉ Set.range D.pos ∧ ∀ e ∈ s, x ∉ Set.range (D.path e)}

theorem isOpen_outside [Finite V] [Finite E] (s : Finset E) : IsOpen (D.outside s) := by
  have he : D.outside s =
      (Set.range D.pos ∪ ⋃ e : ↥s, Set.range (D.path e.val))ᶜ := by
    ext x
    simp [outside]
  rw [he]
  exact ((Set.finite_range D.pos).isClosed.union
    (isClosed_iUnion_of_finite fun (e : ↥s) => (isCompact_range (D.path e.val).continuous).isClosed)).isOpen_compl

theorem outside_anti {s t : Finset E} (h : t ⊆ s) : D.outside s ⊆ D.outside t :=
  fun _ hx => ⟨hx.1, fun e he => hx.2 e (h he)⟩

variable [DecidableEq E]

theorem outside_erase (s : Finset E) (e : E) :
    D.outside (s.erase e) = D.outside s ∪ D.interiorEdge e := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ Set.range (D.path e)
    · exact Or.inr ⟨h, hx.1⟩
    left
    refine ⟨hx.1, fun i hi => ?_⟩
    by_cases hie : i = e
    · exact hie ▸ h
    exact hx.2 i (Finset.mem_erase.mpr ⟨hie, hi⟩)
  · rintro (hx | hx)
    · exact D.outside_anti (Finset.erase_subset _ _) hx
    exact ⟨hx.2, fun i hi hmem =>
      hx.2 (D.meet i e (Finset.mem_erase.mp hi).1 ⟨hmem, hx.1⟩)⟩

/-- 补域用其闭包 C 编号。真实区域是 C 与当前图的补集之交。
允许合并后某些标签为空。touch 只约束边内点，顶点处可有任意多面相遇。
不要求面是圆盘，也不要求同一条边两侧是不同面。 -/
structure Regions (s : Finset E) (F : Type*) where
  C : F → Set X
  left : E → F
  right : E → F
  closed : ∀ f, IsClosed (C f)
  covers : ∀ x ∉ Set.range D.pos, ∃ f, x ∈ C f
  unique : ∀ {x}, x ∈ D.outside s → ∀ {f g}, x ∈ C f → x ∈ C g → f = g
  connected : ∀ f, IsPreconnected (C f ∩ D.outside s)
  adherent : ∀ f, C f ⊆ closure (C f ∩ D.outside s)
  touch : ∀ e ∈ s, ∀ x ∈ D.interiorEdge e, ∀ f,
    x ∈ C f ↔ left e = f ∨ right e = f

variable {D} {s : Finset E}

namespace Regions

omit [DecidableEq E] in
/-- 当各边的两侧标签都相同，不同补域的闭包只能在顶点相遇。
删去顶点后曲面连通，故非空补域只剩一个。 -/
theorem outside_preconnected [Finite F] (R : D.Regions s F)
    (hc : IsPreconnected (Set.range D.pos)ᶜ)
    (hone : ∀ e ∈ s, R.left e = R.right e) : IsPreconnected (D.outside s) := by
  classical
  by_cases h : (D.outside s).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha⟩ := R.covers x hx.1
    have hsub : D.outside s ⊆ R.C a := by
      intro y hy
      by_contra hya
      obtain ⟨b, hb⟩ := R.covers y hy.1
      let T := ⋃ f : {i : F // i ≠ a}, R.C f.val
      have hclosed : IsClosed T := isClosed_iUnion_of_finite (fun f => R.closed _)
      have hcov : (Set.range D.pos)ᶜ ⊆ R.C a ∪ T := by
        intro z hz
        obtain ⟨i, hi⟩ := R.covers z hz
        by_cases hia : i = a
        · exact Or.inl (hia ▸ hi)
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hia⟩, hi⟩)
      have hbne : b ≠ a := fun he => hya (he ▸ hb)
      obtain ⟨z, hz, hza, hzt⟩ := isPreconnected_closed_iff.mp hc _ _ (R.closed a)
        hclosed hcov ⟨x, hx.1, ha⟩ ⟨y, hy.1, Set.mem_iUnion.mpr ⟨⟨b, hbne⟩, hb⟩⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzt
      apply i.property
      by_cases hzo : z ∈ D.outside s
      · exact R.unique hzo hi hza
      obtain ⟨e, he, hze⟩ : ∃ e ∈ s, z ∈ Set.range (D.path e) := by
        by_contra! ht
        exact hzo ⟨hz, ht⟩
      have hti := (R.touch e he z ⟨hze, hz⟩ i.val).mp hi
      have hta := (R.touch e he z ⟨hze, hz⟩ a).mp hza
      rw [hone e he, or_self] at hti hta
      exact hti.symm.trans hta
    simpa only [Set.inter_eq_self_of_subset_right hsub] using R.connected a
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

variable [DecidableEq F]

/-- 将 b 的标签并入 a，不重编号，空标签不参与后续合并。 -/
def joinTag (a b i : F) := if i = b then a else i

def joinClosed (C : F → Set X) (a b f : F) :=
  if f = a then C a ∪ C b else if f = b then ∅ else C f

omit [DecidableEq E] [MetricSpace X] in
lemma mem_joinClosed {C : F → Set X} {a b f : F} {x : X} :
    x ∈ joinClosed C a b f ↔ ∃ g, joinTag a b g = f ∧ x ∈ C g := by
  constructor
  · intro hx
    unfold joinClosed at hx
    split_ifs at hx with ha hb
    · subst f
      rcases hx with h | h
      · exact ⟨a, by simp [joinTag], h⟩
      exact ⟨b, by simp [joinTag], h⟩
    · exact False.elim hx
    · exact ⟨f, by simp [joinTag, hb], hx⟩
  · rintro ⟨g, rfl, hx⟩
    by_cases hgb : g = b
    · subst g
      simp [joinTag, joinClosed, hx]
    by_cases hga : g = a
    · subst g
      simp [joinTag, joinClosed, hx]
    simp [joinTag, joinClosed, hgb, hga, hx]

/-- 删去 e 的内点并合并两面。所有面和边仍由原来的有限类型编号。
新面与旧图中两侧面加上 e 的内点完全相同。 -/
def merge (R : D.Regions s F) (e : E) (he : e ∈ s) :
    D.Regions (s.erase e) F := by
  let a := R.left e
  let b := R.right e
  let m := joinTag a b
  let C := joinClosed R.C a b
  have sub : D.outside s ⊆ D.outside (s.erase e) := D.outside_anti (Finset.erase_subset _ _)
  have hfill (i : F) : IsPreconnected (R.C i ∩ D.outside (s.erase e)) :=
    (R.connected i).subset_closure (Set.inter_subset_inter_right _ sub)
      (Set.inter_subset_left.trans (R.adherent i))
  have hsame {x : X} (hx : x ∈ D.interiorEdge e) {i : F} (hi : x ∈ R.C i) :
      m i = a := by
    rcases (R.touch e he x hx i).mp hi with h | h
    · rw [← h]
      simp [m, a, joinTag]
    · rw [← h]
      simp [m, b, joinTag]
  refine ⟨C, m ∘ R.left, m ∘ R.right, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    unfold C joinClosed
    split_ifs
    · exact (R.closed _).union (R.closed _)
    · exact isClosed_empty
    · exact R.closed _
  · intro x hx
    obtain ⟨i, hi⟩ := R.covers x hx
    exact ⟨m i, mem_joinClosed.mpr ⟨i, rfl, hi⟩⟩
  · intro x hx i j hi hj
    obtain ⟨u, hu, hu'⟩ := mem_joinClosed.mp hi
    obtain ⟨v, hv, hv'⟩ := mem_joinClosed.mp hj
    rw [← hu, ← hv]
    rw [D.outside_erase] at hx
    rcases hx with hx | hx
    · exact congrArg m (R.unique hx hu' hv')
    exact (hsame hx hu').trans (hsame hx hv').symm
  · intro i
    unfold C joinClosed
    split_ifs
    · rw [Set.union_inter_distrib_right]
      obtain ⟨x, hx⟩ := D.inner e
      have hxo : x ∈ D.outside (s.erase e) := by
        rw [D.outside_erase]
        exact Or.inr hx
      have hxa : x ∈ R.C a := (R.touch e he x hx _).mpr (Or.inl rfl)
      have hxb : x ∈ R.C b := (R.touch e he x hx _).mpr (Or.inr rfl)
      exact IsPreconnected.union x ⟨hxa, hxo⟩ ⟨hxb, hxo⟩ (hfill a) (hfill b)
    · rw [Set.empty_inter]
      exact isPreconnected_empty
    exact hfill _
  · intro i x hx
    obtain ⟨u, hu, hu'⟩ := mem_joinClosed.mp hx
    have hsub : R.C u ∩ D.outside s ⊆ C i ∩ D.outside (s.erase e) := by
      intro y hy
      exact ⟨mem_joinClosed.mpr ⟨u, hu, hy.1⟩, sub hy.2⟩
    exact closure_mono hsub (R.adherent u hu')
  · intro i hi x hx f
    rw [mem_joinClosed]
    constructor
    · rintro ⟨u, rfl, hu⟩
      rcases (R.touch i (Finset.mem_erase.mp hi).2 x hx _).mp hu with rfl | rfl
      · exact Or.inl rfl
      exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨R.left i, h, (R.touch i (Finset.mem_erase.mp hi).2 x hx _).mpr (Or.inl rfl)⟩
      exact ⟨R.right i, h, (R.touch i (Finset.mem_erase.mp hi).2 x hx _).mpr (Or.inr rfl)⟩

/-! ## 合并补域后仍有零边界 -/

/-- 给每个面一个权，边系数是两侧权之差。同一面出现两次时自动抵消。 -/
def cut (R : D.Regions s F) (φ : F → F₂) (i : E) : F₂ :=
  if i ∈ s then φ (R.left i) - φ (R.right i) else 0

def faceBoundary (R : D.Regions s F) (f : F) :=
  R.cut (fun j => if j = f then 1 else 0)

variable [Fintype E]

/-- 初始几何输入。每个补域在真实曲面中的奇异一链模三角形边界为零。
由于顶点单射，这个条件同时保证每个面边界确为图圈。 -/
def FaceNull (R : D.Regions s F) : Prop :=
  ∀ f, D.graph.pathMap F₂ D.pos D.path (R.faceBoundary f) = 0

theorem boundary_cycle [DecidableEq V] (R : D.Regions s F) (h : R.FaceNull) (f : F) :
    R.faceBoundary f ∈ D.graph.cycles F₂ := by
  apply (D.graph.in_cyclesMod_iff D.pos D.path D.inj _).mp
  rw [h]
  exact Submodule.zero_mem _

theorem cut_null [Fintype F] (R : D.Regions s F) (h : R.FaceNull) (φ : F → F₂) :
    D.graph.pathMap F₂ D.pos D.path (R.cut φ) = 0 := by
  have he : R.cut φ = ∑ f, φ f • R.faceBoundary f := by
    funext i
    by_cases hi : i ∈ s
    · simp [cut, faceBoundary, hi, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
    simp [cut, faceBoundary, hi, Finset.sum_apply]
  rw [he, map_sum]
  exact Finset.sum_eq_zero (fun f _ => by rw [map_smul, h f, smul_zero])

omit [Fintype E] in
/-- 新面权沿合并标签拉回即为旧面权。被删边两侧相等，故系数在旧图上也为零。 -/
theorem cut_merge (R : D.Regions s F) (e : E) (he : e ∈ s) (φ : F → F₂) :
    (R.merge e he).cut φ = R.cut (φ ∘ joinTag (R.left e) (R.right e)) := by
  funext i
  by_cases h : i = e
  · subst i
    simp [cut, he, joinTag]
  simp only [cut, Finset.mem_erase, ne_eq, h, not_false_eq_true, true_and]
  rfl

theorem merge_null [Fintype F] (R : D.Regions s F) (h : R.FaceNull) (e : E) (he : e ∈ s) :
    (R.merge e he).FaceNull := by
  intro f
  rw [faceBoundary, cut_merge]
  exact R.cut_null h _

end Regions

variable [Fintype E] [DecidableEq V]

/-- 用当前保留边表出的模二图圈映满曲面同调。
删边过程中仍使用原边指标，方便直接计算旧面边界。 -/
def Spans (D : Drawing X V E) (s : Finset E) : Prop :=
  ∀ y : H1 F₂ X, ∃ v ∈ D.graph.cyclesOn F₂ s, D.graph.pathMap F₂ D.pos D.path v = y.val

omit [DecidableEq E] in
theorem spans_all (h : Function.Surjective (D.graph.toHomology D.pos D.path D.inj)) :
    D.Spans Finset.univ := by
  intro y
  obtain ⟨v, hv⟩ := h y
  exact ⟨v.val, by rw [D.graph.cyclesOn_univ]; exact v.property, congrArg Subtype.val hv⟩

/-- 单次删边。减去该边系数乘以左面边界，图圈在全部已删边上均不再有系数，
奇异链模边界严格相等。 -/
theorem erase_spans [DecidableEq F] (R : D.Regions s F) (h : R.FaceNull) (hs : D.Spans s)
    (e : E) (he : e ∈ s) (hne : R.left e ≠ R.right e) : D.Spans (s.erase e) := by
  intro y
  obtain ⟨v, hv, hy⟩ := hs y
  let b := R.faceBoundary (R.left e)
  have hbe : b e = 1 := by simp [b, Regions.faceBoundary, Regions.cut, he, Ne.symm hne]
  have hb : b ∈ D.graph.cycles F₂ := R.boundary_cycle h _
  have hnull : D.graph.pathMap F₂ D.pos D.path b = 0 := h _
  refine ⟨v - v e • b, ⟨(D.graph.cycles F₂).sub_mem hv.1
    ((D.graph.cycles F₂).smul_mem _ hb), ?_⟩, ?_⟩
  · intro i hi
    by_cases hie : i = e
    · subst i
      simp [hbe]
    have hi' : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hie, h⟩)
    simp [hv.2 i hi', b, Regions.faceBoundary, Regions.cut, hi']
  · rw [map_sub, map_smul, hnull, smul_zero, sub_zero, hy]

/-- 循环删边，每步保持满射。终止性来自边数严格下降。 -/
theorem remove_until_connected [Fintype F] [DecidableEq F]
    (hc : IsPreconnected (Set.range D.pos)ᶜ)
    (R : D.Regions s F) (h : R.FaceNull) (hs : D.Spans s) :
    ∃ t ⊆ s, D.Spans t ∧ IsPreconnected (D.outside t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hm : ∀ e ∈ s, R.left e = R.right e
    · exact ⟨s, Finset.Subset.rfl, hs, R.outside_preconnected hc hm⟩
    push Not at hm
    obtain ⟨e, he, hne⟩ := hm
    have hs' := erase_spans R h hs e he hne
    obtain ⟨t, ht, hts, htc⟩ := ih (s.erase e) (Finset.erase_ssubset he)
      (R.merge e he) (R.merge_null h e he) hs'
    exact ⟨t, ht.trans (Finset.erase_subset _ _), hts, htc⟩

/-- 用保留边的子类型构造真正的子图，仍包括所有顶点。 -/
def shrink (D : Drawing X V E) (s : Finset E) : Drawing X V (↥s) where
  graph := ⟨fun e => D.graph.src e.val, fun e => D.graph.dst e.val⟩
  pos := D.pos
  path e := D.path e.val
  inj := D.inj
  inner e := D.inner e.val
  meet e e' h := D.meet e.val e'.val (fun he => h (Subtype.ext he))

omit [DecidableEq E] [DecidableEq V] [Fintype E] in
theorem outside_shrink (s : Finset E) :
    (D.shrink s).outside Finset.univ = D.outside s := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, fun i hi => hx.2 ⟨i, hi⟩ (Finset.mem_univ _)⟩
  · intro hx
    exact ⟨hx.1, fun i _ => hx.2 i.val i.property⟩

omit [DecidableEq E] in
private lemma sum_subtype_support {A : Type*} [AddCommGroup A] (f : E → A)
    (hz : ∀ i ∉ s, f i = 0) : ∑ i : ↥s, f i.val = ∑ i, f i := by
  rw [← Finset.sum_subtype s (fun x => Iff.rfl) f]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz i hi)

omit [DecidableEq E] in
theorem Spans.surjective (h : D.Spans s) :
    Function.Surjective ((D.shrink s).graph.toHomology D.pos (D.shrink s).path D.inj) := by
  intro y
  obtain ⟨x, hx, hy⟩ := h y
  have hc : (fun i : ↥s => x i.val) ∈ (D.shrink s).graph.cycles F₂ := by
    apply ((D.shrink s).graph.mem_cycles _).mpr
    intro v
    have h := (D.graph.mem_cycles x).mp hx.1 v
    refine Eq.trans ?_ h
    apply sum_subtype_support (fun i => x i * ((if D.graph.src i = v then 1 else 0) -
      (if D.graph.dst i = v then 1 else 0)))
    intro i hi
    rw [hx.2 i hi, zero_mul]
  refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
  refine Eq.trans ?_ hy
  apply sum_subtype_support (fun i => x i • edge F₂ (D.path i).toContinuousMap)
  intro i hi
  rw [hx.2 i hi, zero_smul]

/-- 只在最初的图上要求面边界为零。输出保留边集合、实际的子图满射与补集连通性。 -/
theorem connected_reduction [Fintype V] [Fintype F] [DecidableEq F]
    [ConnectedSpace X] [ChartedSpace Plane X]
    (R : D.Regions Finset.univ F) (h : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj)) :
    ∃ s : Finset E, IsConnected (D.outside s) ∧
      Function.Surjective ((D.shrink s).graph.toHomology D.pos (D.shrink s).path D.inj) := by
  obtain ⟨t, _, hts, htc⟩ := remove_until_connected
    (punctured_preconnected (Set.finite_range D.pos).countable) R h (spans_all hon)
  have hnon : (D.outside Finset.univ).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨W, _, _, ⟨y, _, hy⟩, _⟩ := connected_patch (Set.finite_range D.pos).countable
      x (univ_mem : Set.univ ∈ 𝓝 x)
    obtain ⟨f, hf⟩ := R.covers y hy
    obtain ⟨w, _, hw⟩ := closure_nonempty_iff.mp ⟨y, R.adherent f hf⟩
    exact ⟨w, hw⟩
  exact ⟨t, ⟨hnon.mono (D.outside_anti (Finset.subset_univ t)), htc⟩, hts.surjective⟩

end Drawing

/-! ## 扰动与细分保持原图的模二满射 -/

namespace Drawing

open unitInterval

variable (D : Drawing X V E) {x y : X}

/-- 用新图的边或反向边逐段给出扰动后的一条旧边。
这里只用到起点和终点以及各段的表示，进入长度估计时再要求分割点单调。 -/
def Subdivides (p : Path x y) : Prop :=
  ∃ (n : ℕ) (t : ℕ → I), t 0 = 0 ∧ t n = 1 ∧
    ∀ i < n, ∃ e,
      (p.subpath (t i) (t (i + 1))).toContinuousMap = (D.path e).toContinuousMap ∨
      (p.subpath (t i) (t (i + 1))).toContinuousMap = (D.path e).symm.toContinuousMap

variable [Fintype E]

theorem edge_mem_range (e : E) :
    edge F₂ (D.path e).toContinuousMap ∈ LinearMap.range (D.graph.pathMap F₂ D.pos D.path) := by
  classical
  refine ⟨Pi.single e 1, ?_⟩
  rw [pathMap_apply, Finset.sum_eq_single e]
  · simp
  · intro i _ hie
    simp [Pi.single_eq_of_ne hie]
  simp

variable {D}

/-- 按任意有限分段的加法公式，整条扰动后的边落在新边张成的链子模中。 -/
theorem Subdivides.in_range {p : Path x y} (h : D.Subdivides p) :
    edge F₂ p.toContinuousMap ∈ LinearMap.range (D.graph.pathMap F₂ D.pos D.path) := by
  obtain ⟨n, t, h₀, h₁, hs⟩ := h
  let K := LinearMap.range (D.graph.pathMap F₂ D.pos D.path)
  have hm (m : ℕ) (hle : m ≤ n) :
      edge F₂ (p.subpath (t 0) (t m)).toContinuousMap ∈ K := by
    induction m with
    | zero =>
      rw [Path.subpath_self]
      change edge F₂ (ContinuousMap.const I (p (t 0))) ∈ K
      rw [constant_edge]
      exact K.zero_mem
    | succ i ih =>
      rw [← split_path F₂ p _ (t i)]
      apply K.add_mem (ih (by omega))
      obtain ⟨e, he | he⟩ := hs i hle
      · rw [he]
        exact D.edge_mem_range e
      rw [he, reverse]
      exact K.neg_mem (D.edge_mem_range e)
  have h := hm n le_rfl
  rw [h₀, h₁, Path.subpath_zero_one] at h
  exact h

/-- 将一条边的扰动同伦分成两个奇异三角形。首尾的顶点轨迹不要求相同。 -/
theorem moving_edge {x' y' : X} (p : Path x y) (q : Path x' y') (a : Path x x')
    (b : Path y y') (H : C(I × I, X)) (hp : ∀ t, H (0, t) = p t)
    (hq : ∀ t, H (1, t) = q t) (ha : ∀ t, H (t, 0) = a t) (hb : ∀ t, H (t, 1) = b t) :
    edge F₂ p.toContinuousMap =
      edge F₂ q.toContinuousMap + (edge F₂ a.toContinuousMap - edge F₂ b.toContinuousMap) := by
  let U : C(Triangle, X) := ⟨fun z => H z.val, by fun_prop⟩
  let W : C(Triangle, X) := ⟨fun z => H (z.val.2, z.val.1), by fun_prop⟩
  have hup : U.comp front = p.toContinuousMap := ContinuousMap.ext hp
  have hub : U.comp back = b.toContinuousMap := ContinuousMap.ext hb
  have hwa : W.comp front = a.toContinuousMap := ContinuousMap.ext ha
  have hwq : W.comp back = q.toContinuousMap := ContinuousMap.ext hq
  have he := (triangle F₂ U).trans (triangle F₂ W).symm
  rw [hup, hub, hwa, hwq] at he
  apply add_right_cancel (b := edge F₂ b.toContinuousMap)
  rw [he]
  abel

/-- 顶点轨迹修正项在任意图圈上依关联方程完全抵消。 -/
theorem cycle_telescopes {A : Type*} [AddCommGroup A] [Module F₂ A]
    [Fintype V] [DecidableEq V] (G : Multi V E) (z : G.cycles F₂) (φ : V → A) :
    ∑ i, z.val i • (φ (G.src i) - φ (G.dst i)) = 0 := by
  have hterm (i : E) : z.val i • (φ (G.src i) - φ (G.dst i)) =
      ∑ v, (z.val i * ((if G.src i = v then 1 else 0) -
        (if G.dst i = v then 1 else 0))) • φ v := by
    simp [mul_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  rw [← Finset.sum_smul, (G.mem_cycles _).mp z.property v, zero_smul]

/-- 旧图边逐条作同伦扰动，顶点一起移动。若扰动后的边由新图逐段表示，
则旧图的模二同调满射传递给新图。旧边的自交与多重经过均不影响结论。 -/
theorem subdivision_onto [DecidableEq V]
    {V₀ E₀ : Type*} [Fintype E₀] [Fintype V₀] [DecidableEq V₀]
    (G : Multi V₀ E₀) (z w : V₀ → X) (hz : Function.Injective z)
    (p : ∀ e, Path (z (G.src e)) (z (G.dst e)))
    (q : ∀ e, Path (w (G.src e)) (w (G.dst e)))
    (η : ∀ v, Path (z v) (w v)) (H : E₀ → C(I × I, X))
    (hp : ∀ e t, H e (0, t) = p e t) (hq : ∀ e t, H e (1, t) = q e t)
    (ha : ∀ e t, H e (t, 0) = η (G.src e) t) (hb : ∀ e t, H e (t, 1) = η (G.dst e) t)
    (hs : ∀ e, D.Subdivides (q e))
    (hon : Function.Surjective (G.toHomology z p hz)) :
    Function.Surjective (D.graph.toHomology D.pos D.path D.inj) := by
  intro y
  obtain ⟨u, hu⟩ := hon y
  have hclass : G.pathMap F₂ z p u.val = y.val := congrArg Subtype.val hu
  have he (e : E₀) := moving_edge (p e) (q e) (η _) (η _) (H e)
    (hp e) (hq e) (ha e) (hb e)
  have hr : y.val ∈ LinearMap.range (D.graph.pathMap F₂ D.pos D.path) := by
    rw [← hclass, pathMap_apply]
    simp_rw [he, smul_add]
    rw [Finset.sum_add_distrib, cycle_telescopes G u
      (fun v => edge F₂ (η v).toContinuousMap), add_zero]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hs i).in_range)
  obtain ⟨v, hv⟩ := hr
  have hv' : v ∈ D.graph.cycles F₂ := by
    apply (D.graph.in_cyclesMod_iff D.pos D.path D.inj _).mp
    rw [hv]
    exact y.property
  exact ⟨⟨v, hv'⟩, Subtype.ext hv⟩

end Drawing

/-! ## 细分的长度预算 -/

namespace Drawing

open unitInterval

variable {U : Type*} (D : Drawing X V E) {a b : U → X}

/-- 一族路径的有限单调分割。每段是新图的一条边或其反向，每条新边至少
出现一次，允许重复使用同一条新边。 -/
structure Pieces (q : ∀ i, Path (a i) (b i)) where
  n : U → ℕ
  t : U → ℕ → I
  start : ∀ i, t i 0 = 0
  stop : ∀ i, t i (n i) = 1
  mono : ∀ i j, j < n i → t i j ≤ t i (j + 1)
  tag : (Σ i, Fin (n i)) → E
  covers : Function.Surjective tag
  segment : ∀ i (j : Fin (n i)),
    ((q i).subpath (t i j) (t i (j.val + 1))).toContinuousMap =
      (D.path (tag ⟨i, j⟩)).toContinuousMap ∨
    ((q i).subpath (t i j) (t i (j.val + 1))).toContinuousMap =
      (D.path (tag ⟨i, j⟩)).symm.toContinuousMap

/-- 有内点的边必有正长度，即使这条边是自环。 -/
theorem length_pos (e : E) : 0 < (D.path e).length := by
  obtain ⟨_, ⟨t, rfl⟩, hx⟩ := D.inner e
  have hne : D.path e 0 ≠ D.path e t :=
    fun he => hx ⟨D.graph.src e, (D.path e).source.symm.trans he⟩
  exact (edist_pos.mpr hne).trans_le (on_path_edist _ _ _)

variable {D} {q : ∀ i, Path (a i) (b i)}

theorem Pieces.subdivides (P : D.Pieces q) (i : U) : D.Subdivides (q i) :=
  ⟨P.n i, P.t i, P.start i, P.stop i, fun j hj =>
    ⟨P.tag ⟨i, ⟨j, hj⟩⟩, P.segment i ⟨j, hj⟩⟩⟩

private theorem same_length {u v x y : X} {p : Path u v} {r : Path x y}
    (h : p.toContinuousMap = r.toContinuousMap) : p.length = r.length := by
  rw [Path.length_eq_eVariationOn, Path.length_eq_eVariationOn]
  exact congrArg (fun f : C(I, X) => eVariationOn f Set.univ) h

theorem Pieces.sum_one (P : D.Pieces q) (i : U) :
    ∑ j : Fin (P.n i), (D.path (P.tag ⟨i, j⟩)).length = (q i).length := by
  let ℓ : ℕ → ℝ≥0∞ := fun j => ((q i).subpath (P.t i j) (P.t i (j + 1))).length
  have he (j : Fin (P.n i)) : (D.path (P.tag ⟨i, j⟩)).length = ℓ j.val := by
    rcases P.segment i j with h | h
    · exact (same_length h).symm
    exact (Path.length_symm _).symm.trans (same_length h).symm
  have hs (m : ℕ) (hm : m ≤ P.n i) :
      ∑ j ∈ Finset.range m, ℓ j = ((q i).subpath 0 (P.t i m)).length := by
    induction m with
    | zero => rw [P.start, Path.subpath_self, Path.length_refl, Finset.sum_range_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      exact subpath_add _ (show (0 : I) ≤ P.t i j from (P.t i j).property.1) (P.mono i j hm)
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range ℓ, hs (P.n i) le_rfl, P.stop, Path.subpath_zero_one]
  rfl

/-- 细分图的总边长不超过原路径总长。若一条新边出现多次，右侧按重数计。 -/
theorem Pieces.sum_le [Fintype E] [Fintype U] (P : D.Pieces q) :
    ∑ e, (D.path e).length ≤ ∑ i, (q i).length := by
  classical
  have h := Finset.sum_image_le_of_nonneg (g := P.tag) (s := Finset.univ)
    (f := fun e => (D.path e).length) (fun _ _ => zero_le)
  rw [Finset.image_univ_of_surjective P.covers, Fintype.sum_sigma] at h
  simpa only [P.sum_one] using h

end Drawing

/-! ## 直接用补集的连通分支给出初始面 -/

namespace Drawing

variable {D : Drawing X V E} {s : Finset E}

section Components

variable [Finite V] [Finite E] [ChartedSpace Plane X]

/-- 实际补域是开集。它的闭包与图补集相交，恰好还原本补域。 -/
theorem closure_component (D : Drawing X V E) (s : Finset E) (a : X) :
    closure (connectedComponentIn (D.outside s) a) ∩ D.outside s =
      connectedComponentIn (D.outside s) a := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  refine Set.Subset.antisymm ?_ (Set.subset_inter subset_closure (connectedComponentIn_subset _ _))
  rintro x ⟨hx, hxo⟩
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _
    (connectedComponentIn_mem_nhds ((D.isOpen_outside s).mem_nhds hxo))
  rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hxo

/-- 输入补集连通分支的标号及其两侧关联，就能构造删边所需的全部面数据。
不要求构造平面多边形，不限制每个分支的边界分量数。 -/
def Regions.ofComponents (D : Drawing X V E) (s : Finset E) (a : F → X) (l r : E → F)
    (partition : ∀ x ∈ D.outside s, ∃! f, x ∈ connectedComponentIn (D.outside s) (a f))
    (sides : ∀ e ∈ s, ∀ x ∈ D.interiorEdge e, ∀ f,
      x ∈ closure (connectedComponentIn (D.outside s) (a f)) ↔ l e = f ∨ r e = f) :
    D.Regions s F where
  C f := closure (connectedComponentIn (D.outside s) (a f))
  left := l
  right := r
  closed _ := isClosed_closure
  covers x hx := by
    by_cases hxo : x ∈ D.outside s
    · obtain ⟨f, hf, _⟩ := partition x hxo
      exact ⟨f, subset_closure hf⟩
    obtain ⟨e, he, hxe⟩ : ∃ e ∈ s, x ∈ Set.range (D.path e) := by
      by_contra! hn
      exact hxo ⟨hx, hn⟩
    exact ⟨l e, (sides _ he _ ⟨hxe, hx⟩ _).mpr (Or.inl rfl)⟩
  unique {x} hx {f g} hf hg := by
    apply (partition x hx).unique
    · rw [← D.closure_component s (a f)]
      exact ⟨hf, hx⟩
    rw [← D.closure_component s (a g)]
    exact ⟨hg, hx⟩
  connected f := by
    rw [D.closure_component]
    exact isPreconnected_connectedComponentIn
  adherent f := by
    rw [D.closure_component]
  touch := sides

end Components

/-- 若把各个面三角剖分，逐条奇异边给出的模二出现次数相符，即得初始零边界。
输入只需三角形的有穷清单与系数核对，不要求面可缩。 -/
theorem Regions.null_of_triangles [Fintype E] [DecidableEq E] [DecidableEq F]
    (R : D.Regions s F) (T : F → ℕ) (τ : ∀ f, Fin (T f) → C(Triangle, X))
    (counts : ∀ f σ, (∑ e, R.faceBoundary f e • generator F₂ (D.path e).toContinuousMap) σ =
      (∑ i, face F₂ (τ f i)) σ) : R.FaceNull := by
  intro f
  have h : ∑ e, R.faceBoundary f e • generator F₂ (D.path e).toContinuousMap =
      ∑ i, face F₂ (τ f i) := Finsupp.ext (counts f)
  have hsum : (∑ i, face F₂ (τ f i)) ∈ boundaries F₂ X :=
    Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨τ f i, rfl⟩)
  rw [← h] at hsum
  have hq : (boundaries F₂ X).mkQ
      (∑ e, R.faceBoundary f e • generator F₂ (D.path e).toContinuousMap) = 0 :=
    Submodule.Quotient.mk_eq_zero _ |>.mpr hsum
  rw [map_sum] at hq
  simp only [map_smul] at hq
  exact hq

end Drawing

/-! ## 系数比较

用起点到每个点的固定连接弧闭合奇异边。闭合后的三角形三边仍满足同一加法
关系，因此整坐标逐项约化可下降到任意交换环系数的一维同调。此处不假设
整同调秩等于模二维数，也不假设已有一组短的整同调基。
-/

section Coefficients

open unitInterval Represent

variable {b : X} (c : ∀ z : X, Path b z) (R : Type*) [CommRing R]

private def closeEdge (f : C(I, X)) : H1 R X := loopClass R (anchored c (asArc f))

private theorem closeEdge_val (f : C(I, X)) :
    (closeEdge c R f).val =
      edge R (c (f 0)).toContinuousMap + edge R f - edge R (c (f 1)).toContinuousMap :=
  anchored_edge R c (asArc f)

private theorem closeEdge_loop {x : X} (p : Path x x) :
    closeEdge c R p.toContinuousMap = loopClass R p := by
  apply Subtype.ext
  rw [closeEdge_val]
  change edge R (c (p 0)).toContinuousMap + edge R p.toContinuousMap -
    edge R (c (p 1)).toContinuousMap = edge R p.toContinuousMap
  rw [p.source, p.target]
  abel

private theorem closeEdge_triangle (triang : C(Triangle, X)) :
    closeEdge c R (triang.comp front) + closeEdge c R (triang.comp back) = closeEdge c R (triang.comp diag) := by
  apply Subtype.ext
  rw [Submodule.coe_add, closeEdge_val, closeEdge_val, closeEdge_val, ← triangle R triang]
  let f := fun x => edge R (c x).toContinuousMap
  change f (triang (front 0)) + edge R (triang.comp front) - f (triang (front 1)) +
    (f (triang (front 1)) + edge R (triang.comp back) - f (triang (back 1))) =
    f (triang (front 0)) + (edge R (triang.comp front) + edge R (triang.comp back)) -
      f (triang (back 1))
  abel

private theorem descend {A : Type*} [AddCommGroup A] [Module R A] (f : C(I, X) → A)
    (h : ∀ triang : C(Triangle, X), f (triang.comp front) + f (triang.comp back) = f (triang.comp diag)) :
    ∃ T : ChainsMod R X →ₗ[R] A, ∀ p, T (edge R p) = f p := by
  let L := Finsupp.linearCombination R f
  have he (p : C(I, X)) : L (generator R p) = f p := by
    unfold L
    rw [generator, Finsupp.linearCombination_single, one_smul]
  have hle : boundaries R X ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨triang, rfl⟩
    change L (face R triang) = 0
    rw [face, map_sub, map_add, he, he, he, h, sub_self]
  exact ⟨(boundaries R X).liftQ L hle, he⟩

include c in
/-- 闭路类张成一维同调，不要求选择的路径可求长。 -/
theorem loops_span (S : Submodule R (H1 R X)) (h : ∀ p : Path b b, loopClass R p ∈ S) :
    ⊤ ≤ S := by
  obtain ⟨T, ht⟩ := descend R (closeEdge c R) (closeEdge_triangle c R)
  have hT (u : Edges R X) : T ((boundaries R X).mkQ u) ∈ S ∧
      (T ((boundaries R X).mkQ u)).val = closeChain R c u := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, Submodule.coe_add, hu.2, hv.2]
      exact ⟨S.add_mem hu.1 hv.1, trivial⟩
    | single f a =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
      change a • T (edge R f) ∈ S ∧ (a • T (edge R f)).val = a • closeChain R c (generator R f)
      rw [ht, Submodule.coe_smul_of_tower, closeEdge_val, closeChain_generator]
      exact ⟨S.smul_mem a (h _), rfl⟩
  intro z _
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp z.property
  have hx : T ((boundaries R X).mkQ u) = z :=
    Subtype.ext ((hT u).2.trans ((closeChain_cycle c hu).trans he))
  exact hx ▸ (hT u).1

include c in
/-- 一维系数比较。对任意路径连通度量空间给定一族连接弧即可。
若整数同调有一组基，则换到任意交换环后，同一族类仍是一组基。 -/
theorem change_coefficients {ι : Type*} (B : Module.Basis ι ℤ (H1 ℤ X)) :
    ∃ T : H1 ℤ X →ₗ[ℤ] H1 R X,
      (∀ x : X, ∀ p : Path x x, T (loopClass ℤ p) = loopClass R p) ∧
      ∃ C : Module.Basis ι R (H1 R X), ∀ i, C i = T (B i) := by
  classical
  obtain ⟨W, hw⟩ := descend ℤ (closeEdge c R) (closeEdge_triangle c R)
  let T := W.comp (cyclesMod ℤ X).subtype
  have ht (x : X) (p : Path x x) : T (loopClass ℤ p) = loopClass R p :=
    (hw p.toContinuousMap).trans (closeEdge_loop c R p)
  let g : H1 ℤ X →+ (ι → R) :=
    { toFun := fun x i => (B.repr x i : R)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  obtain ⟨U, hu⟩ := descend R (fun f => g (closeEdge c ℤ f))
    (fun t => by rw [← map_add, closeEdge_triangle])
  let S := U.comp (cyclesMod R X).subtype
  have hs (x : X) (p : Path x x) : S (loopClass R p) = g (loopClass ℤ p) :=
    (hu p.toContinuousMap).trans (congrArg g (closeEdge_loop c ℤ p))
  let K := (S.restrictScalars ℤ).comp T - g.toIntLinearMap
  have hk : ⊤ ≤ LinearMap.ker K := by
    apply loops_span c ℤ
    intro p
    rw [LinearMap.mem_ker]
    change S (T (loopClass ℤ p)) - g (loopClass ℤ p) = 0
    rw [ht, hs, sub_self]
  have hst (x : H1 ℤ X) : S (T x) = g x :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hk (Submodule.mem_top (x := x))))
  have hind : LinearIndependent R (fun i => T (B i)) := by
    apply LinearIndependent.of_comp S
    have heq : S ∘ (fun i => T (B i)) = fun i => Pi.single i (1 : R) := by
      ext i j
      rw [Function.comp_apply, hst]
      change (B.repr (B i) j : R) = _
      rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
      by_cases h : i = j <;> simp [h, Ne.symm]
    rw [heq]
    exact Pi.linearIndependent_single_one ι R
  have hspan : ⊤ ≤ Submodule.span R (Set.range (fun i => T (B i))) := by
    apply loops_span c R
    intro p
    let D := Submodule.span R (Set.range (fun i => T (B i)))
    have hall (z : ι →₀ ℤ) : T (Finsupp.linearCombination ℤ B z) ∈ D := by
      induction z using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]; exact D.zero_mem
      | add u v hu hv => rw [map_add, map_add]; exact D.add_mem hu hv
      | single i a =>
        rw [Finsupp.linearCombination_single, map_smul]
        exact (Int.cast_smul_eq_zsmul R a (T (B i))) ▸
          (D.smul_mem (a : R) (Submodule.subset_span ⟨i, rfl⟩))
    rw [← ht b p]
    have he := hall (B.repr (loopClass ℤ p))
    rw [B.linearCombination_repr] at he
    exact he
  exact ⟨T, ht, Module.Basis.mk hind hspan, fun i => Module.Basis.mk_apply _ _ i⟩

end Coefficients

/-- 在连通曲面上，只需知道整同调是自由模。
模二有限生成给出整基的有限性及确切秩，不需要外加秩相等的条件。 -/
theorem free_basis_at_modTwoRank [ConnectedSpace X] [ChartedSpace Plane X]
    [Module.Free ℤ (H1 ℤ X)] [Module.Finite F₂ (H1 F₂ X)] :
    Nonempty (Module.Basis (Fin (modTwoRank X)) ℤ (H1 ℤ X)) := by
  classical
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  have hpath := isOpen_univ.isConnected_iff_isPathConnected.mp
    (isConnected_univ (α := X))
  obtain ⟨b⟩ := (inferInstance : Nonempty X)
  let c : ∀ x : X, Path b x := fun x => (hpath.joinedIn b (mem_univ _) x (mem_univ _)).somePath
  let B := Module.Free.chooseBasis ℤ (H1 ℤ X)
  obtain ⟨_, _, C, _⟩ := change_coefficients c F₂ B
  let : Finite (Module.Free.ChooseBasisIndex ℤ (H1 ℤ X)) := Module.Finite.finite_basis C
  let : Fintype (Module.Free.ChooseBasisIndex ℤ (H1 ℤ X)) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (H1 ℤ X)) = modTwoRank X :=
    (Module.finrank_eq_card_basis C).symm
  exact ⟨B.reindex (Fintype.equivFinOfCardEq hcard)⟩

/-! ## 三角对偶推出整基 -/

theorem free_rank_eq_modTwoRank [ConnectedSpace X] [ChartedSpace Plane X]
    [Module.Free ℤ (H1 ℤ X)] [Module.Finite F₂ (H1 F₂ X)] :
    finrank ℤ (H1 ℤ X) = modTwoRank X := by
  obtain ⟨B⟩ := free_basis_at_modTwoRank (X := X)
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- hq 只需给出秩下界，来自模二满射。有向交数的单位上三角阵给出整系数
分裂单射，因此秩相等，且图圈在整格中的指数也等于一。 -/
theorem basis_of_triangular_duals {M : Type*} [AddCommGroup M]
    {q r : ℕ} (B : Module.Basis (Fin q) ℤ M) (hq : q ≤ r)
    (ω : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (u v : Fin r → M)
    (diag : ∀ i, ω (u i) (v i) = 1)
    (tri : ∀ i j, i < j → ω (u j) (v i) = 0) :
    r = q ∧ ∃ C : Module.Basis (Fin r) ℤ M, ∀ i, C i = u i := by
  let A : Matrix (Fin r) (Fin q) ℤ := Matrix.of fun i => B.equivFun (u i)
  let D : Matrix (Fin q) (Fin r) ℤ := Matrix.of fun i j => ω (B i) (v j)
  have hpair (i j : Fin r) : (A * D) i j = ω (u i) (v j) := by
    rw [Matrix.mul_apply]
    calc
      _ = ω (∑ k, B.repr (u i) k • B k) (v j) := by
        rw [map_sum, LinearMap.sum_apply]
        simp [A, D, Module.Basis.equivFun_apply]
      _ = _ := congrArg (fun u => ω u (v j)) (B.sum_repr (u i))
  have htri : (A * D).IsUpperTriangular := by
    intro i j hji
    rw [hpair]
    exact tri j i hji
  have hunit : IsUnit (A * D) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri]
    simp [hpair, diag]
  obtain ⟨W, hw⟩ := isUnit_iff_exists_inv.mp hunit
  have hsplit : A * (D * W) = 1 := by rw [← Matrix.mul_assoc, hw]
  have hsurj : Function.Surjective (D * W).vecMul :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.mpr ⟨A, hsplit⟩
  have hle := card_le_of_surjective ℤ (D * W).vecMulLinear hsurj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  have hr := le_antisymm hle hq
  subst r
  refine ⟨rfl, Lattice.basis_of_coordinates B u ?_⟩
  exact Lattice.basis_of_unit A ((Matrix.isUnit_iff_isUnit_det A).mpr
    (Matrix.isUnit_det_of_right_inverse hsplit))

/-- 对角为一的三角横截配对还给出后续拼接所需的 J 块可逆性。
将横截闭路在已取得的整基中展开，三角阵即为 J 右乘整矩阵。 -/
theorem intersection_unit_of_duals {M : Type*} [AddCommGroup M] {q : ℕ}
    (B : Module.Basis (Fin q) ℤ M) (ω : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (v : Fin q → M)
    (diag : ∀ i, ω (B i) (v i) = 1)
    (tri : ∀ i j, i < j → ω (B j) (v i) = 0) :
    IsUnit (Lattice.intersections ω B).det := by
  let A : Matrix (Fin q) (Fin q) ℤ := Matrix.of fun i j => B.repr (v j) i
  have he (i j : Fin q) : (Lattice.intersections ω B * A) i j = ω (B i) (v j) := by
    rw [Matrix.mul_apply]
    calc
      _ = ω (B i) (∑ k, B.repr (v j) k • B k) := by
        rw [map_sum]
        simp [A, Lattice.intersections, mul_comm]
      _ = _ := congrArg (ω (B i)) (B.sum_repr (v j))
  have ht : (Lattice.intersections ω B * A).IsUpperTriangular := by
    intro i j h
    rw [he]
    exact tri j i h
  have hu : IsUnit (Lattice.intersections ω B * A).det := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [he, diag]
  rw [Matrix.det_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

namespace Drawing

variable (D : Drawing X V E) [Fintype E] [DecidableEq V] [DecidableEq E]
    (ω : H1 ℤ X →ₗ[ℤ] H1 ℤ X →ₗ[ℤ] ℤ)

/-- 对有符号单圈逐圈检查横截数。这里只使用单圈的交数公式，不要求对偶类
张成同调，也不要求预先指定图的基或假设其像线性无关。 -/
def Crosses (e : E) (δ : H1 ℤ X) : Prop :=
  ∀ z : E → ℤ, z ∈ D.graph.cyclesZ →
    D.graph.SimpleCycle (intEdges z) →
    (∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) →
    ∀ (v : V) (γ : Path (D.pos v) (D.pos v)),
      edge ℤ γ.toContinuousMap = D.graph.pathMap ℤ D.pos D.path z →
      ω (loopClass ℤ γ) δ = z e

/-- 几何输入。每条边预取一小段定向横截弧，两端在原图外。
只要回程避开当前子图，与该子图一条有符号单圈的交数就等于通过该边的系数。
这里未假设回程存在，下面从合并面所得的连通性构造回程。 -/
def LocalCrossings : Prop :=
  ∀ e : E, ∃ a b : X, a ∈ D.outside Finset.univ ∧ b ∈ D.outside Finset.univ ∧
    ∃ τ : Path a b, ∀ (s : Finset E) (he : e ∈ s) (ρ : Path b a),
      (∀ t, ρ t ∈ D.outside s) →
      (D.shrink s).Crosses ω ⟨e, he⟩ (loopClass ℤ (τ.trans ρ))

variable {D ω}

omit [DecidableEq E] in
/-- 在图的补集中连接横截弧端点，得到实际横截闭路。 -/
theorem close_crossings [Finite V] [ChartedSpace Plane X] (h : D.LocalCrossings ω)
    {s : Finset E} (hc : IsPreconnected (D.outside s)) :
    ∀ i : ↥s, ∃ x : X, ∃ δ : Path x x, (D.shrink s).Crosses ω i (loopClass ℤ δ) := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  intro i
  obtain ⟨a, b, ha, hb, τ, ht⟩ := h i.val
  have hs := D.outside_anti (Finset.subset_univ s)
  have hp := (D.isOpen_outside s).isConnected_iff_isPathConnected.mp ⟨⟨a, hs ha⟩, hc⟩
  obtain ⟨ρ, hρ⟩ := hp.joinedIn b (hs hb) a (hs ha)
  exact ⟨a, τ.trans ρ, ht s i.property ρ hρ⟩

/-- 整数与模二同时有效的实际图圈、同调同构与长度界。
intMap_eq 要求给出的整模同构就是由实际路径形成的奇异链映射。 -/
structure IntegralResult (D : Drawing X V E) (ω : H1 ℤ X →ₗ[ℤ] H1 ℤ X →ₗ[ℤ] ℤ)
    (q : ℕ) (T : ℝ) where
  rank : D.graph.rank = q
  intMap : D.graph.cyclesZ ≃ₗ[ℤ] H1 ℤ X
  intMap_eq : ∀ z, (intMap z).val = D.graph.pathMap ℤ D.pos D.path z.val
  modBij : Function.Bijective (D.graph.toHomology D.pos D.path D.inj)
  vertex : Fin q → V
  loops : ∀ i, Path (D.pos (vertex i)) (D.pos (vertex i))
  intBasis : Module.Basis (Fin q) ℤ (H1 ℤ X)
  intLoop : ∀ i, intBasis i = loopClass ℤ (loops i)
  unimodular : IsUnit (Lattice.intersections ω intBasis).det
  modBasis : Module.Basis (Fin q) F₂ (H1 F₂ X)
  modLoop : ∀ i, modBasis i = loopClass F₂ (loops i)
  length : ∑ i, (loops i).length ≤ ENNReal.ofReal T

omit [DecidableEq E] in
/-- 可直接传给第 6 节拼接步骤的厚核交矩阵条件。 -/
theorem IntegralResult.unimodular_loops {q : ℕ} {T : ℝ} (C : D.IntegralResult ω q T) :
    IsUnit (Lattice.intersections ω (fun i => loopClass ℤ (C.loops i))).det := by
  rw [← show (fun i => C.intBasis i) = (fun i => loopClass ℤ (C.loops i)) from
    funext C.intLoop]
  exact C.unimodular

variable [Fintype V]

/-- 图引理先在图本身取三角标记的一组短整数圈基。每一条都由实际闭路实现。
对标记边作横截配对，得到行列式为一的矩阵。因而无需以任意模二基充当整基。 -/
theorem integral_of_duals {q : ℕ} (hq : modTwoRank X = q) (hq0 : 0 < q)
    (B : Module.Basis (Fin q) ℤ (H1 ℤ X))
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hd : ∀ e, ∃ x : X, ∃ δ : Path x x, D.Crosses ω e (loopClass ℤ δ))
    (d : E → ℝ) (hpos : ∀ i, 0 < d i)
    (hlen : ∀ i, (D.path i).length ≤ ENNReal.ofReal (d i)) :
    Nonempty (D.IntegralResult ω q (2 * logFactor q * ∑ e, d e)) := by
  have hle := LinearMap.finrank_le_finrank_of_surjective hon
  rw [D.graph.finrank_cycles] at hle
  change modTwoRank X ≤ D.graph.rank at hle
  rw [hq] at hle
  have hp := D.graph.weighted_cycle_basis d (fun _ => 1) hpos (fun _ => zero_le_one)
    (by rw [D.graph.integer_rank]; exact hq0.trans_le hle)
  rw [D.graph.integer_rank] at hp
  obtain ⟨P, m, _, hs, hu, hdiag, htri, hcost⟩ := hp
  simp only [mul_one] at hcost
  have each (i : Fin D.graph.rank) :
      ∃ v : V, ∃ γ : Path (D.pos v) (D.pos v),
        γ.length = (∑ e ∈ intEdges (P i), (D.path e).length) ∧
        ∀ (R : Type) [CommRing R], edge R γ.toContinuousMap =
          D.graph.pathMap R D.pos D.path (fun e => ((P i).val e : R)) := by
    obtain ⟨v, _, γ, hγ⟩ := D.graph.realize_signed D.pos D.path _ (P i).property (hs i) (hu i)
    exact ⟨v, γ, hγ⟩
  choose v γ hγ he using each
  choose x δ hδ using hd
  have hpair (i j : Fin D.graph.rank) :
      ω (loopClass ℤ (γ i)) (loopClass ℤ (δ (m j))) = (P i).val (m j) := by
    apply hδ (m j) _ (P i).property (hs i) (hu i) (v i) (γ i)
    simpa only [Int.cast_id] using he i ℤ
  obtain ⟨hr, C, hC⟩ := basis_of_triangular_duals B hle ω
    (fun i => loopClass ℤ (γ i)) (fun i => loopClass ℤ (δ (m i)))
    (fun i => (hpair i i).trans (hdiag i))
    (fun i j hij => (hpair j i).trans (htri i j hij))
  have hdim : finrank F₂ (D.graph.cycles F₂) = finrank F₂ (H1 F₂ X) :=
    (D.graph.finrank_cycles F₂).trans (hr.trans hq.symm)
  let : Module.Finite F₂ (H1 F₂ X) := Module.Finite.of_surjective _ hon
  have hbij : Function.Bijective (D.graph.toHomology D.pos D.path D.inj) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hon, hon⟩
  obtain ⟨Q, hQ⟩ := D.graph.reduce_basis F₂ P m hdiag htri
  let A := P.equiv C (Equiv.refl _)
  have hmap : (cyclesMod ℤ X).subtype.comp A.toLinearMap =
      (D.graph.pathMap ℤ D.pos D.path).comp D.graph.cyclesZ.subtype := by
    apply P.ext
    intro i
    change (A (P i)).val = D.graph.pathMap ℤ D.pos D.path (P i).val
    rw [show A (P i) = C i from P.equiv_apply i C (Equiv.refl _), hC]
    change edge ℤ (γ i).toContinuousMap = _
    simpa only [Int.cast_id] using he i ℤ
  have hunit : IsUnit (Lattice.intersections ω C).det := by
    apply intersection_unit_of_duals C ω (fun i => loopClass ℤ (δ (m i)))
    · intro i
      rw [hC, hpair, hdiag]
    · intro i j hij
      rw [hC, hpair, htri i j hij]
  rw [← hr]
  refine ⟨⟨rfl, A, (fun z => DFunLike.congr_fun hmap z), hbij, v, γ, C, hC, hunit,
    Q.map (LinearEquiv.ofBijective _ hbij), ?_, ?_⟩⟩
  · intro i
    rw [Module.Basis.map_apply, hQ]
    exact Subtype.ext (he i F₂).symm
  · apply le_trans _ (ENNReal.ofReal_le_ofReal hcost)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun e _ => (hpos e).le)]
    apply Finset.sum_le_sum
    intro i _
    rw [hγ, ENNReal.ofReal_sum_of_nonneg (fun e _ => (hpos e).le)]
    exact Finset.sum_le_sum fun e _ => hlen e

/-- 允许将已经证明的长度上界放宽。 -/
def IntegralResult.weaken {q : ℕ} {S T : ℝ} (C : D.IntegralResult ω q S) (h : S ≤ T) :
    D.IntegralResult ω q T where
  rank := C.rank
  intMap := C.intMap
  intMap_eq := C.intMap_eq
  modBij := C.modBij
  vertex := C.vertex
  loops := C.loops
  intBasis := C.intBasis
  intLoop := C.intLoop
  unimodular := C.unimodular
  modBasis := C.modBasis
  modLoop := C.modLoop
  length := C.length.trans (ENNReal.ofReal_le_ofReal h)

variable [ConnectedSpace X] [ChartedSpace Plane X] [Fintype F] [DecidableEq F]

/-- 第 6 节厚核的整系数结论。只需初始图上的面边界和满射，以及曲面整同调
自由秩与局部交数输入。删边不会增加总长，故仍使用原图总边长作上界。 -/
theorem integral_core {q : ℕ} (hq : modTwoRank X = q) (hq0 : 0 < q)
    (B : Module.Basis (Fin q) ℤ (H1 ℤ X))
    (R : D.Regions Finset.univ F) (h : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hcross : D.LocalCrossings ω) (d : E → ℝ) (hpos : ∀ i, 0 < d i)
    (hlen : ∀ i, (D.path i).length ≤ ENNReal.ofReal (d i)) :
    ∃ s : Finset E, IsConnected (D.outside s) ∧
      Nonempty ((D.shrink s).IntegralResult ω q (2 * L q * ∑ e, d e)) := by
  obtain ⟨s, hc, hs⟩ := connected_reduction R h hon
  have hdual := close_crossings hcross hc.isPreconnected
  obtain ⟨A⟩ := integral_of_duals hq hq0 B hs hdual
    (fun e => d e.val) (fun e => hpos e.val) (fun e => hlen e.val)
  have hsum : ∑ e : ↥s, d e.val ≤ ∑ e, d e := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) d]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (hpos i).le)
  exact ⟨s, hc, ⟨A.weaken (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (by norm_num) (L_pos hq0).le))⟩⟩

/-- 原稿中总长小于 (32B+q)/2 的厚核图给出 (32B+q)L(q) 的整基上界。 -/
theorem integral_core_bound {q : ℕ} (hq : modTwoRank X = q) (hq0 : 0 < q)
    (B : Module.Basis (Fin q) ℤ (H1 ℤ X))
    (R : D.Regions Finset.univ F) (h : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hcross : D.LocalCrossings ω) (d : E → ℝ) (hpos : ∀ i, 0 < d i)
    (hlen : ∀ i, (D.path i).length ≤ ENNReal.ofReal (d i))
    {A : ℝ} (hbudget : ∑ e, d e ≤ (32 * A + q) / 2) :
    ∃ s : Finset E, IsConnected (D.outside s) ∧
      Nonempty ((D.shrink s).IntegralResult ω q ((32 * A + q) * L q)) := by
  obtain ⟨s, hc, ⟨C⟩⟩ := integral_core hq hq0 B R h hon hcross d hpos hlen
  refine ⟨s, hc, ⟨C.weaken ?_⟩⟩
  nlinarith only [mul_le_mul_of_nonneg_left hbudget (L_pos hq0).le]

/-- 直接接受原路径的扩展实数总长，不另假设每条新边有一个正实数预算。 -/
theorem integral_core_length {q : ℕ} (hq : modTwoRank X = q) (hq0 : 0 < q)
    (B : Module.Basis (Fin q) ℤ (H1 ℤ X))
    (R : D.Regions Finset.univ F) (h : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hcross : D.LocalCrossings ω) {A : ℝ} (ha : 0 ≤ A)
    (hbudget : ∑ e, (D.path e).length ≤ ENNReal.ofReal ((32 * A + q) / 2)) :
    ∃ s : Finset E, IsConnected (D.outside s) ∧
      Nonempty ((D.shrink s).IntegralResult ω q ((32 * A + q) * L q)) := by
  have hn := ENNReal.sum_ne_top.mp (hbudget.trans_lt ENNReal.ofReal_lt_top).ne
  have hf (e : E) := hn e (Finset.mem_univ _)
  apply integral_core_bound hq hq0 B R h hon hcross (fun i => (D.path i).length.toReal)
    (fun i => ENNReal.toReal_pos (D.length_pos i).ne' (hf i))
    (fun i => (ENNReal.ofReal_toReal (hf i)).symm.le)
  rw [← ENNReal.toReal_sum hn]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbudget

open unitInterval in
/-- 对应论文第 6 节厚核段落的合并接口。初始满射及长度预算都在细分前给出。
扰动只用逐边同伦方形，分割只用参数值与新边标号，继而在新图上删边。
所需曲面拓扑输入列在文件头。 -/
theorem core_from_perturbation [Module.Free ℤ (H1 ℤ X)]
    {q : ℕ} (hq : modTwoRank X = q) (hq0 : 0 < q)
    {V₀ E₀ : Type*} [Fintype E₀] [Fintype V₀] [DecidableEq V₀]
    (G : Multi V₀ E₀) (z w : V₀ → X) (hz : Function.Injective z)
    (p : ∀ e, Path (z (G.src e)) (z (G.dst e)))
    (p' : ∀ e, Path (w (G.src e)) (w (G.dst e)))
    (η : ∀ v, Path (z v) (w v)) (H : E₀ → C(I × I, X))
    (hp : ∀ e t, H e (0, t) = p e t) (hp' : ∀ e t, H e (1, t) = p' e t)
    (ha : ∀ e t, H e (t, 0) = η (G.src e) t) (hb : ∀ e t, H e (t, 1) = η (G.dst e) t)
    (P : D.Pieces p') (hon : Function.Surjective (G.toHomology z p hz))
    (R : D.Regions Finset.univ F) (h : R.FaceNull)
    (hcross : D.LocalCrossings ω) {A : ℝ} (hA : 0 ≤ A)
    (hbudget : ∑ e, (p' e).length ≤ ENNReal.ofReal ((32 * A + q) / 2)) :
    ∃ s : Finset E, IsConnected (D.outside s) ∧
      Nonempty ((D.shrink s).IntegralResult ω q ((32 * A + q) * L q)) := by
  have hnew := subdivision_onto G z w hz p p' η H hp hp' ha hb P.subdivides hon
  let : Module.Finite F₂ (H1 F₂ X) := Module.Finite.of_surjective _ hnew
  obtain ⟨B⟩ := free_basis_at_modTwoRank (X := X)
  subst q
  exact integral_core_length rfl hq0 B R h hnew hcross hA (P.sum_le.trans hbudget)

end Drawing

namespace Drawing

variable {D : Drawing X V E} [Fintype E] [DecidableEq V] [DecidableEq E]
  {ω : H1 ℤ X →ₗ[ℤ] H1 ℤ X →ₗ[ℤ] ℤ}
  [Fintype V] [ConnectedSpace X] [ChartedSpace Plane X] [Fintype F] [DecidableEq F]

/-- 不预设整同调的秩，也不预设整基。由有限图的模二满射及曲面整同调
自由性得到标准秩，再代入厚核结论。 -/
theorem integral_core_free [Module.Free ℤ (H1 ℤ X)] (hq : 0 < modTwoRank X)
    (R : D.Regions Finset.univ F) (h : R.FaceNull)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hcross : D.LocalCrossings ω) {A : ℝ} (ha : 0 ≤ A)
    (hbudget : ∑ e, (D.path e).length ≤ ENNReal.ofReal ((32 * A + modTwoRank X) / 2)) :
    ∃ s : Finset E, IsConnected (D.outside s) ∧
      Nonempty ((D.shrink s).IntegralResult ω (modTwoRank X) ((32 * A + modTwoRank X) *
        L (modTwoRank X))) := by
  let : Module.Finite F₂ (H1 F₂ X) := Module.Finite.of_surjective _ hon
  obtain ⟨B⟩ := free_basis_at_modTwoRank (X := X)
  exact integral_core_length rfl hq B R h hon hcross ha hbudget

end Drawing

end BKP.CoreIntegral
