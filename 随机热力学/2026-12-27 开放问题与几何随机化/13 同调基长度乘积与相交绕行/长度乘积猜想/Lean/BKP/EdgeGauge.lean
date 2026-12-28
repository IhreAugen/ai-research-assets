module
public import BKP.IntersectionSeam
public import BKP.IntersectionGraph

/-!
# 图上只在一条指定边跳变的模二局部势

删边后，图的一链独立地映入曲面的一链模边界。先延拓一条边的坐标泛函，
再沿每条边取原函数，指定边的后半段另加一。这样在顶点处各条边的值都为零。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Singular BKP.Intersection BKP.CoreIntegral BKP.Segments BKP.Graph
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.EdgeDual

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000

variable {M V E : Type*} [MetricSpace M]
  (D : Drawing M V E) (e : E) (s : I)

theorem extension [Fintype E] [ChartedSpace Plane M] [CompactSpace M]
    (hd : Injective (D.graph.pathMap F₂ D.pos D.path)) :
    ∃ A : Potential M M F₂,
      ∀ i, A.integral (D.path i).toContinuousMap = if i = e then 1 else 0 := by
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨T,hT⟩ := (D.graph.pathMap F₂ D.pos D.path).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hd)
  let F : ChainsMod F₂ M →ₗ[F₂] F₂ := (LinearMap.proj e).comp T
  let P := Germ.atlas F
  let A := potential_of_atlas P
  have he {a b : M} (p : Path a b) : (A.onChains - F) (edge F₂ p.toContinuousMap) = 0 := by
    rw [← sub_zero (0 : F₂)]
    refine Germ.path_local _ (fun _ => 0) ?_ p
    intro x
    refine ⟨P.U x,(P.isOpen x).mem_nhds (P.center x),?_⟩
    intro u v q hq
    rw [LinearMap.sub_apply,A.eval_edge,P.inc x q hq,Potential.integral,
      A.inc_chart _ isPreconnected_univ (i := x) (fun t _ => hq t) (mem_univ _) (mem_univ _)]
    change P.val x (q 1) - P.val x (q 0) - (P.val x v - P.val x u) = _
    rw [q.target,q.source,sub_self,sub_self]
  refine ⟨A, fun i => ?_⟩
  have hh := he (D.path i)
  rw [LinearMap.sub_apply,A.eval_edge,sub_eq_zero] at hh
  rw [hh]
  have hp : D.graph.pathMap F₂ D.pos D.path (Pi.single i 1) =
      edge F₂ (D.path i).toContinuousMap := by
    rw [Multi.pathMap_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [← hp]
  change ((T.comp (D.graph.pathMap F₂ D.pos D.path)) (Pi.single i 1)) e = _
  rw [hT]
  simp [Pi.single_apply,eq_comm]

variable (A : Potential M M F₂)

/-- 边上取首点为零的原函数，越过记号点时再减一。 -/
def along (i : E) (t : I) : F₂ :=
  A.inc (D.path i).toContinuousMap 0 t - if i = e ∧ s < t then 1 else 0

lemma ends
    (hs : s ∈ Ioo (0:I) 1)
    (hA : ∀ i, A.integral (D.path i).toContinuousMap = if i = e then 1 else 0)
    (i : E) (t : I) (ht : t = 0 ∨ t = 1) : along D e s A i t = 0 := by
  rcases ht with rfl|rfl
  · simp [along,Potential.inc]
  · unfold along
    rw [show A.inc _ 0 1 = _ from hA i]
    simp [hs.2]

theorem vertex (hr : Geometric.Regular D)
    (hs : s ∈ Ioo (0:I) 1)
    (hA : ∀ i, A.integral (D.path i).toContinuousMap = if i = e then 1 else 0)
    (i : E) (t : I) (ht : D.path i t ∈ range D.pos) : along D e s A i t = 0 := by
  apply ends D e s A hs hA i
  by_contra! h
  exact hr.avoid i t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h.1),
    lt_of_le_of_ne (unitInterval.le_one t) h.2⟩ ht

theorem trace_exists (hr : Geometric.Regular D)
    (hs : s ∈ Ioo (0:I) 1)
    (hA : ∀ i, A.integral (D.path i).toContinuousMap = if i = e then 1 else 0) :
    ∃ g : M → F₂, ∀ i t, g (D.path i t) = along D e s A i t := by
  let R (x : M) := ∃ i t, D.path i t = x
  let g (x : M) : F₂ :=
    if h : R x then along D e s A h.choose h.choose_spec.choose else 0
  refine ⟨g,fun i t => ?_⟩
  have h : R (D.path i t) := ⟨i,t,rfl⟩
  unfold g
  rw [dite_eq_left h]
  suffices ∀ j u, D.path j u = D.path i t → along D e s A j u = along D e s A i t from
    this _ _ h.choose_spec.choose_spec
  intro j u he
  by_cases hji : j = i
  · subst j
    rw [hr.inj i he]
  have hm := D.meet j i hji ⟨⟨u,he⟩,mem_range_self t⟩
  rw [vertex D e s A hr hs hA i t hm,vertex D e s A hr hs hA j u (he.symm ▸ hm)]

/-- 图边的几何并集。这里孤立顶点不影响路径读数。 -/
def support : Set M := ⋃ i, range (D.path i)

theorem support_compact [Finite E] : IsCompact (support D) :=
  isCompact_iUnion (fun i => isCompact_range (D.path i).continuous)

theorem on_edges [Finite E] {x : M} {P : M → Prop}
    (h : ∀ i t, D.path i t = x → ∀ᶠ u in 𝓝 t, P (D.path i u)) :
    ∀ᶠ y in 𝓝 x, y ∈ support D → P y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, ∀ u, D.path i u = y → P y := by
    rw [eventually_all]
    intro i
    let C := (interior {t | P (D.path i t)})ᶜ
    have hc := (show IsClosed C from isOpen_interior.isClosed_compl).isCompact.image (D.path i).continuous
    have hn : x ∈ (D.path i '' C)ᶜ := by
      rintro ⟨u,hu,hx⟩
      exact hu (mem_interior_iff_mem_nhds.mpr (h i u hx))
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy u hu
    rw [← hu]
    exact (interior_subset (s := {t | P (D.path i t)})) (not_not.mp (show ¬ u ∉ interior {t | P (D.path i t)} from
      fun h' => hy ⟨u,h',hu⟩))
  filter_upwards [he] with y hy hm
  obtain ⟨i,u,hu⟩ := mem_iUnion.mp hm
  exact hy i u hu

lemma mark_unique (hr : Geometric.Regular D) (hs : s ∈ Ioo (0:I) 1)
    {i : E} {t : I} (h : D.path i t = D.path e s) : i = e ∧ t = s := by
  have hi : i = e := by
    by_contra h'
    exact hr.avoid e s hs (D.meet i e h' ⟨⟨t,h⟩,mem_range_self s⟩)
  subst i
  exact ⟨rfl,hr.inj e h⟩

/-- 顶点处也局部常值。记号点处在指定标架内从负号变为正号。 -/
structure Gauge (D : Drawing M V E) (e : E) (s : I) where
  P : Potential M M F₂
  a : M
  chart : D.path e s ∈ P.U a
  away : ∀ x ∈ support D, x ≠ D.path e s → ∀ i, x ∈ P.U i →
    ∀ᶠ y in 𝓝 x, y ∈ support D → P.value i y = P.value i x
  near : ∀ᶠ t in 𝓝 s, P.value a (D.path e t) = if s < t then 0 else 1

theorem gauge_exists [Fintype E] [ChartedSpace Plane M] [CompactSpace M]
    (hr : Geometric.Regular D) (hs : s ∈ Ioo (0:I) 1)
    (hd : Injective (D.graph.pathMap F₂ D.pos D.path)) :
    Nonempty (Gauge D e s) := by
  obtain ⟨Q,hQ⟩ := extension D e hd
  obtain ⟨g,hg⟩ := trace_exists D e s Q hr hs hQ
  obtain ⟨a,ha⟩ := Q.cover (D.path e s)
  let k := Q.value a (D.path e s) - g (D.path e s) - 1
  let P := Q.shift (fun x => g x + k)
  refine ⟨⟨P,a,ha,?_,?_⟩⟩
  · intro x _ hne b hb
    apply on_edges D
    intro i t ht
    subst x
    have he : ∀ᶠ u in 𝓝 t, (i = e ∧ s < u) ↔ (i = e ∧ s < t) := by
      by_cases hi : i = e
      · subst i
        rcases lt_or_gt_of_ne (show t ≠ s from fun h => hne (h ▸ rfl)) with hl|hl
        · filter_upwards [gt_mem_nhds hl] with u hu
          simp [not_lt_of_ge hl.le,not_lt_of_ge (le_of_lt hu)]
        filter_upwards [lt_mem_nhds hl] with u hu
        simp [hl,show s < u from hu]
      simp [hi]
    filter_upwards [he,Q.primitive_fits (D.path i).toContinuousMap t b hb] with u hu hw
    change Q.value b (D.path i u) - (g (D.path i u) + k) =
      Q.value b (D.path i t) - (g (D.path i t) + k)
    rw [hg,hg]
    simp only [along,hu,Potential.inc]
    linear_combination -hw
  filter_upwards [Q.primitive_fits (D.path e).toContinuousMap s a ha] with u hu
  change Q.value a (D.path e u) - (g (D.path e u) + k) = _
  unfold k
  rw [hg,hg]
  simp only [along,Potential.inc,lt_self_iff_false,and_false,ite_false,true_and]
  split
  · have hh : (2:F₂) = 0 := by decide
    linear_combination -hu + hh
  linear_combination -hu

end BKP.EdgeDual
