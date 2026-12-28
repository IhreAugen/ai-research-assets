module

public import BKP.CoareaBoundaryPoles

/-!
# 由实际极点小圈识别穿孔域边界

每一个极点只需一条简单源圆，其内部是与其他极点分开的带角区域，
投影按给定参数映到局部小圈。无需给所有树边选择协调的孔或剖分。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Singular
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Contour

local notation "J" => 𝓘(ℝ, Plane)

variable {M S ι : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MetricSpace S] {ρ : M → S} {U : Set M} {p : ι → M}

/-- 单个极点的一个实际邻域和按参数投影的边界。 -/
structure Probe (p : ι → M) (i : ι) (ρ : M → S) (c : RingLoop S) where
  U : Set M
  tame : Tame U
  contains : Encloses p U {i}
  ring : RingLoop M
  simple : InjOn ring.2 (Iio 1)
  covers : frontier U = range ring.2
  maps : ∀ s, ρ (ring.2 s) = c.2 s

namespace Probe

variable {i : ι} {c : RingLoop S} (P : Probe p i ρ c)

def reference : Reference p i where
  U := P.U
  tame := P.tame
  contains := P.contains
  family := {
    Idx := Unit
    enum := inferInstance
    p := fun _ ↦ P.ring
    simple := fun _ ↦ P.simple
    separate := fun a b h ↦ (h (Subsingleton.elim a b)).elim
    cover := by rw [P.covers,iUnion_const] }

theorem value (h : ContinuousOn ρ (range p)ᶜ) : P.reference.value h = cls c := by
  let ha := h.mono (P.contains.away P.tame.opened)
  change ∑ i : Unit, cls (P.reference.family.mapped ha i) = _
  rw [Fintype.sum_unique]
  apply Subtype.ext
  change edge 𝔽 (P.reference.family.mapped ha ()).2.toContinuousMap =
    edge 𝔽 c.2.toContinuousMap
  exact congrArg (edge 𝔽) (ContinuousMap.ext P.maps)

end Probe

variable [IsManifold J ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [ChartedSpace Plane S]

/-- 和的指标只涉及真正在域内的极点。 -/
theorem total_probes [Fintype ι] {c : ι → RingLoop S}
    (P : ∀ i, Probe p i ρ (c i)) (h : ContinuousOn ρ (range p)ᶜ)
    (H : Tame U) (A : Family (frontier U)) (he : frontier U ⊆ (range p)ᶜ) :
    A.total (h.mono he) = ∑ i, if p i ∈ U then cls (c i) else 0 := by
  let s := Finset.univ.filter (fun i ↦ p i ∈ U)
  have hs : Encloses p U s := by
    constructor
    · exact fun i hi ↦ (Finset.mem_filter.mp hi).2
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
      by_contra hn
      exact he (a := p i) (by rw [H.opened.frontier_eq]; exact ⟨hi,hn⟩) (mem_range_self i)
  rw [total_poles (fun i ↦ (P i).reference) h H A hs,← Finset.sum_filter]
  exact Finset.sum_congr rfl (fun i _ ↦ (P i).value h)

variable {k l : ℕ} {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}

abbrev Poles (k l : ℕ) := Fin k ⊕ Fin k ⊕ Fin l

def points (u v : Fin k → M) (w : Fin l → M) : Poles k l → M :=
  Sum.elim u (Sum.elim v w)

def images (D : PoleImages α ζ) : Poles k l → RingLoop S :=
  Sum.elim D.plus (Sum.elim D.minus D.one)

omit [MetricSpace M] [IsManifold J ∞ M] [ChartedSpace Plane M] [CompactSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [ChartedSpace Plane S] in
theorem sum_selected (f : Fin k → M) (U : Set M) (a : Fin k → RingLoop S) :
    (∑ i, if f i ∈ U then cls (a i) else 0) = ∑ i : Hit U f, cls (a i) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ f i ∈ U)
    (fun i ↦ if f i ∈ U then cls (a i) else 0)]
  have hz : (∑ i : {i : Fin k // f i ∉ U}, if f i ∈ U then cls (a i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right i.property
  rw [hz,add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.property


/-- 三类极点的边界总类等式，还未利用单绕、双绕关系。 -/
theorem rims_sum (D : PoleImages α ζ) {u v : Fin k → M} {w : Fin l → M}
    (P : ∀ i, Probe (points u v w) i ρ (images D i))
    (h : ContinuousOn ρ (range (points u v w))ᶜ) (H : Tame U)
    (A : Family (frontier U)) (he : frontier U ⊆ (range (points u v w))ᶜ) :
    ∑ i, cls (D.rims U u v w (A.mapped (h.mono he)) i) = 0 := by
  have ht := total_probes P h H A he
  simp only [Poles,Fintype.sum_sum_type,points,images,Sum.elim_inl,Sum.elim_inr] at ht
  erw [sum_selected u U D.plus,sum_selected v U D.minus,sum_selected w U D.one] at ht
  simp only [Fintype.sum_sum_type,PoleImages.rims,Sum.elim_inl,Sum.elim_inr]
  rw [← ht]
  exact twice_zero _

def familyOfCircles (B : Circles U) : Family (frontier U) where
  Idx := Fin B.count
  enum := inferInstance
  p := B.loop
  simple := B.simple
  separate := B.separate
  cover := B.exact_union

variable [MeasurableSpace M] {m : ℕ} {T : Terminals M m} {ν : Measure M}
  {W : ℝ} {F : Finset M} {Z : Construction T ν W F}

/-- 所有树边共用同一张极点表和同一批极点小圈。 -/
theorem tree_rims_sum (G : Geometry Z) (D : PoleImages α ζ) (p n : Fin k → Fin m)
    (w : Fin l → M) (h : ContinuousOn ρ (F : Set M)ᶜ)
    (ht : range (points (T.p ∘ p) (T.p ∘ n) w) = (F : Set M))
    (P : ∀ i, Probe (points (T.p ∘ p) (T.p ∘ n) w) i ρ (images D i))
    (e : Branch Z.a T.J) :
    ∑ i, cls (D.rims (Z.domain (depth e) (below e))
      (T.p ∘ p) (T.p ∘ n) w (G.image h e) i) = 0 := by
  have hr : ContinuousOn ρ (range (points (T.p ∘ p) (T.p ∘ n) w))ᶜ := by rwa [ht]
  have he : frontier (Z.domain (depth e) (below e)) ⊆
      (range (points (T.p ∘ p) (T.p ∘ n) w))ᶜ := by
    rw [ht]
    exact fun _ hx hF ↦ Z.avoids_forbidden (depth_le e) (below_mem e)
      (Finset.mem_union_left _ hF) hx
  exact rims_sum D P hr (tame_of_piecewise (G.piecewise e)) (familyOfCircles (G.circles e)) he

end BKP.Coarea.Contour
