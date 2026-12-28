module

public import BKP.ActualSeam
public import BKP.IntersectionPair

/-!
# 任意有限不交光滑单圈族的切开判据

补集连通当且仅当模二同调类独立。正向在各圈上任选一点用横弧和避开所有圈的回程构造对偶闭路。逆向用每圈至多一个跳跃和秩等号。无需长度阈值或定向。
-/

@[expose] public noncomputable section

namespace BKP.Genus

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped NNReal Real
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


open Module
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] (A : Finset (Seam.Loop M))

section Local

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] in
/-- 先删去其余所有缝，所选的整圈仍留在开集内。 -/
lemma other_open (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier)
    (c : Seam.Loop M) (hc : c ∈ A) :
    Seam.carrier c ⊆ Seam.space (A.erase c) := by
  intro x hx h
  obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp h
  obtain ⟨hne,hd'⟩ := Finset.mem_erase.mp hd
  exact disjoint_left.mp (ha hc hd' hne.symm) hx hxd

/-- 一次只需拉直一条缝，在其余缝的开补集内限制原图。 -/
theorem flat_union (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier) :
    LocallyFlat (Seam.removed A) := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
  let W := Seam.space (A.erase c)
  obtain ⟨e,he,he'⟩ := Seam.flat c x hx
  refine ⟨e.restrOpen W (Seam.space_open _),⟨he,other_open A ha c hc hx⟩,?_⟩
  intro y hy
  change y ∈ Seam.removed A ↔ (e y).2 = 0
  rw [← he' y hy.1]
  refine ⟨?_,fun h => mem_iUnion₂.mpr ⟨c,hc,h⟩⟩
  intro h
  obtain ⟨d,hd,hdy⟩ := mem_iUnion₂.mp h
  by_cases heq : d = c
  · exact heq ▸ hdy
  exact False.elim (hy.2 (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨heq,hd⟩,hdy⟩))

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] in
lemma space_erase (c : Seam.Loop M) (hc : c ∈ A) :
    Seam.space (A.erase c) \ Seam.carrier c = Seam.space A := by
  ext x
  constructor
  · rintro ⟨hy,hn⟩ h
    obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp h
    by_cases he : d = c
    · exact hn (he ▸ hx)
    exact hy (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨he,hd⟩,hx⟩)
  intro h
  refine ⟨?_,fun hx => h (mem_iUnion₂.mpr ⟨c,hc,hx⟩)⟩
  intro hy
  obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp hy
  exact h (mem_iUnion₂.mpr ⟨d,(Finset.mem_erase.mp hd).2,hx⟩)

end Local

variable [CompactSpace M] [ConnectedSpace M]

/-- 若补集连通，在指定缝的任一点作横弧，沿整个开补集中的路径返回。
所得闭路只在一个参数时刻遇到这条缝，与所有其余缝都不相交。 -/
theorem dual_at (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier)
    (hc : ConnectedSpace ↥(Seam.space A)) (c : ↥A) (x : ↥(Seam.carrier c.val)) :
    ∃ (a : M) (p : Path a a),
      (∀ t, p t ∈ Seam.space (A.erase c.val)) ∧
      Seam.carrier c.val ∩ range p = {x.val} ∧
      (∀ t : I, p t ∈ Seam.carrier c.val ↔ (t:ℝ) = 1/4) ∧
      ∀ d : ↥A, surfaceForm M (Seam.cls d.val) (loopClass F₂ p) = if d = c then 1 else 0 := by
  let _ := ChartedSpace.locallyPathConnectedSpace Plane M
  have hw := (Seam.space_open (A.erase c.val)).mem_nhds
    (other_open A ha c.val c.property x.property)
  have hp : IsPathConnected (Seam.space (A.erase c.val) \ Seam.carrier c.val) := by
    rw [space_erase A c.val c.property]
    exact (Seam.space_open A).isConnected_iff_isPathConnected.mp
      (isConnected_iff_connectedSpace.mpr hc)
  obtain ⟨a,p,hp',h₁,h₂,h₃⟩ := (Seam.flat c.val).dual_in
    (isCompact_range c.val.path.continuous).isClosed x hw hp
  refine ⟨a,p,hp',h₁,h₂,?_⟩
  intro d
  rw [surfaceForm_seam d.val (Seam.markers d.val)]
  split
  · rename_i he
    subst d
    exact h₃
  rename_i he
  apply (Seam.markers d.val).disjoint_zero
  intro t ht
  exact hp' t (mem_iUnion₂.mpr ⟨d.val,
    Finset.mem_erase.mpr ⟨fun h => he (Subtype.ext h),d.property⟩,ht⟩)

/-- 把任意模二关系与上述闭路配对，逐项读出该关系的系数。 -/
theorem independent_of_connected (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier)
    (hc : ConnectedSpace ↥(Seam.space A)) : LinearIndepOn F₂ Seam.cls (A : Set (Seam.Loop M)) := by
  change LinearIndependent F₂ (fun c : ↥A => Seam.cls c.val)
  apply Fintype.linearIndependent_iff.mpr
  intro r hr i
  obtain ⟨a,p,_,_,_,hp⟩ := dual_at A ha hc i ⟨_,mem_range_self (f := i.val.path) 0⟩
  let L := (surfaceForm M).flip (loopClass F₂ p)
  have h := congrArg L hr
  rw [map_sum,map_zero] at h
  simp only [map_smul,smul_eq_mul] at h
  have eval (d : ↥A) : L (Seam.cls d.val) = if d = i then 1 else 0 := hp d
  simpa [eval] using h

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [ConnectedSpace M] in
theorem span_dim (hi : LinearIndepOn F₂ Seam.cls (A : Set (Seam.Loop M))) :
    finrank F₂ (Seam.span A) = A.card := by
  have h : LinearIndependent F₂ (fun i : ↥A => Seam.cls i.val) := hi
  unfold Seam.span
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card h).trans (Fintype.card_coe A)

/-- 一般的余维上界及等号蕴涵道路连通。此处既不需要短性，也不需要独立性。 -/
theorem codim (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier) :
    modTwoRank M ≤ finrank F₂ (Seam.interiorImage A) + A.card ∧
    (finrank F₂ (Seam.interiorImage A) + A.card = modTwoRank M →
      IsPathConnected (Seam.space A)) := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  let D := fun i : ↥A => Seam.carrier i.val
  have hd (i : ↥A) : IsConnected (D i) := isConnected_range i.val.path.continuous
  have ht : Seam.removed A = ⋃ i, D i := by simp [Seam.removed,D,iUnion_subtype]
  have hcl : IsClosed (Seam.removed A) := isOpen_compl_iff.mp (Seam.space_open A)
  have hr := Germ.codim_bound hcl ((flat_union A ha).sides hcl) D hd ht
  have hcon := Germ.connected_of_full hcl ((flat_union A ha).sides hcl) D hd ht
  rw [Fintype.card_coe] at hr hcon
  exact ⟨hr,hcon⟩

/-- 补集内闭路的同调像恰为所有切缝类共同的正交补。 -/
theorem image_eq (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier)
    (hi : LinearIndepOn F₂ Seam.cls (A : Set (Seam.Loop M))) :
    Seam.interiorImage A = (surfaceForm M).orthogonal (Seam.span A) := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  refine Submodule.eq_of_le_of_finrank_le (Seam.avoids_surface A).le ?_
  rw [LinearMap.BilinForm.finrank_orthogonal surfaceForm_nondegenerate,span_dim A hi]
  exact Nat.sub_le_iff_le_add.mpr (codim A ha).1

theorem rank_eq (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier)
    (hi : LinearIndepOn F₂ Seam.cls (A : Set (Seam.Loop M))) :
    finrank F₂ (Seam.interiorImage A) + A.card = modTwoRank M := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  rw [image_eq A ha hi,LinearMap.BilinForm.finrank_orthogonal surfaceForm_nondegenerate,
    span_dim A hi]
  have h : LinearIndependent F₂ (fun i : ↥A => Seam.cls i.val) := hi
  apply Nat.sub_add_cancel
  simpa only [Fintype.card_coe] using h.fintype_card_le_finrank

/-- 任意有限两两不交光滑单圈组的切开判据，允许空族与单侧缝。 -/
theorem independent_iff_connected (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier) :
    LinearIndepOn F₂ Seam.cls (A : Set (Seam.Loop M)) ↔ ConnectedSpace ↥(Seam.space A) := by
  refine ⟨fun hi => ?_,independent_of_connected A ha⟩
  exact isConnected_iff_connectedSpace.mp
    (((codim A ha).2 (rank_eq A ha hi)).isConnected)

end BKP.Genus
