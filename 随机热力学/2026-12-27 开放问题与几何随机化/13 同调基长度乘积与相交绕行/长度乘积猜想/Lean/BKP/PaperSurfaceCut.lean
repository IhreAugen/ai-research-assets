module

public import BKP.CapApplied
public import BKP.PaperSurfaceContacts
public import BKP.TubeMetric
public import BKP.CoareaPolarBudget

/-!
# 展开稿引理 13 和附录 A 的切开面

把切开面 N 实现为封帽面的闭子集 bottom。其内部恰为删去缝的开集 U，
在 N 内就能将整个 N 同伦地推入 U。余维上界与等号时的连通性不假设缝独立。
-/

@[expose] public noncomputable section

namespace BKP.PaperSurface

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

open Tube Module
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] {A : Finset (Seam.Loop M)}

/-- 附录 A 的第一次秩损失。假设仅为有限族的像两两不交。 -/
theorem first_loss [CompactSpace M] [ConnectedSpace M]
    (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier) :
    modTwoRank M ≤ finrank F₂ (Seam.interiorImage A) + A.card ∧
    (finrank F₂ (Seam.interiorImage A) + A.card = modTwoRank M →
      IsPathConnected (Seam.space A)) := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  let D := fun i : ↥A => Seam.carrier i.val
  have hc (i) : IsClosed (D i) := (isCompact_range i.val.path.continuous).isClosed
  have hp (i j : ↥A) (h : i ≠ j) : Disjoint (D i) (D j) :=
    ha i.property j.property (fun he => h (Subtype.ext he))
  have hf := Contact.Straight.iUnion hc hp (fun i => straight_loop i.val)
  have ht : Seam.removed A = ⋃ i, D i := by simp [Seam.removed,D,iUnion_subtype]
  have hd (i : ↥A) : IsConnected (D i) := isConnected_range i.val.path.continuous
  have hflat : LocallyFlat (Seam.removed A) := by
    rw [ht]
    intro x hx
    obtain ⟨C,he,hc'⟩ := hf x hx
    refine ⟨C.e.symm,he,?_⟩
    intro y hy
    have h := hc' _ (C.e.map_target hy)
    rwa [C.e.right_inv hy] at h
  have hcl : IsClosed (Seam.removed A) := isOpen_compl_iff.mp (Seam.space_open A)
  have hr := Germ.codim_bound hcl (hflat.sides hcl) D hd ht
  have hcon := Germ.connected_of_full hcl (hflat.sides hcl) D hd ht
  rw [Fintype.card_coe] at hr hcon
  exact ⟨hr,hcon⟩

variable (S : System A)

/-- U → N，像是切开面的全部内点。 -/
def embed : C(↥(Seam.space A), ↥S.bottom) :=
  ⟨fun x => ⟨S.put x,S.put_bottom x⟩,S.put.continuous.subtype_mk _⟩

/-- N → S，边界两侧在原曲面上重合。 -/
def reglue : C(↥S.bottom,M) := ⟨fun x => S.project x.val,
  S.project_cont.comp_continuous continuous_subtypeVal (fun x => x.property)⟩

/-- N → Y，切开面是封帽面的闭子空间。 -/
def cap : C(↥S.bottom,S.Capped) := ⟨Subtype.val, continuous_subtypeVal⟩

lemma cap_embed : (cap S).comp (embed S) = S.put := rfl
lemma reglue_embed : (reglue S).comp (embed S) = Seam.into (Seam.space A) := rfl

theorem interior_eq : interior S.bottom = range S.put := by
  apply Subset.antisymm
  · intro x hx
    cases x with
    | base u => exact ⟨u,rfl⟩
    | disk a p =>
      have hc : System.Capped.disk a p ∈ closure (S.hat a) := by
        rw [S.hat_closure]
        exact ⟨p.val,p.property,S.attach_disk a p.val p.property⟩
      obtain ⟨z,hz,ha⟩ := mem_closure_iff.mp hc _ isOpen_interior hx
      exact (interior_subset hz (mem_iUnion.mpr ⟨a,ha⟩)).elim
  exact interior_maximal (range_subset_iff.mpr S.put_bottom) S.put_open.isOpen_range

theorem closure_eq : closure (range S.put) = S.bottom := by
  refine Subset.antisymm (closure_minimal (range_subset_iff.mpr S.put_bottom) S.bottom_closed) ?_
  intro x hx
  have hm : ContinuousAt (fun u : ℝ => S.move u x) 0 :=
    (S.move_cont hx (show (0:ℝ) ∈ Ico 0 (S.width/2) from ⟨le_rfl,half_pos S.pos⟩)).comp_of_eq
      (continuousAt_id.prodMk_nhds continuousAt_const) rfl
  have ht : Tendsto (fun u : ℝ => S.move u x) (𝓝[>] 0) (𝓝 x) :=
    by simpa using (hm.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ))))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos S.pos))]
    with u hu hu'
  exact S.move_inside ⟨hu,hu'⟩ hx

theorem bottom_connected (hc : IsPathConnected (Seam.space A)) : IsConnected S.bottom := by
  rw [← closure_eq]
  let _ := isPathConnected_iff_pathConnectedSpace.mp hc
  exact (isConnected_range S.put.continuous).closure

/-- 位移始终在 N 内，包括变形的初始时刻。 -/
lemma move_mem {x : S.Capped} (hx : x ∈ S.bottom) {u : ℝ} (hu : u ∈ Ico 0 (S.width/2)) :
    S.move u x ∈ S.bottom := by
  rcases hu.1.eq_or_lt with h|h
  · rwa [← h,S.move_zero]
  obtain ⟨v,hv⟩ := S.move_inside ⟨h,hu.2⟩ hx
  exact hv ▸ S.put_bottom v

def push {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) : C(I × ↥S.bottom,↥S.bottom) := by
  let F (z : I × ↥S.bottom) := ((z.1 : ℝ)*u,z.2.val)
  have hc : Continuous F := by unfold F; fun_prop
  have hz (z : I × ↥S.bottom) : (z.1 : ℝ) * u ∈ Ico 0 (S.width/2) :=
    ⟨mul_nonneg z.1.property.1 hu.1.le,
      (mul_le_of_le_one_left hu.1.le z.1.property.2).trans_lt hu.2⟩
  have hm : Continuous (uncurry S.move ∘ F) :=
    continuous_iff_continuousAt.mpr (fun z =>
      (S.move_cont z.2.property (hz z)).comp_of_eq hc.continuousAt rfl)
  exact ⟨_,hm.subtype_mk (fun z => move_mem S z.2.property (hz z))⟩

lemma push_zero {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (x : ↥S.bottom) :
    push S hu (0,x) = x := by
  apply Subtype.ext
  change S.move (0 * u) x.val = x.val
  rw [zero_mul,S.move_zero]

lemma push_one {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (x : ↥S.bottom) :
    push S hu (1,x) = embed S (S.inward hu x) := by
  apply Subtype.ext
  change S.move (1 * u) x.val = S.put (S.inward hu x)
  rw [one_mul,S.put_inward]

theorem push_homotopy {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥S.bottom) ((embed S).comp (S.inward hu)) :=
  ⟨⟨push S hu,push_zero S hu,push_one S hu⟩⟩

theorem interior_onto (R : Type*) [CommRing R] : Surjective (induced R (embed S)) := by
  obtain ⟨u,hu⟩ := exists_between (half_pos S.pos)
  intro z
  refine ⟨induced R (S.inward hu) z,?_⟩
  have hm := induced_homotopy R (f := ContinuousMap.id _) (g := (embed S).comp (S.inward hu))
    (push S hu) (push_zero S hu) (push_one S hu)
  rw [← induced_comp,← hm,induced_id]


theorem cut_path (hc : IsPathConnected (Seam.space A)) : PathConnectedSpace ↥S.bottom := by
  obtain ⟨u,hu⟩ := exists_between (half_pos S.pos)
  let _ := isPathConnected_iff_pathConnectedSpace.mp hc
  have joins (x : ↥S.bottom) : Joined x (embed S (S.inward hu x)) := by
    refine ⟨⟨⟨fun t => push S hu (t,x),?_⟩,push_zero S hu x,push_one S hu x⟩⟩
    exact (push S hu).continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨embed S (Classical.arbitrary _)⟩,?_⟩
  intro x y
  exact (joins x).trans (((PathConnectedSpace.joined _ _).map
    (embed S).continuous).trans (joins y).symm)

lemma push_open {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (z : I × ↥(Seam.space A)) :
    (push S hu (z.1,embed S z.2)).val ∈ range S.put := by
  change S.move ((z.1:ℝ)*u) (S.put z.2) ∈ range S.put
  rcases z.1.property.1.eq_or_lt with hz|hz
  · rw [← hz,zero_mul,S.move_zero]
    exact mem_range_self _
  exact S.move_inside ⟨mul_pos hz hu.1,
    (mul_le_of_le_one_left hu.1.le z.1.property.2).trans_lt hu.2⟩ (S.put_bottom _)

/-- 限制到内点的位移在开补集内也保持同伦，故 N 与 U 同伦等价。 -/
theorem push_open_homotopy {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) :
    ContinuousMap.Homotopic (ContinuousMap.id ↥(Seam.space A)) ((S.inward hu).comp (embed S)) := by
  let F (z : I × ↥(Seam.space A)) := (push_open S hu z).choose
  have he (z) : S.put (F z) = (push S hu (z.1,embed S z.2)).val :=
    (push_open S hu z).choose_spec
  have hc : Continuous F := by
    apply S.put_open.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,he]
    exact continuous_subtypeVal.comp ((push S hu).continuous.comp
      (continuous_fst.prodMk ((embed S).continuous.comp continuous_snd)))
  refine ⟨⟨⟨F,hc⟩,?_,?_⟩⟩
  · intro x
    apply S.put_open.injective
    change S.put (F (0,x)) = S.put x
    rw [he,push_zero]
    rfl
  intro x
  apply S.put_open.injective
  change S.put (F (1,x)) = S.put (S.inward hu (embed S x))
  rw [he,push_one]
  rfl

theorem interior_bijective (R : Type*) [CommRing R] : Bijective (induced R (embed S)) := by
  refine ⟨?_,interior_onto S R⟩
  obtain ⟨u,hu⟩ := exists_between (half_pos S.pos)
  obtain ⟨H⟩ := push_open_homotopy S hu
  have he := induced_homotopy R (f := ContinuousMap.id _) (g := (S.inward hu).comp (embed S))
    H.toContinuousMap H.map_zero_left H.map_one_left
  intro a b hab
  have act (x) : induced R (S.inward hu) (induced R (embed S) x) = x := by
    rw [← induced_comp,← he,induced_id]
  exact (act a).symm.trans ((congrArg (induced R (S.inward hu)) hab).trans (act b))

end BKP.PaperSurface
