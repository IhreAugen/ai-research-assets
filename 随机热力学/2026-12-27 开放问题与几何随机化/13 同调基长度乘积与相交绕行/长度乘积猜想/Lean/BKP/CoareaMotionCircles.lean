module

public import BKP.CoareaMotionCorners
public import BKP.LevelArcs

/-!
# 带角单元的实际边界圆

半平面图给出边界的嵌入弧邻域。弧长的有限性不从展平图推出，
而是在每一条光滑等号集上用度量冻结，再取有限并。
因此角点处无需假设展平同胚光滑或保长。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Bundle Manifold BKP.Tree.Paired
open scoped Bundle ContDiff Topology Classical ENNReal

namespace BKP.Coarea.Motion

variable {M ι : Type*} [MetricSpace M] {U : Set M}

open unitInterval in
/-- 在展平图中，沿纵轴取紧区间。每个点位于该嵌入弧的内部。 -/
theorem line_charts (ho : IsOpen U) (hh : ∀ x ∈ frontier U, Nonempty (HalfChart U x)) :
    Line.Charts (frontier U) := by
  intro x
  obtain ⟨C⟩ := hh x x.property
  let z := (C.e x.val).2
  have he (y : frontier U) (hy : y.val ∈ C.e.source) :
      (0,(C.e y.val).2) = C.e y.val :=
    Prod.ext ((C.boundary ho hy).mp y.property).symm rfl
  have hz : (0,z) ∈ C.e.target := (he x C.mem).symm ▸ C.e.map_source C.mem
  have hc : Continuous (fun v : ℝ ↦ ((0:ℝ),v)) := continuous_const.prodMk continuous_id
  obtain ⟨l,r,⟨hl,hr⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((C.e.open_target.preimage hc).mem_nhds hz)
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  obtain ⟨v,hv,hvinj,hvm,hvi⟩ := affine_interval (ha'.trans hb)
  have hs (s : I) : ((0:ℝ),v s) ∈ C.e.target :=
    hu ⟨ha.trans_le (hvm s).1,(hvm s).2.trans_lt hb'⟩
  have hbd (s : I) : C.e.symm (0,v s) ∈ frontier U := by
    rw [C.boundary ho (C.e.map_target (hs s)),C.e.right_inv (hs s)]
  let p : C(I,frontier U) := ⟨fun s ↦ ⟨_,hbd s⟩,
    (C.e.symm.continuousOn.comp_continuous (continuous_const.prodMk hv) hs).subtype_mk _⟩
  have hit (y : frontier U) (hy : y.val ∈ C.e.source) (hy' : (C.e y.val).2 ∈ Ioo a b) :
      ∃ s ∈ Ioo (0:I) 1, p s = y := by
    obtain ⟨s,hs',hes⟩ := hvi hy'
    refine ⟨s,hs',Subtype.ext ?_⟩
    change C.e.symm (0,v s) = y.val
    rw [hes,he y hy,C.e.left_inv hy]
  refine ⟨p,?_,?_,hit x C.mem ⟨ha',hb⟩⟩
  · intro s t h
    exact hvinj (congrArg Prod.snd (C.e.symm.injOn (hs s) (hs t) (congrArg Subtype.val h)))
  · have hd : ContinuousAt (fun y : frontier U ↦ (C.e y.val).2) x :=
      ((C.e.continuousAt C.mem).comp continuous_subtypeVal.continuousAt).snd
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (C.e.open_source.mem_nhds C.mem),hd.preimage_mem_nhds (Ioo_mem_nhds ha' hb)] with y hy hy'
    obtain ⟨s,_,hs'⟩ := hit y hy hy'
    exact ⟨s,hs'⟩

/-- 同一开集的全部边界分量。允许空边界、多个连通分支以及每支多个孔。 -/
structure Circles (U : Set M) where
  count : ℕ
  loop : Fin count → RingLoop M
  simple : ∀ i, Set.InjOn (loop i).2 (Set.Iio 1)
  rect : ∀ i, (loop i).2.length ≠ ⊤
  separate : Pairwise fun i j ↦ Disjoint (range (loop i).2) (range (loop j).2)
  exact_union : frontier U = ⋃ i, range (loop i).2

theorem Circles.boundary (C : Circles U) (i : Fin C.count) :
    range (C.loop i).2 ⊆ frontier U := by
  rw [C.exact_union]
  exact subset_iUnion (fun j ↦ range (C.loop j).2) i

variable [MeasurableSpace M] [BorelSpace M]

/-- 每个圆按参数计长，与几何边界的一维测度完全一致。 -/
theorem Circles.total (C : Circles U) :
    μH[1] (frontier U) = ∑ i, (C.loop i).2.length := by
  rw [C.exact_union,measure_iUnion C.separate
    (fun i ↦ (isCompact_range (C.loop i).2.continuous).measurableSet),tsum_fintype]
  exact Finset.sum_congr rfl (fun i _ ↦ simple_length _ (C.simple i) (C.rect i))

variable [CompactSpace M] [ChartedSpace Plane M]

theorem Piecewise.circles (H : Piecewise U) (hf : μH[1] (frontier U) < ⊤) :
    Nonempty (Circles U) := by
  let K := frontier U
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
  have hc : Line.Charts K := line_charts H.opened (fun _ ↦ H.half)
  obtain ⟨n,x,p,hi,hd,he⟩ := hc.circles
  let q (j : Fin n) := (p j).map continuous_subtypeVal
  have hq (j : Fin n) : InjOn (q j) (Iio 1) :=
    fun _ ha _ hb he' ↦ hi j ha hb (Subtype.ext he')
  refine ⟨⟨n,fun i ↦ ⟨(x i).val,q i⟩,hq,?_,?_,?_⟩⟩
  · intro i
    exact ((length_le_image (q i) (hq i)).trans_lt
      ((measure_mono (by rintro _ ⟨s,rfl⟩; exact (p i s).property)).trans_lt hf)).ne
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨u,hu⟩
    exact disjoint_left.mp (hd hij) (mem_range_self s) ⟨u,Subtype.ext hu⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨i,s,hs⟩ := he ⟨y,hy⟩
      exact mem_iUnion.mpr ⟨i,s,congrArg Subtype.val hs⟩
    · intro hy
      obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hy
      exact (p i s).property

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [Fintype ι] {W : Walls ι M} {δ : ℝ} {F : Finset M}

set_option backward.isDefEq.respectTransparency false in
theorem Walls.Transverse.finite_length (H : W.Transverse F δ)
    (hf : ∀ i, ContMDiff J L₁ ∞ (W.f i)) : μH[1] (frontier (W.cell δ)) < ⊤ := by
  let K i := level (W.f i) (W.a i δ)
  have hlev (i) : μH[1] (K i) < ⊤ := by
    have hc : IsCompact (K i) := (isClosed_eq (hf i).continuous continuous_const).isCompact
    let _ : CompactSpace (K i) := isCompact_iff_compactSpace.mp hc
    apply Line.FiniteArcs.finite_length
    apply finite_arcs (hf i)
    intro x hx
    obtain ⟨C,hy,_,ha⟩ := (H.single i x (W.gap_zero.mpr hx)).1
    have hp := C.e.map_target hy
    have hpos := Form.grad_pos (C.positive hp) (C.gradient ha hp)
    rw [C.e.right_inv hy] at hpos
    exact hpos.ne'
  have hs : frontier (W.cell δ) ⊆ ⋃ i ∈ (Set.univ : Set ι), K i := by
    rw [← W.pieces_cover (fun i ↦ (hf i).continuous)]
    exact iUnion_subset fun i _ h ↦ mem_iUnion₂.mpr ⟨i,mem_univ i,h.2.1⟩
  exact (measure_mono hs).trans_lt (measure_biUnion_lt_top Set.finite_univ (fun i _ ↦ hlev i))

theorem Walls.Transverse.circles (H : W.Transverse F δ)
    (hf : ∀ i, ContMDiff J L₁ ∞ (W.f i)) : Nonempty (Circles (W.cell δ)) :=
  (H.piecewise (fun i ↦ (hf i).continuous)).circles (H.finite_length hf)

end BKP.Coarea.Motion
