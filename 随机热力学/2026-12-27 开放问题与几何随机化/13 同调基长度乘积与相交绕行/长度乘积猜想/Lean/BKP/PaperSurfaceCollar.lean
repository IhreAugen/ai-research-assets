module

public import BKP.PaperSurfaceRelative

/-!
# 切开面的边界分量、绕数和推移

在环境封帽面中刻画实际边界，逐条给出回贴参数和长度。在 N 上用回贴长度，并对任意给定有限族同时控制位移误差。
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


open Tube Coarea Rounding
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] {A : Finset (Seam.Loop M)} (S : System A)

/-- 切开面的全部拓扑边界。 -/
theorem frontier_eq : frontier S.bottom = ⋃ a, frontier (S.hat a) := by
  rw [S.bottom_closed.frontier_eq,interior_eq]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    cases x with
    | base u => exact (hn ⟨u,rfl⟩).elim
    | disk a p =>
      apply mem_iUnion.mpr
      refine ⟨a,?_⟩
      rw [S.hat_frontier]
      exact ⟨p.val,(S.disk_bottom a p).mp hx,S.attach_disk a p.val p.property⟩
  intro hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  refine ⟨S.hat_base a ha,?_⟩
  rintro ⟨u,he⟩
  rw [S.hat_frontier] at ha
  obtain ⟨p,hp,rfl⟩ := ha
  rw [S.attach_disk a p (le_of_eq hp)] at he
  cases he

theorem rim_range (a : S.Side) :
    range (fun t => (boundaryLoop S a t).val) = frontier (S.hat a) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact S.on_rim a t
  exact fun hx => ⟨S.phase a x,S.phase_on a hx⟩

theorem rim_connected (a : S.Side) : IsConnected (frontier (S.hat a)) := by
  rw [← rim_range]
  exact isConnected_range (continuous_subtypeVal.comp (boundaryLoop S a).continuous)

/-- 圆环图的目标彼此不交，故每个赤道是一个完整的边界分量。 -/
theorem rim_component (a : S.Side) {x} (hx : x ∈ frontier (S.hat a)) :
    connectedComponentIn (frontier S.bottom) x = frontier (S.hat a) := by
  let F := frontier S.bottom
  let C := connectedComponentIn F x
  let U := fun b => (S.attach_chart b).target
  let W := ⋃ b : {b // a ≠ b}, U b.val
  have hs (b) : frontier (S.hat b) ⊆ F := by
    unfold F
    rw [frontier_eq]
    exact subset_iUnion (fun a => frontier (S.hat a)) b
  have ht (b) : frontier (S.hat b) ⊆ U b := by
    have h := frontier_subset_closure (s := S.hat b)
    rw [S.hat_closure] at h
    exact h.trans (S.closed_hat_sub b)
  have hd : Disjoint (U a) W := by
    rw [Set.disjoint_left]
    intro y hy h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (S.chart_apart b.property) hy hb
  have hc : C ⊆ U a ∪ W := by
    apply (connectedComponentIn_subset F x).trans
    intro y hy
    rw [show F = _ from frontier_eq S] at hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp hy
    by_cases he : a = b
    · exact .inl (he.symm ▸ ht b hb)
    exact .inr (mem_iUnion.mpr ⟨⟨b,he⟩,ht b hb⟩)
  have hm : C ⊆ U a := IsPreconnected.subset_left_of_subset_union
    (S.attach_chart a).open_target
    (isOpen_iUnion (fun i : {b // a ≠ b} => (S.attach_chart i.val).open_target))
    hd hc ⟨x,mem_connectedComponentIn (hs a hx),ht a hx⟩ isPreconnected_connectedComponentIn
  refine Subset.antisymm ?_
    ((rim_connected S a).isPreconnected.subset_connectedComponentIn hx (hs a))
  intro y hy
  have hf := connectedComponentIn_subset (frontier S.bottom) x hy
  rw [frontier_eq] at hf
  obtain ⟨b,hb⟩ := mem_iUnion.mp hf
  by_cases he : a = b
  · exact he.symm ▸ hb
  exact (Set.disjoint_left.mp (S.chart_apart he) (hm hy) (ht b hb)).elim

/-- 每个边界分量有唯一的侧标记。 -/
theorem boundary_component {x} (hx : x ∈ frontier S.bottom) :
    ∃! a : S.Side, connectedComponentIn (frontier S.bottom) x = frontier (S.hat a) := by
  have h := hx
  rw [frontier_eq] at h
  obtain ⟨a,ha⟩ := mem_iUnion.mp h
  refine ⟨a,rim_component S a ha,?_⟩
  intro b hb
  have he : x ∈ frontier (S.hat b) := hb ▸ mem_connectedComponentIn hx
  by_contra hn
  exact Set.disjoint_left.mp (S.hats_apart hn) (frontier_subset_closure he)
    (frontier_subset_closure ha)

/-- 在切开面上使用原度量的路径长度。它与封帽后近似度量的费用分开。 -/
def cutLength {x y : ↥S.bottom} (q : Path x y) : ℝ≥0∞ := (q.map (reglue S).continuous).length

theorem cutLength_interior {x y : ↥(Seam.space A)} (q : Path x y) :
    cutLength S (q.map (embed S).continuous) = q.length := Seam.length_into q

theorem rim_projection (a : S.Side) :
    (∀ t : I, reglue S (boundaryLoop S a t) = run a.val.1.val.path (S.param a.val.1 t)) ∧
    StrictMono (S.param a.val.1) ∧ S.param a.val.1 0 = 0 ∧
    (∀ t, S.param a.val.1 (t+1) = S.param a.val.1 t + S.turns a.val.1) ∧
    cutLength S (boundaryLoop S a) = ENNReal.ofReal (S.circ a.val.1) := by
  refine ⟨fun t => S.project_rim a t,S.param_mono _,by simp [System.param],S.param_add _,?_⟩
  have h (t : I) : S.walk a.val.1 0 1 t = reglue S (boundaryLoop S a t) := by
    rw [show reglue S (boundaryLoop S a t) = _ from S.project_rim a t]
    simp [System.walk]
  simpa [cutLength] using S.walk_length a.val.1 0 1
    ((boundaryLoop S a).map (reglue S).continuous) h


/-- 引理 14 中，同一次领圈推移适用于给定有限族及任意逐项正误差。
此处不需要先选择 Y 的近似度量。 -/
theorem inward_finite [CompactSpace M] {ι : Type*} [Finite ι]
    {x y : ι → ↥S.bottom} (q : ∀ i, Path (x i) (y i)) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ hu : u ∈ Ioo 0 (S.width/2),
      ContinuousMap.Homotopic (ContinuousMap.id ↥S.bottom) ((embed S).comp (S.inward hu)) ∧
      ∀ i, ((q i).map (S.inward hu).continuous).length ≤
        cutLength S (q i) + ENNReal.ofReal (ε i) := by
  have hi (i) : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : u ∈ Ioo 0 (S.width/2),
      ((q i).map (S.inward hu).continuous).length ≤
        cutLength S (q i) + ENNReal.ofReal (ε i) := by
    by_cases h : cutLength S (q i) = ⊤
    · simp [h]
    obtain ⟨k,hk,hk'⟩ := Tree.Paired.Caps.stretch_small h (hε i)
    filter_upwards [S.inward_bound hk] with u hu
    obtain ⟨h',hl⟩ := hu
    intro hu'
    apply (hl (q i)).trans
    have he : eVariationOn (fun t => S.project ((q i) t).val) univ = cutLength S (q i) := by
      unfold cutLength
      rw [Path.length_eq_eVariationOn]
      rfl
    rw [he]
    exact hk'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos S.pos)),
    eventually_all.mpr hi] with u hu hu' h
  have hv : u ∈ Ioo 0 (S.width/2) := ⟨hu,hu'⟩
  exact ⟨hv,push_homotopy S hv,fun i => h i hv⟩

/-- 引理 14 的完整量词。输出路径放在共同内点 U，长度按回贴后的曲面。 -/
theorem lift [CompactSpace M] [ConnectedSpace M] (hf : S.Framed)
    (G : S.Comparison) (hp : PathConnectedSpace S.Capped) (R : Type) [CommRing R] :
    letI := G.metric hp
    ∀ {x : S.Capped} (p : Path x x), p.length ≠ ⊤ → loopClass R p ≠ 0 →
      ∀ τ : ℝ, 0 < τ → ∃ (z : ↥(Seam.space A)) (q : Path z z),
        induced R (cap S) (loopClass R (q.map (embed S).continuous)) = loopClass R p ∧
        cutLength S (q.map (embed S).continuous) ≤ p.length + ENNReal.ofReal τ := by
  let _ := G.metric hp
  intro x p hfin hn τ ht
  obtain ⟨z,q,hq,hℓ⟩ := G.lift_all hp hf R p hfin hn τ ht
  refine ⟨z,q,?_,(cutLength_interior S q).trans_le hℓ⟩
  rw [← induced_loop,← induced_comp,cap_embed,hq]

local notation "P" => 𝓘(ℝ, Point)

lemma polar_coordinates (p : Point) (hp : rad p = 1) :
    ∃ e : OpenPartialHomeomorph Point Point, p ∈ e.target ∧
      ContMDiffOn P P ∞ e e.source ∧ ContMDiffOn P P ∞ e.symm e.target ∧
      ∀ z ∈ e.source, rad (e z) = 1 + z.2 := by
  obtain ⟨f,hs,he,hb⟩ := Polar.regular_on 1 (angle p) one_pos
  let g := f.restrOpen {z | 0 < z.1} (isOpen_lt continuous_const continuous_fst)
  let e := Contact.shift.toOpenPartialHomeomorph.trans g
  have hm : (angle p,0) ∈ e.source := by
    refine ⟨mem_univ _,?_⟩
    change (1+(0:ℝ),angle p) ∈ g.source
    rw [add_zero]
    exact ⟨hs,show (0:ℝ)<1 from one_pos⟩
  have hf (z : Point) : e z = Polar.pol (1+z.2) z.1 :=
    congrFun he (Contact.shift z)
  refine ⟨e,?_,?_,?_,?_⟩
  · have hi : e (angle p,0) = p := by rw [hf,add_zero,← hp,pol_angle]
    exact hi ▸ e.map_source hm
  · have h : ContDiff ℝ ∞ e := by
      have he : (e : Point → Point) = (fun z => Polar.pol z.1 z.2) ∘ Contact.shift :=
        funext hf
      rw [he]
      exact Polar.contDiff_pol.comp (show ContDiff ℝ ∞ Contact.shift by
        change ContDiff ℝ ∞ (fun z : Point => (1+z.2,z.1))
        fun_prop)
    exact (contMDiff_iff_contDiff.mpr h).contMDiffOn
  · have hd : ContMDiff P P ∞ Contact.shift.symm := by
      apply contMDiff_iff_contDiff.mpr
      change ContDiff ℝ ∞ (fun z : Point => (z.2,z.1-1))
      fun_prop
    change ContMDiffOn P P ∞ (Contact.shift.symm ∘ f.symm) e.target
    apply hd.comp_contMDiffOn
    exact (contMDiffOn_iff_contDiffOn.mpr hb).mono (fun _ hz => hz.1.1)

  intro z hz
  have ha : 0 < 1 + z.2 := hz.2.2
  rw [hf,rad_pol ha.le]

/-- 每个边界点有光滑半平面坐标，正半边是 N。这里用环境 Y 上的双向
光滑图表达切开的曲面，无须先在子类型 N 上安装另一套光滑结构。 -/
theorem boundary_chart [Nonempty M] {x} (hx : x ∈ frontier S.bottom) :
    ∃ e : OpenPartialHomeomorph Point S.Capped, x ∈ e.target ∧
      ContMDiffOn P J ∞ e e.source ∧ ContMDiffOn J P ∞ e.symm e.target ∧
      ∀ z ∈ e.source, (e z ∈ S.bottom ↔ 0 ≤ z.2) ∧ (e z ∈ frontier S.bottom ↔ z.2 = 0) := by
  rw [frontier_eq] at hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  rw [S.hat_frontier] at ha
  obtain ⟨p,hp,rfl⟩ := ha
  change rad p = 1 at hp
  obtain ⟨f,hf,hc,hd,he⟩ := polar_coordinates p hp
  let d := S.attach_chart a
  let e := f.trans d
  have hs : p ∈ d.source := S.patch_mem a hp.le
  have hm : d p ∈ e.target := ⟨d.map_source hs,show d.symm (d p) ∈ f.target by
    rwa [d.left_inv hs]⟩
  refine ⟨e,hm,?_,?_,?_⟩
  · exact (S.attach_smooth a).comp (hc.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · exact hd.comp ((S.attach_smooth_symm a).mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  intro z hz
  have h : f z ∈ S.patch a := hz.2
  have h₁ : e z ∈ S.bottom ↔ 0 ≤ z.2 := by
    change S.attach a (f z) ∈ S.bottom ↔ _
    rw [S.bottom_at a h,he z hz.1]
    constructor <;> intro h' <;> linarith
  have h₂ : e z ∈ interior S.bottom ↔ 0 < z.2 := by
    rw [interior_eq]
    change S.attach a (f z) ∈ range (System.Capped.base (S := S)) ↔ _
    rw [S.attach_in_base_iff a h,S.shell_eq]
    simp [h,he z hz.1]
  refine ⟨h₁,?_⟩
  rw [S.bottom_closed.frontier_eq,Set.mem_sdiff,h₁,h₂,not_lt]
  exact (and_comm.trans le_antisymm_iff.symm)

end BKP.PaperSurface
