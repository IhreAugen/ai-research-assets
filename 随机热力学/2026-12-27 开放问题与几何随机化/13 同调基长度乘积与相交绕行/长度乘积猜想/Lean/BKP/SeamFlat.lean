module

public import BKP.Relative
public import BKP.TubeLocal

/-!
# 任意一组不交的光滑缝满足同调余维上界

在每一点用局部法向坐标拉直该缝，再用圆周参数的嵌入性排除远处的弧
折回到坐标邻域中。其余有限条缝构成闭集，可以同时避开。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Filter Function unitInterval Singular Intersection Module Rounding Manifold Bundle
open scoped Topology ContDiff Bundle Classical
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Loop M)}

abbrev interiorImage (A : Finset (Loop M)) := LinearMap.range (induced F₂ (into (space A)))

/-- 坐标轴在给定参数附近走完了曲线上靠近对应点的整段。 -/
lemma near_axis (c : Loop M) (s : ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hs : (s,0) ∈ e.source) (he : ∀ᶠ t in 𝓝 s, e (t,0) = run c.path t) :
    ∀ᶠ y in 𝓝 (run c.path s), y ∈ carrier c ↔ (e.symm y).2 = 0 := by
  have h := he.and ((continuousAt_id.prodMk_nhds continuousAt_const).eventually
    (e.open_source.mem_nhds hs))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨ε,hε,hε'⟩ := (simple_iff.mpr c.simple).isolate s hr
  have ho : run c.path s ∈ e.target := he.self_of_nhds ▸ e.map_source hs
  have ht : Tendsto (fun y => (e.symm y).1) (𝓝 (run c.path s)) (𝓝 s) := by
    have hh : (e.symm (run c.path s)).1 = s := by rw [← he.self_of_nhds,e.left_inv hs]
    simpa only [hh] using (e.symm.continuousAt ho).fst.tendsto
  filter_upwards [Metric.ball_mem_nhds _ hε,ht.eventually he,e.open_target.mem_nhds ho]
    with y hy hyt hy'
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨u,hu,heq⟩ := hε' t (by rw [run_eq]; exact hy)
    have hmem : s+u ∈ Metric.ball s r := by simpa [Metric.mem_ball,Real.dist_eq] using hu
    obtain ⟨ha,hc⟩ := hb hmem
    have hyx : e (s+u,0) = c.path t := ha.trans ((run_congr c.path heq).trans (run_eq c.path t))
    change (s+u,0) ∈ e.source at hc
    rw [← hyx,e.left_inv hc]
  intro hd
  have hey : y = run c.path (e.symm y).1 := by
    rw [← hyt]
    rw [show ((e.symm y).1, (0:ℝ)) = e.symm y from Prod.ext rfl hd.symm,e.right_inv hy']
  exact hey.symm ▸ run_mem c.path (e.symm y).1

local notation "J" => 𝓘(ℝ, Plane)
variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem flat (c : Loop M) : LocallyFlat (carrier c) := by
  rintro _ ⟨t,rfl⟩
  rw [← run_eq c.path t]
  obtain ⟨U,h,_⟩ := Tube.local_tube c t
  obtain ⟨_,e,hs,he,_⟩ := h.self_of_nhds.1
  have he' : ∀ᶠ s in 𝓝 (t:ℝ), e (s,0) = run c.path s := by
    filter_upwards [h.near,(continuousAt_id.prodMk_nhds continuousAt_const).eventually he]
      with s h' h''
    exact h''.symm.trans h'.center
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (near_axis c t e hs he')
  have hm : run c.path t ∈ e.target := he'.self_of_nhds ▸ e.map_source hs
  refine ⟨e.symm.restrOpen W ho,⟨hm,hx⟩,?_⟩
  exact fun _ hy => hw hy.2

theorem Admissible.flat_union (h : Admissible A) : LocallyFlat (removed A) := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
  let W := space (A.erase c)
  have hw : x ∈ W := by
    intro h'
    obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp h'
    obtain ⟨hne,hd'⟩ := Finset.mem_erase.mp hd
    exact disjoint_left.mp (h.apart hc hd' hne.symm) hx hxd
  obtain ⟨e,he,ha⟩ := flat c x hx
  refine ⟨e.restrOpen W (space_open _),⟨he,hw⟩,?_⟩
  intro y hy
  change y ∈ removed A ↔ (e y).2 = 0
  rw [← ha y hy.1]
  refine ⟨?_,fun h' => mem_iUnion₂.mpr ⟨c,hc,h'⟩⟩
  intro h'
  obtain ⟨d,hd,hdy⟩ := mem_iUnion₂.mp h'
  by_cases heq : d = c
  · exact heq ▸ hdy
  exact False.elim (hy.2 (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨heq,hd⟩,hdy⟩))

theorem Admissible.codim [CompactSpace M] [Nonempty M] (h : Admissible A) :
    modTwoRank M ≤ finrank F₂ (interiorImage A) + A.card := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  have hc : IsClosed (removed A) := isOpen_compl_iff.mp (space_open A)
  let D := fun i : ↥A => carrier i.val
  have hd (i : ↥A) : IsConnected (D i) := isConnected_range i.val.path.continuous
  have hu : removed A = ⋃ i, D i := by simp [removed,D,iUnion_subtype]
  have hi := Germ.codim_bound hc (h.flat_union.sides hc) D hd hu
  rw [Fintype.card_coe] at hi
  exact hi

end BKP.Seam
