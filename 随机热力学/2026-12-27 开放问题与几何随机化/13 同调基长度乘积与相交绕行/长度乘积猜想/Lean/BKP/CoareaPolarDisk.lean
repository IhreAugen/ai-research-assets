module

public import BKP.CoareaPolar
public import BKP.CoareaBoundaryProbes

/-!
# 光滑封帽图内的坐标圆盘与试探圈

使用闭圆盘在图内的紧性排除伪边界。只需任意小半径上的径向投影，
即可由极点的有限性把所选闭盘与所有其他极点分开。
-/

@[expose] public noncomputable section

open Set Function Filter Manifold Metric
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Motion
open scoped Real ContDiff Topology Classical

namespace BKP.Coarea.Polar

def rad (p : Point) : ℝ := √(sq p)

def disk (r : ℝ) := {p | rad p < r}

def closedDisk (r : ℝ) := {p | rad p ≤ r}

theorem rad_nonneg (p : Point) : 0 ≤ rad p := Real.sqrt_nonneg _

theorem sq_rad (p : Point) : rad p ^ 2 = sq p := Real.sq_sqrt (sq_nonneg' p)

@[simp] theorem rad_zero : rad 0 = 0 := by simp [rad]

@[simp] theorem rad_pol {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : rad (pol r t) = r := by
  rw [rad, sq_pol, Real.sqrt_sq hr]

theorem continuous_rad : Continuous rad := by unfold rad sq; fun_prop

theorem open_disk (r : ℝ) : IsOpen (disk r) :=
  isOpen_lt continuous_rad continuous_const

theorem closed_disk (r : ℝ) : IsClosed (closedDisk r) :=
  isClosed_le continuous_rad continuous_const

theorem sub_disk (r : ℝ) : disk r ⊆ closedDisk r :=
  fun p h ↦ (show rad p < r from h).le

theorem norm_le_rad (p : Point) : ‖p‖ ≤ rad p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  have he := sq_rad p
  unfold sq at he
  constructor
  · exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg p.2]) (rad_nonneg p)
  · exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg p.1]) (rad_nonneg p)

@[simp] theorem rad_eq_zero {p : Point} : rad p = 0 ↔ p = 0 := by
  constructor
  · intro h
    exact norm_eq_zero.mp (le_antisymm ((norm_le_rad _).trans h.le) (norm_nonneg _))
  · rintro rfl
    exact rad_zero

theorem rad_pos {p : Point} (hp : p ≠ 0) : 0 < rad p :=
  lt_of_le_of_ne (rad_nonneg p) (Ne.symm (mt rad_eq_zero.mp hp))

theorem closedDisk_sub (r : ℝ) : closedDisk r ⊆ closedBall 0 r := by
  intro p hp
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans hp

theorem compact_disk (r : ℝ) : IsCompact (closedDisk r) :=
  (isCompact_closedBall 0 r).of_isClosed_subset (closed_disk _) (closedDisk_sub _)

theorem small_disks {s : Set Point} (h : s ∈ 𝓝 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedDisk r ⊆ s := by
  obtain ⟨a, ha, hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hr
  exact (closedDisk_sub r).trans ((closedBall_subset_ball hr).trans hs)

theorem represented {p : Point} (hp : p ≠ 0) :
    ∃ t ∈ Ico (0 : ℝ) 1, pol (rad p) t = p := exists_pol (rad_pos hp) (sq_rad _).symm

theorem unit_disk : closedDisk 1 = {p | sq p ≤ 1} := by
  ext p
  simp [closedDisk, rad, Real.sqrt_le_iff]

variable {M S ι : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MetricSpace S] {r : ℝ} {C : Patch M}

/-- 半径正，且整个闭圆盘均被一张光滑图包含。 -/
structure Inside (C : Patch M) (r : ℝ) : Prop where
  smooth : Smooth C
  pos : 0 < r
  sub : closedDisk r ⊆ C.e.source

namespace Inside

variable (h : Inside C r)
include h

theorem sub_open : disk r ⊆ C.e.source := (sub_disk r).trans h.sub

theorem mem_circle (t : ℝ) : pol r t ∈ C.e.source :=
  h.sub (show rad (pol r t) ≤ r by rw [rad_pol h.pos.le])

theorem opened : IsOpen (C.e '' disk r) :=
  C.e.isOpen_image_of_subset_source (open_disk _) h.sub_open

theorem closure_sub : closure (C.e '' disk r) ⊆ C.e '' closedDisk r :=
  closure_minimal (image_mono (sub_disk r))
    ((compact_disk _).image_of_continuousOn (C.e.continuousOn.mono h.sub)).isClosed

theorem iff_at {x : M} (hx : x ∈ C.e.target) :
    x ∈ C.e '' disk r ↔ rad (C.e.symm x) < r := by
  rw [C.e.image_eq_target_inter_inv_preimage h.sub_open]
  exact (and_iff_right hx)

theorem outside (t : ℝ) : C.e (pol r t) ∉ C.e '' disk r := by
  rw [h.iff_at (C.e.map_source (h.mem_circle t)), C.e.left_inv (h.mem_circle t),
    rad_pol h.pos.le]
  exact lt_irrefl _

theorem param {x : M} (hx : x ∈ frontier (C.e '' disk r)) :
    ∃ t ∈ Ico (0 : ℝ) 1, C.e (pol r t) = x := by
  rw [h.opened.frontier_eq] at hx
  obtain ⟨p, hp, rfl⟩ := h.closure_sub hx.1
  have hr : rad p = r := le_antisymm hp
    (le_of_not_gt (fun hh ↦ hx.2 ⟨p,hh,rfl⟩))
  obtain ⟨t, ht, ht'⟩ := exists_pol h.pos (show sq p = r ^ 2 by rw [← sq_rad,hr])
  exact ⟨t,ht,congrArg C.e ht'⟩

open unitInterval

/-- 小圈以指定极坐标方向为起点，不需要对赤道的像另选基点。 -/
def ring : RingLoop M :=
  ⟨C.e (pol r 0), ⟨⟨fun t : I ↦ C.e (pol r t), by
    have hp : Continuous (fun t : I ↦ pol r t) :=
      contDiff_pol.continuous.comp (continuous_const.prodMk continuous_subtypeVal)
    exact C.e.continuousOn.comp_continuous hp (fun t ↦ h.mem_circle t)⟩,
    rfl, congrArg C.e (by simpa using pol_periodic r 0)⟩⟩

theorem simple : InjOn h.ring.2 (Iio 1) := by
  intro t ht u hu he
  have he' := C.e.injOn (h.mem_circle t) (h.mem_circle u) he
  have ht' : (t : ℝ) < 1 := ht
  have hu' : (u : ℝ) < 1 := hu
  apply Subtype.ext
  exact eq_of_pol_eq h.pos he' (by linarith [u.property.1]) (by linarith [t.property.1])

theorem frontier_sub : frontier (C.e '' disk r) ⊆ range h.ring.2 := by
  intro x hx
  obtain ⟨t,ht,he⟩ := h.param hx
  exact ⟨⟨t,ht.1,ht.2.le⟩,he⟩

end Inside

/-- 有限极点互异，故半径充分小时的每一个闭盘都与其他极点分开。 -/
theorem small_encloses [Finite ι] {p : ι → M} {i : ι} (hp : Injective p)
    (hs : Smooth C) (h₀ : (0 : Point) ∈ C.e.source) (hc : C.e 0 = p i) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Inside C r ∧ Contour.Encloses p (C.e '' disk r) {i} := by
  let V := (p '' ({i}ᶜ : Set ι))ᶜ
  have hv : IsOpen V := ((Set.toFinite _).image p).isClosed.isOpen_compl
  have hmem : C.e 0 ∈ V := by
    rintro ⟨j,hj,he⟩
    exact hj (hp (he.trans hc))
  have hh := (C.e.continuousAt h₀).preimage_mem_nhds (hv.mem_nhds hmem)
  filter_upwards [small_disks (C.e.open_source.mem_nhds h₀),
    small_disks hh, self_mem_nhdsWithin] with r hsub hv' hr
  have H : Inside C r := ⟨hs, hr, hsub⟩
  refine ⟨H, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact ⟨0,show rad 0 < r by rw [rad_zero]; exact hr,hc⟩
  · intro j hj
    obtain ⟨q,hq,he⟩ := H.closure_sub hj
    exact Finset.mem_singleton.mpr (by
      by_contra hn
      exact hv' hq ⟨j,hn,he.symm⟩)

end BKP.Coarea.Polar
