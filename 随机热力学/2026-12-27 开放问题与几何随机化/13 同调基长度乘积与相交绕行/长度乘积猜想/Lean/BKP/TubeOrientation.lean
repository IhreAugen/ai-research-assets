module
public import BKP.TubeDiskOrientation
public import BKP.CapBase

/-!
# 封帽曲面的定向及其与原面定向的比较

给定原曲面的一个处处非零的连续二形式。切开封帽后，在原面一侧作逆图拉回，
在每个帽上用径向延拓。二者在整个开环带上完全一致，故拼合成全局非零连续二形式。
在含赤道的整个闭底面上，拼合形式逐点等于回投映射的拉回。
-/
@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea BKP.Intersection
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Tube.System
open Volume AreaForm

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

variable [Nonempty M] (vol : TopForm M)

def cappedVol : TopForm S.Capped
  | .base x => pull vol S.fromSurface.symm (.base x)
  | .disk a p => fromPlane (S.diskVol vol a) (S.attach_chart a).symm (.disk a p)

theorem cappedVol_on_body {y : S.Capped} (hy : y ∈ S.fromSurface.target) :
    S.cappedVol vol y = pull vol S.fromSurface.symm y := by
  rw [S.from_surface_target] at hy
  obtain ⟨x,rfl⟩ := hy
  rfl

theorem cappedVol_on_disc (a : S.Side) {p : Point} (hp : rad p ≤ 1) :
    S.cappedVol vol (S.attach_chart a p) =
      fromPlane (S.diskVol vol a) (S.attach_chart a).symm (S.attach_chart a p) := by
  rw [S.attach_chart_apply,S.attach_disk a p hp]
  rfl

omit [Nonempty M] in
lemma attach_inverse {a : S.Side} (p : ↥Disc) :
    (S.attach_chart a).symm (Capped.disk a p) = p.val := by
  have h : Capped.disk a p = S.attach_chart a p.val := (S.attach_disk a p.val p.property).symm
  rw [h,(S.attach_chart a).left_inv (S.patch_mem a p.property)]

lemma project_body_near {y : S.Capped} (hy : y ∈ S.fromSurface.target) :
    S.project =ᶠ[𝓝 y] S.fromSurface.symm := by
  filter_upwards [S.fromSurface.open_target.mem_nhds hy] with z hz
  rw [S.from_surface_target] at hz
  obtain ⟨x,rfl⟩ := hz
  exact (S.from_surface_symm x).symm

omit [Nonempty M] in
lemma project_disc_near (a : S.Side) {y : S.Capped} (hy : y ∈ (S.attach_chart a).target) :
    S.project =ᶠ[𝓝 y] S.ann a ∘ (S.attach_chart a).symm := by
  filter_upwards [(S.attach_chart a).open_target.mem_nhds hy] with z hz
  have he := S.project_attach a ((S.attach_chart a).map_target hz)
  rw [← S.attach_chart_apply,(S.attach_chart a).right_inv hz] at he
  exact he

omit [Nonempty M] in
lemma ann_regular_outer (a : S.Side) {p : Point} (hp : p ∈ S.patch a)
    (hr : 1 ≤ rad p) : DiffeoAt (S.ann a) p := by
  rcases hr.eq_or_lt with h|h
  · exact S.ann_regular _ h.symm
  exact S.shell_regular a (by rw [S.shell_eq]; exact ⟨hp,h⟩)

lemma project_pull_outer (a : S.Side) {y : S.Capped} (hy : y ∈ (S.attach_chart a).target)
    (hr : 1 ≤ rad ((S.attach_chart a).symm y)) :
    pull vol S.project y = fromPlane (S.diskVol vol a) (S.attach_chart a).symm y := by
  have hf := (S.attach_smooth_symm a).contMDiffAt ((S.attach_chart a).open_target.mem_nhds hy)
  have hu := (S.ann_regular_outer a ((S.attach_chart a).map_target hy) hr).1
  rw [pull_congr vol (S.project_disc_near a hy),pull_comp vol hu hf]
  unfold fromPlane
  rw [S.diskVol_outer vol a hr]
  rfl

/-- 含赤道的整个闭底面上，体积元正是回投映射的拉回。 -/
theorem cappedVol_bottom {y : S.Capped} (hy : y ∈ S.bottom) :
    S.cappedVol vol y = pull vol S.project y := by
  cases y with
  | base x =>
    have h : Capped.base x ∈ S.fromSurface.target := by
      rw [S.from_surface_target]; exact mem_range_self _
    exact (S.cappedVol_on_body vol h).trans (pull_congr vol (S.project_body_near h).symm)
  | disk a p =>
    have hr : 1 ≤ rad ((S.attach_chart a).symm (Capped.disk a p)) := by
      rw [S.attach_inverse]
      exact ((S.disk_bottom a p).mp hy).ge
    exact (S.project_pull_outer vol a (S.disk_target a p) hr).symm

theorem cappedVol_on_chart (a : S.Side) {y : S.Capped} (hy : y ∈ (S.attach_chart a).target) :
    S.cappedVol vol y = fromPlane (S.diskVol vol a) (S.attach_chart a).symm y := by
  have hp : (S.attach_chart a).symm y ∈ S.patch a := (S.attach_chart a).map_target hy
  rcases le_total (rad ((S.attach_chart a).symm y)) 1 with hr | hr
  · have he := S.cappedVol_on_disc vol a hr
    rwa [(S.attach_chart a).right_inv hy] at he
  · have he := (S.bottom_at a hp).mpr hr
    rw [← S.attach_chart_apply,(S.attach_chart a).right_inv hy] at he
    exact (S.cappedVol_bottom vol he).trans (S.project_pull_outer vol a hy hr)

/-- 同一个切向标架在原面和封帽面开底中的定向密度严格相等。 -/
theorem cappedVol_surface {x : M} (hx : x ∈ Seam.space A) (v : Fin 2 → V x) :
    S.cappedVol vol (S.fromSurface x) (fun i => mfderiv J J S.fromSurface x (v i)) =
      vol x v := by
  have hp : x ∈ S.fromSurface.source := by rwa [S.from_surface_source]
  rw [S.cappedVol_on_body vol (S.fromSurface.map_source hp)]
  exact pull_on vol S.fromSurface S.surface_smooth S.surface_smooth_symm hp v

theorem cappedVol_chart (a : S.Side) {p : Point} (hp : p ∈ S.patch a)
    (v : Fin 2 → Point) :
    S.cappedVol vol (S.attach_chart a p)
      (fun i => mfderiv P J (S.attach_chart a) p (v i)) = S.diskVol vol a p v := by
  rw [S.cappedVol_on_chart vol a ((S.attach_chart a).map_source hp)]
  exact fromPlane_on (S.diskVol vol a) (S.attach_chart a) (S.attach_smooth a)
    (S.attach_smooth_symm a) hp v

/-- 即使在赤道上，回投在曲面的一整个开邻域内也是局部微分同胚。
这里仅记录光滑性和微分单射，不要求不同的赤道投影全局不交。 -/
theorem project_regular_bottom {y : S.Capped} (hy : y ∈ S.bottom) :
    ContMDiffAt J J ∞ S.project y ∧ Injective (mfderiv J J S.project y) := by
  cases y with
  | base x =>
    have ht : Capped.base x ∈ S.fromSurface.target := by
      rw [S.from_surface_target]; exact mem_range_self _
    have he := S.project_body_near ht
    rw [he.contMDiffAt_iff,he.mfderiv_eq]
    exact ⟨S.surface_smooth_symm.contMDiffAt (S.fromSurface.open_target.mem_nhds ht),
      (deriv_cancel S.fromSurface.symm S.surface_smooth_symm S.surface_smooth ht).injective⟩
  | disk a p =>
    have ht := S.disk_target a p
    have hr : rad ((S.attach_chart a).symm (Capped.disk a p)) = 1 := by
      rw [S.attach_inverse]
      exact (S.disk_bottom a p).mp hy
    have hu := S.ann_regular a hr
    have hf := (S.attach_smooth_symm a).contMDiffAt ((S.attach_chart a).open_target.mem_nhds ht)
    have he := S.project_disc_near a ht
    rw [he.contMDiffAt_iff,he.mfderiv_eq,
      mfderiv_comp _ (hu.1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    exact ⟨hu.1.comp _ hf,hu.injective.comp (deriv_cancel (S.attach_chart a).symm
      (S.attach_smooth_symm a) (S.attach_smooth a) ht).injective⟩

theorem cappedVol_bottom_apply {y : S.Capped} (hy : y ∈ S.bottom) (v : Fin 2 → V y) :
    S.cappedVol vol y v =
      vol (S.project y) (fun i => mfderiv J J S.project y (v i)) := by
  rw [S.cappedVol_bottom vol hy]
  rfl

variable {vol}

theorem cappedVol_ne (hn : ∀ x, vol x ≠ 0) (hc : Continuous (sectionOf vol))
    (y : S.Capped) : S.cappedVol vol y ≠ 0 := by
  cases y with
  | base x =>
    have hx : x.val ∈ S.fromSurface.source := by rw [S.from_surface_source]; exact x.property
    rw [← S.from_surface_apply x,S.cappedVol_on_body _ (S.fromSurface.map_source hx)]
    exact pull_on_ne hn S.fromSurface S.surface_smooth S.surface_smooth_symm hx
  | disk a p =>
    have he := S.cappedVol_chart vol a (S.patch_mem a p.property) axes
    have hp : S.attach_chart a p.val = Capped.disk a p := S.attach_disk a p.val p.property
    intro h
    have hz : S.cappedVol vol (S.attach_chart a p.val) = 0 := by rw [hp,h]
    rw [hz] at he
    exact S.diskVol_ne hn hc a p.property he.symm

theorem cappedVol_continuous (hn : ∀ x, vol x ≠ 0) (hc : Continuous (sectionOf vol)) :
    Continuous (sectionOf (S.cappedVol vol)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hn' := S.cappedVol_ne hn hc y
  cases y with
  | base x =>
    have hy : Capped.base x ∈ S.fromSurface.target := by
      rw [S.from_surface_target]; exact mem_range_self _
    have hu := S.fromSurface.open_target.mem_nhds hy
    rw [S.cappedVol_on_body _ hy] at hn'
    apply (pull_continuousAt hc (S.surface_smooth_symm.contMDiffAt hu) hn').congr_of_eventuallyEq
    filter_upwards [hu] with z hz
    unfold sectionOf
    rw [S.cappedVol_on_body _ hz]
  | disk a p =>
    have hy := S.disk_target a p
    have hu := (S.attach_chart a).open_target.mem_nhds hy
    have hp : rad ((S.attach_chart a).symm (Capped.disk a p)) ≤ 1 := by
      rw [S.attach_inverse]
      exact p.property
    rw [S.cappedVol_on_chart vol a hy] at hn'
    apply (fromPlane_continuousAt ((S.attach_smooth_symm a).contMDiffAt hu)
      (S.diskVol_continuousAt hn hc a hp) hn').congr_of_eventuallyEq
    filter_upwards [hu] with z hz
    unfold sectionOf
    rw [S.cappedVol_on_chart vol a hz]

namespace Comparison

variable {S : System A} [CompactSpace M] (G : S.Comparison) (h : PathConnectedSpace S.Capped)

/-- 切开封帽保持可定向性。所用具体体积形式在闭底面上的限制见
cappedVol_bottom 及 cappedVol_bottom_apply。 -/
theorem orientable (ho : SurfaceOrientable M) :
    letI := G.metric h
    SurfaceOrientable S.Capped := by
  let _ := G.metric h
  obtain ⟨vol,hn,hc⟩ := ho
  exact ⟨S.cappedVol vol,S.cappedVol_ne hn hc,S.cappedVol_continuous hn hc⟩

/-- 任一经过闭底面某点的参数图，其定向雅可比恰等于投影后在原面上计算的值。 -/
theorem density_bottom (vol : TopForm M) {U : Point → S.Capped} {z : Point}
    (hz : U z ∈ S.bottom) (hu : ContMDiffAt P J 1 U z) :
    letI := G.metric h
    AreaForm.density (S.cappedVol vol) U z = AreaForm.density vol (S.project ∘ U) z := by
  let _ := G.metric h
  have hf := (S.project_regular_bottom hz).1.mdifferentiableAt (by simp)
  unfold AreaForm.density
  rw [mfderiv_comp z hf (hu.mdifferentiableAt one_ne_zero)]
  exact S.cappedVol_bottom_apply vol hz (fun i => mfderiv P J U z (axes i))

/-- 在共同开集内任一原面参数图的定向雅可比经嵌入后不变。 -/
theorem density_surface (vol : TopForm M) {U : Point → M} {z : Point}
    (hz : U z ∈ Seam.space A) (hu : ContMDiffAt P J 1 U z) :
    letI := G.metric h
    AreaForm.density (S.cappedVol vol) (S.fromSurface ∘ U) z = AreaForm.density vol U z := by
  let _ := G.metric h
  have hp : U z ∈ S.fromSurface.source := by rwa [S.from_surface_source]
  have hf := (S.surface_smooth.contMDiffAt
    (S.fromSurface.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  unfold AreaForm.density
  rw [mfderiv_comp z hf (hu.mdifferentiableAt one_ne_zero)]
  exact S.cappedVol_surface vol hz (fun i => mfderiv P J U z (axes i))

end Comparison

end BKP.Tube.System
