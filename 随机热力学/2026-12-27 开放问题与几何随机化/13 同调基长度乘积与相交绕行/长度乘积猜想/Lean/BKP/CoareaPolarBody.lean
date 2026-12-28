module

public import BKP.CoareaPolarCap

/-!
# 底面上的局部投影与全曲面上的局部伸缩界

利用实际剪开曲面的开嵌入，把底面上每张图同时看作封帽面的图。
比较微分的链式法则给出底面速度控制。与闭帽比较合并后，径向投影满足
树长估计的逐点假设。闭底面的端点估计允许路径在任意时刻接触赤道。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

variable [Nonempty M] [CompactSpace M]

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)

/-- 底面上一张任意 C¹ 图提升到拼接曲面。 -/
def lifted (C : Patch M) :
    letI := G.metric h
    Patch S.Capped :=
  letI := G.metric h
  ⟨C.e.trans S.fromSurface,
    (S.surface_smooth.of_le (by simp)).comp
      (C.forward.mono (fun _ hs ↦ hs.1)) (fun _ hs ↦ hs.2),
    C.backward.comp ((S.surface_smooth_symm.of_le (by simp)).mono (fun _ hs ↦ hs.1))
      (fun _ hs ↦ hs.2)⟩

theorem lifted_square (C : Patch M) {p : Point}
    (hp : p ∈ C.e.source) (hs : C.e p ∈ S.fromSurface.source) (v : Point) :
    letI := G.bundle
    letI := G.metric h
    (C.form p).square v.1 v.2 ≤ ((G.lifted h C).form p).square v.1 v.2 ∧
      ((G.lifted h C).form p).square v.1 v.2 ≤ 21/20 * (C.form p).square v.1 v.2 := by
  let _ := G.bundle
  let _ := G.metric h
  have hu : MDifferentiableAt J J S.fromSurface (C.e p) :=
    (S.surface_smooth.contMDiffAt (S.fromSurface.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)
  have hd : ‖mfderiv P J (G.lifted h C).e p v‖ =
      ‖mfderiv J J S.fromSurface (C.e p) (mfderiv P J C.e p v)‖ := by
    change ‖mfderiv P J (S.fromSurface ∘ C.e) p v‖ = _
    rw [mfderiv_comp p hu (C.diff hp)]
    rfl
  rw [← C.square hp v, ← (G.lifted h C).square ⟨hp,hs⟩ v,hd]
  exact G.body _ (by rwa [← S.from_surface_source]) _

theorem open_control (x : ↥(Seam.space A)) :
    letI := G.metric h
    ControlAt S.radial (fun y ↦ ENNReal.ofReal (S.poleWeight y)) (S.put x) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  obtain ⟨C,hx,hf,hb⟩ := Motion.smooth_chart x.val
  let p := C.e.symm x.val
  have hp : p ∈ C.e.source := C.e.map_target hx
  have he : C.e p = x.val := C.e.right_inv hx
  have hs : C.e p ∈ S.fromSurface.source := by rw [S.from_surface_source,he]; exact x.property
  have hm : p ∈ (G.lifted h C).e.source := ⟨hp,hs⟩
  have hid : (G.lifted h C).e p = S.put x := by
    change S.fromSurface (C.e p) = _
    rw [he,S.from_surface_apply]
    rfl
  have hu : DiffeoAt C.e p :=
    ⟨hf.contMDiffAt (C.e.open_source.mem_nhds hp), C.e,hp,EventuallyEq.rfl,
      hb.contMDiffAt (C.e.open_target.mem_nhds (C.e.map_source hp))⟩
  have hl : Polar.Stretch (G.lifted h C) S.radial p 1 := by
    apply Polar.base_stretch hu
    · intro v
      rw [C.square hp]
      exact (G.lifted_square h C hp hs v).1
    filter_upwards [(G.lifted h C).e.open_source.mem_nhds hm] with z hz
    have hz' : C.e z ∈ S.fromSurface.source := hz.2
    rw [S.from_surface_source] at hz'
    exact congrArg S.radial (S.from_surface_apply ⟨C.e z,hz'⟩)
  have hn := S.bottom_off (S.put_bottom x)
  have hc := S.poleWeight_cont hn
  rw [← hid] at hc ⊢
  have hw := S.poleWeight_put x
  rw [← hid] at hw
  rw [← hw] at hl
  exact hl.control hm hc (by rw [hw]; exact zero_lt_one)

/-- 穿孔径向投影所需的局部控制，在开底面、赤道和穿孔帽内同时成立。 -/
theorem radial_control (hs : S.Framed) :
    letI := G.metric h
    ∀ x ∉ S.poles, ControlAt S.radial (fun y ↦ ENNReal.ofReal (S.poleWeight y)) x := by
  intro x hx
  cases x with
  | base u => exact G.open_control h u
  | disk a p =>
    rw [← S.attach_disk a p.val p.property] at hx ⊢
    exact G.cap_control h hs a ((S.attach_off a (S.patch_mem a p.property)).mp hx) p.property

theorem bottom_control (hs : S.Framed) {x : S.Capped} (hx : x ∈ S.bottom) :
    letI := G.metric h
    ControlAt S.radial (fun _ ↦ 1) x := by
  intro c hc
  obtain ⟨V,K,ho,hv,hl,hu⟩ := G.radial_control h hs x (S.bottom_off hx) c hc
  refine ⟨V,K,ho,hv,hl,fun _ _ ↦ ?_⟩
  simpa [S.poleWeight_bottom hx] using hu x hv

/-- 闭底面路径可沿赤道走动；长度比较仍以整条路径为单位。 -/
theorem bottom_length (hs : S.Framed) {x y : S.Capped} (q : Path x y)
    (hq : range q ⊆ S.bottom) :
    letI := G.metric h
    edist (S.project x) (S.project y) ≤ q.length := by
  let _ := G.metric h
  let _ := borel S.Capped
  let _ : BorelSpace S.Capped := ⟨rfl⟩
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hx : x ∈ S.bottom := hq ⟨0,q.source⟩
  have hy : y ∈ S.bottom := hq ⟨1,q.target⟩
  rw [← S.radial_bottom hx,← S.radial_bottom hy]
  exact Polar.endpoint_le q (fun _ hz ↦ G.bottom_control h hs (hq hz))

end Comparison
end BKP.Tube.System
