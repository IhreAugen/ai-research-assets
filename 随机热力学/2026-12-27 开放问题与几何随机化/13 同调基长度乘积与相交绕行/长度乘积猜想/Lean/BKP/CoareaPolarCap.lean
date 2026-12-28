module

public import BKP.CoareaPolarLipschitz
public import BKP.CoareaPolarProject
public import BKP.CapContract
public import BKP.TubeComparison

/-!
# 封帽比较度量的闭帽估计

直接使用实际光滑图及其拉回比较。包括任意闭帽内路径的赤道端点下界，
圆盘投影的局部伸缩估计，以及普通与加权的面积估计。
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

/-- 实际光滑坐标图作为测度与长度计算所使用的参数图。 -/
def capPatch (a : S.Side) :
    letI := G.metric h
    Patch S.Capped :=
  letI := G.metric h
  ⟨S.attach_chart a, (S.attach_smooth a).of_le (by simp),
    (S.attach_smooth_symm a).of_le (by simp)⟩

theorem inside (a : S.Side) :
    letI := G.metric h
    Polar.Inside (G.capPatch h a) 1 :=
  letI := G.metric h
  ⟨⟨S.attach_smooth a, S.attach_smooth_symm a⟩,zero_lt_one, fun _ hp ↦ S.patch_mem a hp⟩

theorem lower (a : S.Side) :
    letI := G.bundle
    letI := G.metric h
    Polar.Lower (G.capPatch h a) (S.radius a) := by
  let _ := G.bundle
  let _ := G.metric h
  intro p hp v
  rw [← (G.capPatch h a).square ((G.inside h a).sub hp) v,
    Polar.factor, Polar.sq_rad]
  exact (G.cap a p hp v).1

theorem upper (a : S.Side) :
    letI := G.bundle
    letI := G.metric h
    Polar.Upper (G.capPatch h a) (S.radius a) (21/20) := by
  let _ := G.bundle
  let _ := G.metric h
  intro p hp v
  rw [← (G.capPatch h a).square ((G.inside h a).sub hp) v,
    Polar.factor, Polar.sq_rad, mul_assoc]
  exact (G.cap a p hp v).2

/-- 与实际曲面使用的相位及圆周长匹配，无需 q 有正则穿越性质。 -/
theorem hemisphere (a : S.Side) {x y : S.Capped} (hx : x ∈ frontier (S.hat a))
    (hy : y ∈ frontier (S.hat a)) (q : Path x y) (hq : range q ⊆ closure (S.hat a)) :
    letI := G.metric h
    ENNReal.ofReal (shortArc (S.circ a.val.1) (S.phase a x) (S.phase a y)) ≤ q.length := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  have ha := (G.lower h a).short_arc_closure (S.radius_pos _) (G.inside h a)
    (u := S.phase a x) (v := S.phase a y) (S.phase_on _ hx) (S.phase_on _ hy) q hq
  rw [radius, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)] at ha
  exact ha

theorem cap_stretch (hs : S.Framed) (a : S.Side) {p : Point}
    (hp : 0 < rad p) (hu : rad p ≤ 1) :
    letI := G.bundle
    letI := G.metric h
    Polar.Stretch (G.capPatch h a) S.radial p (Polar.weight (rad p)) := by
  let _ := G.bundle
  let _ := G.metric h
  have h₁ : rad (Polar.push p) = 1 := (Polar.rad_push hp).trans (max_eq_left hu)
  have ha := S.ann_diffeo a (p := Polar.push p) (by rw [h₁]; norm_num)
    (by simpa [h₁] using S.pos)
  apply (G.lower h a).push_stretch hp hu ha
  · intro v
    rw [S.ann_match hs a h₁,conformal,← rad_sq,h₁]
    ring
  filter_upwards [(S.patch_open a).mem_nhds (S.patch_mem a hu),
    rad_cont.continuousAt.eventually (lt_mem_nhds hp)] with z hz hz'
  exact S.radial_attach a hz hz'

theorem cap_control (hs : S.Framed) (a : S.Side) {p : Point}
    (hp : 0 < rad p) (hu : rad p ≤ 1) :
    letI := G.metric h
    ControlAt S.radial (fun y ↦ ENNReal.ofReal (S.poleWeight y)) (S.attach a p) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  have hm := S.patch_mem a hu
  have hn := (S.attach_off a hm).mpr hp
  have hh := G.cap_stretch h hs a hp hu
  have he := S.poleWeight_attach a hm
  rw [min_eq_right hu] at he
  rw [← he] at hh
  exact hh.control (w := S.poleWeight) hm (S.poleWeight_cont hn)
    (zero_lt_one.trans_le (S.poleWeight_ge_one hn))

section Area

variable [MeasurableSpace S.Capped] [BorelSpace S.Capped]

theorem cap_area (a : S.Side) :
    letI := G.metric h
    μHE[2] (S.attach a '' Disc) ≤
      ENNReal.ofReal (21/20 * (S.circ a.val.1 ^ 2 / (2 * π))) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  have ha := (G.upper h a).total (by norm_num) (G.inside h a)
  rw [radius,mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)] at ha
  exact ha

theorem weighted_cap_area (a : S.Side) :
    letI := G.metric h
    (∫⁻ y in S.attach a '' Disc, ENNReal.ofReal (S.poleWeight y) ∂μHE[2]) ≤
      ENNReal.ofReal (21/20 * (S.circ a.val.1 ^ 2 / 4)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  have he (p : Point) (hp : p ∈ Polar.closedDisk 1) :
      ENNReal.ofReal (S.poleWeight ((G.capPatch h a).e p)) =
      ENNReal.ofReal (Polar.weight (Polar.rad p)) := by
    change ENNReal.ofReal (S.poleWeight (S.attach a p)) = _
    rw [S.poleWeight_attach a (S.patch_mem a hp), min_eq_right (show rad p ≤ 1 from hp)]
    rfl
  have ha := (G.upper h a).weighted (by norm_num) (G.inside h a)
    S.poleWeight_meas.ennreal_ofReal he
  rw [radius,mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)] at ha
  exact ha

end Area
end Comparison
end BKP.Tube.System
