module
public import BKP.EdgeDual
public import BKP.SignedCap
public import BKP.CapApplied

/-!
# 有向厚核及其提升

在封帽曲面上先取整数图基。将同一族闭路提升回原曲面时，
记录封帽交数矩阵的行列式为单位。粘回后的矩阵由 core_pair 核对。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Singular BKP.Intersection BKP.CoreIntegral BKP.Segments BKP.Graph
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.EdgeDual

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000

open BKP.Lattice BKP.Seam
variable {M Y : Type*} [MetricSpace M] [MetricSpace Y]

lemma det_unit {X ι : Type*} [AddCommGroup X] [Module ℤ X] [Fintype ι] [DecidableEq ι]
    {B : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} {v : ι → X} (b : Module.Basis ι ℤ X)
    (h : IsUnit (intersections B v).det) : IsUnit (intersections B b).det := by
  rw [← intersections_eq b B v,Matrix.det_mul,Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

variable [ChartedSpace Plane M] [ChartedSpace Plane Y]
  [IsManifold J ∞ Y] [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun y : Y => TangentSpace J y)]
  [IsRiemannianManifold J Y] [CompactSpace Y] [Nonempty Y]
  {A : Finset (Seam.Loop M)} {j : C(↥(Seam.space A),Y)}

theorem lifted (W : SignedVolume Y) (hc : Components Y)
    (hu : UnitSystole Y) (hl : Lifts j ℤ)
    (hb : 0 < modTwoRank M) (hr : modTwoRank Y ≤ modTwoRank M) :
    ∃ C : Lifted A j ℤ (modTwoRank Y) (total M Y),
      IsUnit (intersections W.form C.basis).det := by
  have hL := L_pos hb
  have hτ : 0 < (modTwoRank M : ℝ) * L (modTwoRank M) := by positivity
  have ha := surfaceArea_pos (M := Y)
  rcases Nat.eq_zero_or_pos (modTwoRank Y) with hz|hq
  · let _ : IsEmpty (Fin (modTwoRank Y)) := Fin.isEmpty_iff.mpr hz
    refine ⟨⟨isEmptyElim,fun i => isEmptyElim i,surface_integral_basis W.orientable,
      fun i => isEmptyElim i,fun i => isEmptyElim i,?_⟩,?_⟩
    · rw [Fintype.sum_empty]
      unfold total
      positivity
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  obtain ⟨Q,s,⟨U⟩⟩ := small_graph W hc hu hq
  have hqL := L_pos hq
  obtain ⟨C⟩ := hl.family hq _ U.loops U.intBasis U.intLoop (by positivity) U.length hτ
  refine ⟨⟨C.x,C.p,C.basis,C.represents,C.rect,?_⟩,det_unit C.basis U.unimodular⟩
  apply C.budget.trans
  unfold total
  exact add_le_add_left (mul_le_mul_of_nonneg_left (L_mono hq hr) (by positivity)) _

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M]

open BKP.Tube

variable {S : Tube.System A} (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  (hs : S.Framed)

include G h hs in
theorem on_caps (V : SignedVolume M) (ha : MaxSystem A) (hb : 0 < modTwoRank M)
    (hc : letI := G.metric h
          Components S.Capped) :
    letI := G.bundle
    letI := G.smooth
    letI := G.metric h
    letI := G.metric_is h
    letI := h
    ∃ C : Lifted A S.put ℤ (modTwoRank S.Capped) (total M S.Capped),
      IsUnit (intersections (G.signedVolume h V).form C.basis).det := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  have hu := (G.common h).unit ha riemannian_intrinsic (G.lift_all h hs F₂)
  have hr := G.reduced_rank h hs ha.1
  exact lifted (G.signedVolume h V) hc hu (G.lift_all h hs ℤ) hb (by omega)

end BKP.EdgeDual
