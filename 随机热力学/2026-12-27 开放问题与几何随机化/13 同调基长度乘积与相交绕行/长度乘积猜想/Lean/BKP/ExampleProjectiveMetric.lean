module

public import BKP.ExampleProjectiveBase
public import BKP.TubeSmoothForm

/-!
# 在实射影平面上选取光滑黎曼张量

正定对称双线性型的集合在各纤维上是凸集。用光滑分割统一粘合局部内积，
再由张量指定黎曼路径距离，整个过程不要求已有背景度量。
-/

@[expose] public noncomputable section

namespace BKP.ExampleProjective

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped LinearAlgebra.Projectivization
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open Tube.Smoothing

local notation "B" => Plane →L[ℝ] Plane →L[ℝ] ℝ

section SmoothMetric
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold J ∞ Y]

def cone (x : Y) : Set (Bil x) :=
  {L | (∀ u v, L u v = L v u) ∧ ∀ v, v ≠ 0 → 0 < L v v}

omit [IsManifold J ∞ Y] in
lemma cone_convex (x : Y) : Convex ℝ (cone x) := by
  intro L hL N hN a b ha hb hab
  constructor
  · intro v w
    change a * L v w + b * N v w = a * L w v + b * N w v
    rw [hL.1,hN.1]
  · intro v hv
    change 0 < a * L v v + b * N v v
    rcases ha.eq_or_lt with h | h
    · rw [← h,zero_add] at hab
      rw [← h,hab,zero_mul,one_mul,zero_add]
      exact hN.2 v hv
    exact add_pos_of_pos_of_nonneg (mul_pos h (hL.2 v hv))
      (mul_nonneg hb (hN.2 v hv).le)

lemma cone_local (x : Y) :
    ∃ W ∈ 𝓝 x, ∃ f : ∀ y : Y, Bil y,
      ContMDiffOn J ((J).prod 𝓘(ℝ,B)) ∞ (fun y => TotalSpace.mk' B y (f y)) W ∧
      ∀ y ∈ W, f y ∈ cone y := by
  have hx : x ∈ (tangent x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hb : x ∈ (bundle x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let c : B := innerSL ℝ
  refine ⟨(bundle x).baseSet ∩ (tangent x).baseSet,
    inter_mem ((bundle x).open_baseSet.mem_nhds hb) ((tangent x).open_baseSet.mem_nhds hx),
    localForm x c, (local_smooth x c).mono inter_subset_left, ?_⟩
  rintro y ⟨hz,hy⟩
  let e := (tangent x).continuousLinearMapAt ℝ y
  have he (u v) : localForm x c y u v = c (e u) (e v) := by
    conv_rhs => rw [← local_coords x c hz]
    unfold e
    rw [coords_apply _ _ _ hy, (tangent x).symmL_continuousLinearMapAt hy,
      (tangent x).symmL_continuousLinearMapAt hy]
  constructor
  · intro u v
    rw [he,he]
    exact real_inner_comm (e v) (e u)
  · intro v hv
    rw [he]
    apply (real_inner_self_pos (x := e v)).mpr
    intro h
    have hinv : (tangent x).symmL ℝ y (e v) = v := by
      unfold e
      rw [(tangent x).symmL_continuousLinearMapAt hy]
    rw [h,map_zero] at hinv
    exact hv hinv.symm

/-- 在 Hausdorff 且 σ 紧的光滑曲面上选取一个黎曼张量。 -/
def makeMetric (Y : Type*) [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold J ∞ Y]
    [SigmaCompactSpace Y] [T2Space Y] :
    Bundle.ContMDiffRiemannianMetric J ∞ Plane (fun y : Y => TangentSpace J y) := by
  apply Classical.choice
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local J (n := ⊤)
    (F_fiber := B) (Bil (X := Y)) cone cone_convex cone_local
  exact ⟨⟨s,fun x => (hs x).1,fun x => (hs x).2,
    fun x => fiber_bounded x (s x) (hs x).2,s.contMDiff⟩⟩

end SmoothMetric

instance tensor : RiemannianBundle (fun x : X => TangentSpace J x) :=
  ⟨(makeMetric X).toRiemannianMetric⟩

instance smooth_tensor :
    IsContMDiffRiemannianBundle J ∞ Plane (fun x : X => TangentSpace J x) :=
  ⟨(makeMetric X).inner,(makeMetric X).contMDiff,fun _ _ _ => rfl⟩

abbrev distance : MetricSpace X := CanonicalSurface.metric X

theorem riemannian :
    letI := distance
    IsRiemannianManifold J X :=
  CanonicalSurface.metric_is X

end BKP.ExampleProjective
