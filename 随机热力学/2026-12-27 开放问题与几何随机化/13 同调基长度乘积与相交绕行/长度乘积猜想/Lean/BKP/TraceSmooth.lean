module

public import BKP.SmoothCoarea
public import BKP.CoareaApprox

/-!
# 沿闭测地线取迹及距离逼近

用引理 7 中的圆周参数，先证按弧长行走时在原点可微，再平移和改变时间单位。
这个证明同时处理参数接缝，不向闭测地线的定义添加光滑性。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter Manifold Bundle unitInterval
open scoped ENNReal Topology NNReal ContDiff Bundle

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

namespace Pair

set_option backward.isDefEq.respectTransparency false in
theorem DiagonalC2.run_mdiff (h : DiagonalC2 M) (γ : ClosedGeodesic M) (s : I) :
    MDifferentiableAt L₁ J (run γ s 1) 0 := by
  let _ : IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J x) := continuous_tensor
  let x := γ.path s
  obtain ⟨V,hV⟩ := h.in_tangent_chart x
  obtain ⟨Q,hQ⟩ := hV.normal_form (local_lower x)
  obtain ⟨v,hv,_⟩ := hQ γ s rfl
  let A := (trivializationAt Plane (fun y : M => TangentSpace J y) x).continuousLinearMapAt ℝ x
  have he : extChartAt J x ∘ run γ s 1 = A ∘ (tangentCoordinates x ∘ run γ s 1) := by
    funext t
    exact (center_id x _).symm
  rw [mdifferentiableAt_iff_target, run_zero]
  refine ⟨(run_continuous γ s _).continuousAt,?_⟩
  change MDifferentiableAt L₁ J (extChartAt J x ∘ run γ s 1) 0
  rw [he,mdifferentiableAt_iff_differentiableAt]
  exact A.differentiableAt.comp 0 hv.differentiableAt

end Pair

namespace Ball

theorem trace_differentiable (h : Pair.DiagonalC2 M) (γ : ClosedGeodesic M)
    {f : M → ℝ} (hf : ContMDiff J L₁ ∞ f) : Differentiable ℝ (trace γ f) := by
  intro u
  let z := AddCircle.equivIco (1:ℝ) 0 (u : AddCircle (1:ℝ))
  let s : I := ⟨z.val,z.property.1,by simpa using z.property.2.le⟩
  have hs : ((s : ℝ) : AddCircle (1:ℝ)) = (u : AddCircle (1:ℝ)) :=
    AddCircle.coe_equivIco (a := 0) (y := (u : AddCircle (1:ℝ)))
  let a : ℝ → ℝ := fun t => γ.len * (t-u)
  have he : trace γ f = (f ∘ Pair.run γ s 1) ∘ a := by
    funext t
    simp only [trace,Function.comp_apply,Pair.run,a,one_mul,
      mul_div_cancel_left₀ _ γ.len_pos.ne',AddCircle.coe_add,hs,AddCircle.coe_sub,add_sub_cancel]
  have hd : MDifferentiableAt L₁ J (Pair.run γ s 1) (a u) := by
    rw [show a u = 0 from by simp [a]]
    exact h.run_mdiff γ s
  have hg : MDifferentiableAt J L₁ f (Pair.run γ s 1 (a u)) :=
    (hf _).mdifferentiableAt (by simp)
  rw [he]
  exact (hg.comp (a u) hd).differentiableAt.comp u (by unfold a; fun_prop)

end Ball

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

namespace Ball

def RegularLevels (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)] : Prop :=
  ∀ (f : M → ℝ), ContMDiff J L₁ ∞ f → ∀ t,
    (∀ x, f x = t → Coarea.slope f x ≠ 0) → Nonempty (LevelCurves f t)

/-- 半弧极小用于控制沿圈的距离。可微性已在上面由沿圈的局部极小性得到。 -/
theorem sliceable_of_regular (h : Pair.DiagonalC2 M) (hc : RegularLevels M)
    (γ : ClosedGeodesic M) (hflat : Intersection.LocallyFlat (range γ.path))
    (hh : ∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) (c : I) :
    let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
    Sliceable (areaMeasure M) γ c := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  intro _ ε hε
  obtain ⟨f,hf,ha,hg,_⟩ := Coarea.Smoothing.ball_distance (areaMeasure M) (γ.path c) hε
  exact ⟨slices_of_smooth hflat hh hf (fun u _ => trace_differentiable h γ hf u) ha hg
    (hc f hf)⟩

end Ball

open Singular

/-- 可求长的水平圆分解与基圈的局部直线图，加上距离平方的局部二阶正则性，
给出引理 9 的厚核基。 -/
theorem Ball.core_of_regular [Nonempty M] (h : Pair.DiagonalC2 M)
    (hc : Ball.RegularLevels M)
    (hl : ∀ γ : ClosedGeodesic M, Pair.Simple γ → Intersection.LocallyFlat (range γ.path))
    (hs : UnitSystole M) (hq : 0 < modTwoRank M) :
    LoopBasisWithin M (modTwoRank M)
      ((32 * surfaceArea M + modTwoRank M) * L (modTwoRank M)) := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  rw [← areaMeasure_univ]
  apply Ball.core_from_slices riemannian_intrinsic hs hq
  intro γ _ hh c
  apply Ball.sliceable_of_regular h hc γ (hl γ ?_) hh c
  exact fun _ ha _ hb he => Intersection.simple_of_halves γ hh
    (show _ ∈ Iio (1:I) from ha.2) (show _ ∈ Iio (1:I) from hb.2) he

namespace Coarea
open BKP.Tree

/-- 引理 4 的扰动半径由树决定。引理 5 对这些半径统一适用。
此处剩余的输入专指横截布置上的移动弧。 -/
theorem tree_of_motion {m : ℕ} (hm : 0 < m) (p : Fin m → M) (hp : Function.Injective p)
    (F : Finset M) {w : M → ℝ} (hw : Measurable w) (hi : Integrable w (areaMeasure M))
    (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x) (hpos : 0 < ∫ x, w x ∂areaMeasure M)
    (motion : ∀ (f : Fin m → M → ℝ), (∀ i, ContMDiff J L₁ ∞ (f i)) →
      ∀ (R : ℝ), 0 < R → ∀ N,
      ∀ s : Fin m → ℝ, (∀ i, s i ∈ Icc (1 : ℝ) 2) →
      ∀ t ∈ Icc (1 : ℝ) 2, InPosition F f R (radius R N / 50) s t →
      ∀ (perm : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ), j ≤ N →
      ∀ i, Nonempty (MovingArcs (fun δ =>
        ((μH[1] : Measure M).withDensity (fun x => ENNReal.ofReal (w x))).real (frontier
          (region (moved f (radius R N / 50) s) perm R t a j i δ))))) :
    ∃ T : Terminals M m, T.p = p ∧
      Nonempty (Construction T ((μH[1] : Measure M).withDensity
        (fun x => ENNReal.ofReal (w x))) (∫ x, w x ∂areaMeasure M) F) := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  let _ : NullSingletonClass (μH[1] : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (zero_lt_one : (0 : ℝ) < 1)
  apply tree_from_local hm p hp F hw hi hn hpos
  intro R N hR
  obtain ⟨f,hf,ha,hb,_⟩ := Smoothing.tree_distances (areaMeasure M) p N hR
  exact ⟨local_of_smooth F hw hn hi hf ha hb (motion f hf R hR N)⟩

end Coarea

end BKP
