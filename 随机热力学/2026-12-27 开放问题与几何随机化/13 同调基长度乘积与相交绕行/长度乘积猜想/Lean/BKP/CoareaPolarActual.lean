module

public import BKP.CoareaPolarInteger
public import BKP.TubeOrientation
public import BKP.CapCrossings

/-!
# 实际封帽面上的整数投影

给定最大允许缝组、原曲面的定向、实际度量树与图消元结果。
封帽面的定向、单位模二收缩长、极点表、穿孔投影、局部读数、
短圈分离及全部方向选择均在此消去，无需外加几何输入。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

open BKP.Singular BKP.Intersection BKP.Coarea.Oriented BKP.Coarea.Motion

variable [Nonempty M] [CompactSpace M] {k l : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  [MeasurableSpace S.Capped] [BorelSpace S.Capped]

theorem integral_rows (hs : S.Framed) (ha : Seam.MaxSystem A) (ho : SurfaceOrientable M)
    (L : Labelling S k l) (hk : 0 < k) :
    letI := G.metric h
    ∀ {T : Terminals S.Capped (2*k)}, T.p = S.pole ∘ L.code →
      ∀ {Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles}, Geometry Z →
      ∀ P : Output Z firstSide secondSide (toll L),
        ∃ β, Nonempty (IntegralRows L.alpha β (edgeCost Z (toll L) ∘ P.mark)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  intro T ht Z E P
  obtain ⟨vol,hne,hcont⟩ := G.orientable h ho
  have hv : Oriented.Orientation vol := ⟨hne,hcont⟩
  have hY : UnitSystole S.Capped :=
    (G.common h).unit ha riemannian_intrinsic (G.lift_all h hs F₂)
  have hp : T.p ∘ firstSide = L.plusPole := by
    rw [ht]
    exact funext fun i ↦ congrArg S.pole (L.code_first i)
  have hn : T.p ∘ secondSide = L.minusPole := by
    rw [ht]
    exact funext fun i ↦ congrArg S.pole (L.code_second i)
  have hr : range (Sum.elim (T.p ∘ firstSide) (T.p ∘ secondSide)) =
      (S.poles : Set S.Capped) := by rw [hp,hn,L.double_range ho]
  have hi : Injective (Sum.elim (T.p ∘ firstSide) (T.p ∘ secondSide)) := by
    rw [hp,hn]
    exact L.double_injective
  have hc := G.radial_control h hs
  have hρ : ContinuousOn S.radial (range (Sum.elim (T.p ∘ firstSide) (T.p ∘ secondSide)))ᶜ := by
    rw [hr]
    exact Geometry.continuous_off hc
  have ht₁ (i) : Polar.Traces S.radial ((T.p ∘ firstSide) i) (S.rimLoop (L.plus i)) := by
    rw [hp]
    exact G.traces h _
  have ht₂ (i) : Polar.Traces S.radial ((T.p ∘ secondSide) i) (S.rimLoop (L.minus i)) := by
    rw [hn]
    exact G.traces h _
  obtain ⟨d,hd⟩ := differences hv hi hρ (L.independent_integer ho ha.1)
    ht₁ ht₂ L.winds_plus L.winds_minus
  let o := T.p (firstSide (⟨0,hk⟩ : Fin k))
  have hom : o ∈ S.poles := by
    change o ∈ (S.poles : Set S.Capped)
    rw [← hr]
    exact ⟨.inl ⟨0,hk⟩,rfl⟩
  have hw (x) (hx : x ∉ S.poles) : 1 ≤ ENNReal.ofReal (S.poleWeight x) :=
    ENNReal.one_le_ofReal.mpr (S.poleWeight_ge_one hx)
  have hα (i) : (L.alpha i).2.length = ENNReal.ofReal (toll L i) :=
    (ENNReal.ofReal_toReal (L.dbl i).val.finite).symm
  have hsmall (i) : toll L i ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (ha.1.short _ (L.dbl i).property).le).trans_eq ENNReal.toReal_one
  exact E.integral_selection hv hom rfl S.poleWeight_meas.ennreal_ofReal hw hc hY hr hi hd
    hsmall hα P

end Comparison
end BKP.Tube.System
