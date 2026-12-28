module

public import BKP.CanonicalSurface
public import BKP.SingleSignPair

/-!
# 由光滑黎曼张量给出的正一交数结论

在原流形上直接读出正亏格、定向、单交点、两根切向量以及长度乘积。
所有距离均来自张量，所用的两个交形式分别取整系数与模二系数。
-/

@[expose] public noncomputable section

namespace BKP.CanonicalSurface

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)


variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

/-- 在给定的原始拓扑上选取一个定向，得到只横截一次且有向交数为正一的闭测地线。
若要指定任意一个二形式作为定向，可直接使用 BKP.bkp_unit_pair。 -/
theorem unit_pair (ho : Orientable M) {g : ℕ} (hg : 0 < g) (hr : surfaceGenus M = g) :
    letI := metric M
    letI := metric_is M
    let V := SignedVolume.choose ((orientable_iff M).mp ho)
    ∃ (c d : ClosedGeodesic M) (x : M) (s t : I) (v w : TangentSpace J x),
      Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧ c.path s = x ∧ d.path t = x ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0 ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run d t 1) w 0 ∧
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ LinearIndependent ℝ ![v,w] ∧
      surfaceForm M (loopClass F₂ c.path) (loopClass F₂ d.path) = 1 ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) = 1 ∧
      c.len * d.len ≤ 64^2 * L (2*g)^2 * (surfaceArea M / (2*(g:ℝ))) ∧
      c.len * d.len ≤ (131 * Real.log (2*(g:ℝ)))^2 * (surfaceArea M / g) := by
  let _ := metric M
  let _ := metric_is M
  have hb := genus_check M ho
  rw [hr] at hb
  exact bkp_unit_pair (SignedVolume.choose ((orientable_iff M).mp ho)) hg hb

end BKP.CanonicalSurface
