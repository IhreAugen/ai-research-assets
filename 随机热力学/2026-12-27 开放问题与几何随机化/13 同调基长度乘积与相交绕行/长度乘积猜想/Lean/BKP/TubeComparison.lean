module
public import BKP.TubeAtlas
public import Mathlib.Topology.Connected.HausdorffMeasure

/-!
# 封帽曲面上的比较度量

比较作用在切向量的长度平方上。给定光滑度量后，取它内在的
黎曼距离。由道路连通性排除无穷距离，原有拓扑按定义保留。
-/

@[expose] public noncomputable section
open scoped Classical Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open Topology BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

namespace System
variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

variable [Nonempty M]

/-- 闭帽侧含赤道，原曲面侧在切缝外比较。 -/
structure Comparison where
  g : Bundle.ContMDiffRiemannianMetric J₀ ∞ Plane
    (fun x : S.Capped => TangentSpace J₀ x)
  body : letI : RiemannianBundle (fun x : S.Capped => TangentSpace J₀ x) :=
           ⟨g.toRiemannianMetric⟩
         ∀ (x : M), x ∈ Seam.space A → ∀ v : TangentSpace J₀ x,
           ‖v‖^2 ≤ ‖mfderiv J₀ J₀ S.fromSurface x v‖^2 ∧
           ‖mfderiv J₀ J₀ S.fromSurface x v‖^2 ≤ 21/20 * ‖v‖^2
  cap : letI : RiemannianBundle (fun x : S.Capped => TangentSpace J₀ x) :=
          ⟨g.toRiemannianMetric⟩
        ∀ (a : S.Side) (p : Point), rad p ≤ 1 → ∀ v : Point,
          S.conformal a p ^ 2 * Polar.sq v ≤ ‖mfderiv J₂ J₀ (S.attach a) p v‖^2 ∧
          ‖mfderiv J₂ J₀ (S.attach a) p v‖^2 ≤ 21/20 * (S.conformal a p ^ 2 * Polar.sq v)

namespace Comparison
variable {S : System A} (G : S.Comparison)

abbrev bundle : RiemannianBundle (fun x : S.Capped => TangentSpace J₀ x) :=
  ⟨G.g.toRiemannianMetric⟩

theorem smooth :
    letI := G.bundle
    IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : S.Capped => TangentSpace J₀ x) := by
  let _ := G.bundle
  infer_instance

variable [CompactSpace M]

abbrev metric (h : PathConnectedSpace S.Capped) : MetricSpace S.Capped :=
  letI := G.bundle
  letI := G.smooth
  letI := h
  letI : EMetricSpace S.Capped := EMetricSpace.ofRiemannianMetric J₀ S.Capped
  EMetricSpace.toMetricSpace (fun x y => isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))

theorem metric_is (h : PathConnectedSpace S.Capped) :
    letI := G.bundle
    letI := G.metric h
    IsRiemannianManifold J₀ S.Capped := by
  let _ := G.bundle
  let _ := G.metric h
  exact ⟨fun _ _ => rfl⟩

end Comparison
end System
end BKP.Tube
