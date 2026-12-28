module

public import BKP.Calibration
public import BKP.Seams
public import BKP.SmoothGeometry

/-!
# 厚曲面和短缝补集，无额外局部几何输入

切开之前的曲面和封帽以后的曲面都可直接调用以下结论。
闭路同调类、曲面面积和主目标使用相同定义。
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

open Singular
variable [CompactSpace M]

/-- 若模二同调收缩长度达到面积与秩确定的自然尺度，则原主界以常数 33 成立。 -/
theorem thick_surface [ConnectedSpace M] (hb : 0 < modTwoRank M)
    (hs : ∀ (x : M) (p : Path x x), loopClass F₂ p ≠ 0 →
      ENNReal.ofReal (Real.sqrt (surfaceArea M / modTwoRank M)) ≤ p.length) :
    HasShortBasis F₂ M (modTwoRank M) (33 * L (modTwoRank M)) :=
  short_basis_thick (Diagonal.diagonal_C2 M) hb hs

/-- 引理 9 的未缩放形式，便于直接用于封帽后面积为 B 的曲面。 -/
theorem surface_core [Nonempty M] (hs : UnitSystole M) (hq : 0 < modTwoRank M) :
    LoopBasisWithin M (modTwoRank M)
      ((32 * surfaceArea M + modTwoRank M) * L (modTwoRank M)) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact Ball.core_of_diagonal (Diagonal.diagonal_C2 M) hs hq

theorem surface_short_graph [Nonempty M] (hs : UnitSystole M) (hq : 0 < modTwoRank M) :
    Nonempty (Segments.ShortCore M (ENNReal.ofReal ((32 * surfaceArea M + modTwoRank M) / 2))) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact Ball.embedded_of_diagonal (Diagonal.diagonal_C2 M) hs hq

theorem Seam.MaxSystem.short_in_complement {A : Finset (Seam.Loop M)}
    (h : Seam.MaxSystem A) {x : ↥(Seam.space A)} (p : Path x x) (hp : p.length < 1) :
    induced F₂ (Seam.into (Seam.space A)) (loopClass F₂ p) ∈ Seam.span A :=
  h.short_class (Diagonal.diagonal_smooth M) (Seam.space_open A) Set.Subset.rfl p hp

end BKP
