module

public import BKP.Singular
public import BKP.Assembly
public import Mathlib.Topology.EMetricSpace.PathLength
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# 候选主定理的量词与几何对象

这个文件给出要核验的命题。定义一个命题不构成它的证明。
曲面的第一同调使用 Singular.lean 的连续奇异单形模型。
长度由 Mathlib 的 Path.length 定义，包括取上确界时的任意细分。
-/

@[expose] public noncomputable section
namespace BKP
open scoped Bundle ContDiff ENNReal
open Set unitInterval MeasureTheory Bundle Manifold
open Singular

abbrev F₂ := ZMod 2
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 周期为 1 的参数圆上的短弧长度，包含跨过 0 与 1 的弧。 -/
def circleGap (s t : I) : ℝ :=
  min |(s : ℝ) - t| (1 - |(s : ℝ) - t|)

/-- 用局部距离极小刻画常速闭测地线。接缝附近也要求局部极小，排除首尾成角。
要求有限正长度，以免扩展实数的无穷大在 toReal 下变成 0。 -/
structure ClosedGeodesic (X : Type*) [MetricSpace X] where
  base : X
  path : Path base base
  rectifiable : path.length ≠ ⊤
  positive : 0 < path.length
  localMin : ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, circleGap s t < δ →
    dist (path s) (path t) = path.length.toReal * circleGap s t

def ClosedGeodesic.len {X : Type*} [MetricSpace X] (γ : ClosedGeodesic X) : ℝ :=
  γ.path.length.toReal

theorem ClosedGeodesic.len_pos {X : Type*} [MetricSpace X] (γ : ClosedGeodesic X) :
    0 < γ.len := ENNReal.toReal_pos γ.positive.ne' γ.rectifiable

/-- Mathlib 的二维 Hausdorff 测度定义用直径的平方。平面圆盘面积除以直径平方
得到 π/4，故采用这个归一化的二维 Hausdorff 面积。 -/
def surfaceArea (X : Type*) [MetricSpace X] : ℝ := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  exact (Real.pi / 4) * (μH[2] (univ : Set X)).toReal

def modTwoRank (X : Type*) [TopologicalSpace X] : ℕ :=
  Module.finrank F₂ (H1 F₂ X)

/-- 同一批闭测地线须同时满足基的条件与长度乘积条件。 -/
def HasShortBasis (R : Type) [CommRing R] (X : Type*) [MetricSpace X] (b : ℕ)
    (C : ℝ) : Prop :=
  ∃ γ : Fin b → ClosedGeodesic X,
    (∃ B : Module.Basis (Fin b) R (H1 R X), ∀ i, B i = loopClass R (γ i).path) ∧
    (∏ i, (γ i).len) ^ ((b : ℝ)⁻¹) ≤ C * Real.sqrt (surfaceArea X / b)

/-- 式 (1) 的模二部分。这里的量词只要求曲面本身的条件，不附加图或树的存在性。
没有边界来自采用整个欧氏平面作为流形模型。 -/
def SurfaceClaim : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) M],
    0 < modTwoRank M →
      HasShortBasis F₂ M (modTwoRank M) (64 * L (modTwoRank M))

/-- BKP 猜想 1.6 / 3.2 的 b ≥ 2 版本，使用一般的自然对数常数。 -/
def BKPClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) M],
    2 ≤ modTwoRank M →
      HasShortBasis F₂ M (modTwoRank M) (c * Real.log (modTwoRank M))

/-- 这项推论只完成常数换算，前提是式 (1) 对所有曲面都成立。 -/
theorem claim_implies_bkp (h : SurfaceClaim) : BKPClaim := by
  refine ⟨185, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ _ _ hb
  obtain ⟨γ, hg, hlen⟩ := h M (by omega)
  exact ⟨γ, hg, hlen.trans (mul_le_mul_of_nonneg_right
    (log_conversion hb).le (Real.sqrt_nonneg _))⟩

end BKP
