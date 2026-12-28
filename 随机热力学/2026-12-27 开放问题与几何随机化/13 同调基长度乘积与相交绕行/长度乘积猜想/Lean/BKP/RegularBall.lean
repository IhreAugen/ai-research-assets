module

public import BKP.LevelHits
public import BKP.SardLine
public import BKP.Intersection
public import BKP.Thick
public import BKP.CoareaSurface

/-!
# 引理 8 的交点与面积

在整圈的两侧局部标记上构造奇异同调泛函，沿半圈用一维 Sard 引理选取
正则值。这里把这些结论接到真实水平分支的长度及共面积公式上。
-/

@[expose] public noncomputable section
namespace BKP.Ball
open Set MeasureTheory Filter unitInterval Singular
open scoped ENNReal Topology

variable {X ι : Type*} [MetricSpace X]
variable {γ : ClosedGeodesic X} {f g : X → ℝ} {t : ℝ}

/-- 一维 Sard 仅需 f 沿 γ 可微。水平集本身的正则性在 hlevel 中另行使用。 -/
theorem ae_sections (S : Intersection.Sides (range γ.path) ι)
    (hi : InjOn γ.path (Iio 1)) (hf : Continuous f)
    (hd : ∀ u ∈ Icc (0:ℝ) 2, DifferentiableAt ℝ (trace γ f) u)
    (hlevel : ∀ᵐ t : ℝ, Nonempty (LevelCurves f t))
    (c : I) :
    ∀ᵐ t : ℝ, f (γ.path c) < t →
      (∀ a, circleGap c a = 1/2 → t < f (γ.path a)) →
      ∃ D : SectionData γ c f t, Coarea.SimpleSection D := by
  filter_upwards [ae_regularOn hd, hlevel] with t hr hl
  obtain ⟨D⟩ := hl
  exact fun h₀ h₁ => D.section_exists hf hr (S.evenHits D hi hf hr) h₀ h₁

variable [MeasurableSpace X] [BorelSpace X]

/-- 距离光滑化在一条基圈上的输入。在每个同时正则的水平上，要求有
有限简单闭路参数化。没有横截性、交点计数、周长积分或球面积界。 -/
structure Approximation (γ : ClosedGeodesic X) (c : I) (ε : ℝ) where
  f : X → ℝ
  g : X → ℝ
  cont : Continuous f
  along : ∀ u ∈ Icc (0:ℝ) 2, DifferentiableAt ℝ (trace γ f) u
  atlas : Coarea.Atlas (areaMeasure X) μH[1] f g
  near : ∀ y, |f y - dist (γ.path c) y| < ε
  grad : ∀ᵐ x ∂areaMeasure X, g x ≤ 1 + ε
  curves : ∀ t, (∀ x, f x = t → g x ≠ 0) → Nonempty (LevelCurves f t)

variable [IsFiniteMeasure (areaMeasure X)] [SecondCountableTopology X]

def Approximation.slices (S : Intersection.Sides (range γ.path) ι) {c : I} {ε : ℝ}
    (A : Approximation γ c ε) (hi : InjOn γ.path (Iio 1)) :
    Slices (areaMeasure X) γ c ε := by
  apply Coarea.toSlices A.atlas A.near A.grad
  apply ae_sections S hi A.cont A.along _ c
  filter_upwards [A.atlas.regular_ae] with t ht
  apply A.curves t
  intro x hx
  have hm : x ∈ Coarea.regular A.g ∩ Coarea.level A.f t := by
    rw [ht]
    exact hx
  exact hm.1

/-- 使用与主目标相同的面积规范，从局部坐标给出全部积分输入。 -/
def Approximation.of_coordinates (c : I) {ε : ℝ} (hf : Continuous f)
    (hd : ∀ u ∈ Icc (0:ℝ) 2, DifferentiableAt ℝ (trace γ f) u)
    (hg : Measurable g) (hn : volume (f '' {x | g x = 0}) = 0)
    (hc : ∀ x ∈ Coarea.regular g, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      Nonempty (Coarea.Coordinates f g U))
    (ha : ∀ y, |f y - dist (γ.path c) y| < ε)
    (hl : ∀ᵐ x ∂areaMeasure X, g x ≤ 1 + ε)
    (hsec : ∀ t, (∀ x, f x = t → g x ≠ 0) → Nonempty (LevelCurves f t)) :
    Approximation γ c ε := by
  refine ⟨f,g,hf,hd,?_,ha,hl,hsec⟩
  rw [areaMeasure, ← Coarea.area_measure]
  exact Coarea.Atlas.of_coordinates hf.measurable hg hn hc

theorem sliceable_of_levels (S : Intersection.Sides (range γ.path) ι)
    (hh : ∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) (c : I)
    (approx : ∀ ε : ℝ, 0 < ε → Nonempty (Approximation γ c ε)) :
    Sliceable (areaMeasure X) γ c := by
  intro ε he
  obtain ⟨A⟩ := approx ε he
  exact ⟨A.slices S (Intersection.simple_of_halves γ hh)⟩

section ThickCore
variable [CompactSpace X] [ChartedSpace Plane X] [Nonempty X]

/-- 逐点坐标和正则水平数据足以恢复引理 9 中的真实面积和常数 32。
两侧标记可随着闭测地线变化，不要求整条圈有统一的左右定向。 -/
theorem core_from_levels (hi : Intrinsic X) (hs : UnitSystole X) (hq : 0 < modTwoRank X)
    (data : ∀ γ : ClosedGeodesic X, loopClass F₂ γ.path ≠ 0 →
      (∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) →
      Nonempty (Intersection.Sides (range γ.path) ι) ∧
      ∀ c ε, 0 < ε → Nonempty (Approximation γ c ε)) :
    LoopBasisWithin X (modTwoRank X)
      ((32 * surfaceArea X + modTwoRank X) * L (modTwoRank X)) := by
  rw [← areaMeasure_univ]
  apply core_from_slices hi hs hq
  intro γ hn hh c
  obtain ⟨⟨S⟩,h⟩ := data γ hn hh
  exact sliceable_of_levels S hh c (h c)

end ThickCore

end BKP.Ball
