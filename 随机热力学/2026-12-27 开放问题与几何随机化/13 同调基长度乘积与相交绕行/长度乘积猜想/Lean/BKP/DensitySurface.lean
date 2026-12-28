module

public import BKP.DensityUnity
public import BKP.SurfaceBounds

/-!
# 用通常的黎曼面积积分表述长度乘积定理

无重叠版本用 chartArea，即在各参数块上积分坐标切向量的 Gram 行列式
平方根。允许重叠的版本用 weightedArea，即在每张图上额外乘以从属
单位分解的相应项。两种输入都不要求另证积分值或可积性。
exists_smooth_cells 和 exists_subordinate 分别给出分块和单位分解的存在性。
-/

@[expose] public noncomputable section

open Set Manifold Bundle BKP.Coarea BKP.Density BKP.Singular
open scoped Bundle ContDiff

namespace BKP

local notation "J" => 𝓘(ℝ, Plane)

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold J ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X]
  {ι : Type*} [Fintype ι] {C : ι → Patch X} {s : ι → Set Point} {b : ℕ}

/-- 任意有限可测分块，模二基，自然对数版本。 -/
theorem bkp_product_gram (h : Cells C s) (hr : modTwoRank X = b) (hb : 2 ≤ b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log b) ^ b *
        (chartArea C s / b) ^ ((b : ℝ) / 2) := by
  rw [h.area]
  exact bkp_product hr hb

/-- 可定向时，积分面积上界对应的同一组测地线同时给出整数和模二基。 -/
theorem product_integral_gram (h : Cells C s) (ho : SurfaceOrientable X)
    (hr : modTwoRank X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ X), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (chartArea C s / b)^((b:ℝ)/2) := by
  rw [h.area]
  exact product_integral ho hr hb

/-- 任意光滑从属单位分解，模二基。 -/
theorem bkp_product_weighted (χ : SmoothPartitionOfUnity ι J X)
    (h : χ.IsSubordinate (fun i ↦ (C i).e.target)) (hr : modTwoRank X = b) (hb : 2 ≤ b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log b) ^ b *
        (weightedArea C (fun i ↦ ⇑(χ i)) / b) ^ ((b : ℝ) / 2) := by
  rw [area_smooth_partition C χ h]
  exact bkp_product hr hb

/-- 任意光滑从属单位分解，同一组整数和模二基。 -/
theorem product_integral_weighted (χ : SmoothPartitionOfUnity ι J X)
    (h : χ.IsSubordinate (fun i ↦ (C i).e.target)) (ho : SurfaceOrientable X)
    (hr : modTwoRank X = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ X), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b *
        (weightedArea C (fun i ↦ ⇑(χ i)) / b)^((b:ℝ)/2) := by
  rw [area_smooth_partition C χ h]
  exact product_integral ho hr hb

end BKP
