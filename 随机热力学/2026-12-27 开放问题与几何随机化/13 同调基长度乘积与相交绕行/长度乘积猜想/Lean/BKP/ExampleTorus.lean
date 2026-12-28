module

public import BKP.ExampleTorusSigned

/-!
# 正秩实例与通用定理的交叉检验

单位方环面 T 是两个单位加法圆的乘积，配由平面平移商图给出的平坦张量。
本文件先给出实例存在性，随后把通用结论直接用于 T。
精确答案由前面的提升、绕数和显式坐标闭测地线独立得到。

* actual_surface 同时见证全部曲面条件、定向、两个系数的秩和面积。
* optimal_basis 与 common_iff 给出最小乘积一及归一化常数根号二。
* oriented_pair_iff 给出单交点对的精确阈值一。
* integer_determinant 计算标准正向下的整数交数。
* via_full、via_integral、via_mod_two 与 via_pair 调用通用定理。
-/

@[expose] public noncomputable section

open Manifold Bundle BKP.Singular
open scoped Bundle ContDiff ENNReal

namespace BKP.ExampleTorus

local notation "J" => 𝓘(ℝ, Plane)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- 主定理的参数域中存在非空可定向的正秩曲面。 -/
theorem actual_surface :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace Plane M)
      (_ : IsManifold J ∞ M) (_ : RiemannianBundle (fun x : M ↦ TangentSpace J x)),
      Nonempty M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x) ∧
      IsRiemannianManifold J M ∧ SurfaceOrientable M ∧
      modTwoRank M = 2 ∧ Module.finrank ℤ (H1 ℤ M) = 2 ∧ surfaceArea M = 1 :=
  ⟨T,intrinsic,charts,manifold,euclidean,⟨0⟩,compact,connected,euclidean_smooth,
    metric_is,surface_oriented,rank_eq_two,rank_integer,area_one⟩

theorem genus_one : surfaceGenus T = 1 := by
  rw [surfaceGenus,rank_eq_two]

theorem positive_rank : 0 < modTwoRank T := by rw [rank_eq_two]; decide

theorem L_two : L 2 = 2 := by
  rw [L_eq (by decide),Nat.cast_ofNat,div_self log_two_pos.ne']
  norm_num

theorem via_full : HasCommonBasis T 2 128 := by
  have h := (surface_full T positive_rank).2 surface_oriented
  rw [rank_eq_two,L_two] at h
  norm_num at h
  exact h

theorem via_integral :
    ∃ γ : Fin 2 → ClosedGeodesic T,
      (∃ B : Module.Basis (Fin 2) ℤ (H1 ℤ T), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin 2) F₂ (H1 F₂ T), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ 8192 := by
  have h := product_integral surface_oriented rank_eq_two (by decide)
  norm_num [L_two,area_one] at h ⊢
  exact h

theorem via_mod_two :
    ∃ γ : Fin 2 → ClosedGeodesic T,
      (∃ B : Module.Basis (Fin 2) F₂ (H1 F₂ T), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log 2)^2 * (1/2) := by
  simpa only [area_one,Nat.cast_ofNat,div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one]
    using bkp_product rank_eq_two (by decide)

theorem via_pair :
    Pair.HasOrientedPair (Intersection.orientedPairing surface_oriented) 8192 := by
  have h := surface_pair surface_oriented (g := 1) (by decide) rank_eq_two
  norm_num [area_one,L_two] at h
  exact h

theorem via_signed :
    ∃ (c d : ClosedGeodesic T) (x : T), Pair.Simple c ∧ Pair.Simple d ∧
      Set.range c.path ∩ Set.range d.path = {x} ∧
      positiveVolume.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log 2)^2 := by
  simpa only [area_one,Nat.cast_one,mul_one,div_one]
    using bkp_signed_pair positiveVolume (g := 1) (by decide) genus_one

theorem canonical_values :
    CanonicalSurface.area T = 1 ∧
    CanonicalSurface.partitionLength T horizontal = 1 ∧
    CanonicalSurface.partitionLength T vertical = 1 := by
  refine ⟨area_one, ?_, ?_⟩
  · exact (CanonicalSurface.length_check T horizontal).symm.trans horizontal_length
  · exact (CanonicalSurface.length_check T vertical).symm.trans vertical_length

end BKP.ExampleTorus
