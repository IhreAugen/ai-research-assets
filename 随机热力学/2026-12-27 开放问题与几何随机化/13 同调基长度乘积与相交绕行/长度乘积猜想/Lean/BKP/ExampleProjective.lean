module

public import BKP.ExampleProjectiveRank

/-!
# 实射影平面排除未修正的 b = 1 对数端点

本例以三维实向量空间的一维子空间全体为底空间，携带商拓扑、仿射光滑图册、
光滑正定张量及其路径距离。显式奇异闭路 `circuit` 的同调类是唯一的非零模二类。

`counterexample` 给出一张具体曲面及其闭测地线基，并检验任意实常数的原对数界。
`not_all_positive_ranks` 证明只把 `BKPClaim` 的秩条件放宽到正秩会使其失效。
`rectifiable_obstruction` 也适用于有限长的任意非零同调闭路。
-/

@[expose] public noncomputable section

namespace BKP.ExampleProjective

open Manifold Bundle Singular

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

theorem unique_nonzero (z : H1 F₂ X) (hz : z ≠ 0) : z = generatorClass := by
  have hm : z ∈ Submodule.span F₂ {generatorClass} := by rw [spans]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have hc : ∀ r : F₂, r = 0 ∨ r = 1 := by decide
  rcases hc a with rfl | rfl
  · rw [zero_smul] at ha
    exact (hz ha.symm).elim
  rw [one_smul] at ha
  exact ha.symm

/-- 由模二秩的奇性排除定向。 -/
theorem nonorientable : ¬ CanonicalSurface.Orientable X := by
  intro ho
  have h := CanonicalSurface.genus_check X ho
  rw [rank_one] at h
  omega

/-- 任意非零类的闭路长度都由同一条闭测地线从下控制。 -/
theorem systolic_generator :
    letI := distance
    ∃ γ : ClosedGeodesic X, loopClass F₂ γ.path = generatorClass ∧
      ∀ {x : X} (p : Path x x), loopClass F₂ p ≠ 0 → γ.path.length ≤ p.length := by
  let _ := distance
  let _ := riemannian
  obtain ⟨γ,hγ,hmin⟩ := geodesic_of_class riemannian_intrinsic (local_null_ball F₂)
    ZMod.intCast_surjective generator_ne
  exact ⟨γ,hγ,fun p hp => hmin p (unique_nonzero _ hp)⟩

/-- 不要求正长度作为输入。任意有限长非零同调闭路都违反 b=1 的对数不等式。 -/
theorem rectifiable_obstruction :
    letI := distance
    ∀ (c : ℝ) {x : X} (p : Path x x), p.length ≠ ⊤ → loopClass F₂ p ≠ 0 →
      ¬ p.length.toReal ≤ (c * Real.log (1:ℝ))^1 *
        (surfaceArea X / 1)^((1:ℝ)/2) := by
  let _ := distance
  intro c x p hf hp
  obtain ⟨γ,_,hmin⟩ := systolic_generator
  rw [Real.log_one,mul_zero,pow_one,zero_mul,not_le]
  exact γ.len_pos.trans_le (ENNReal.toReal_mono hf (hmin p hp))

/-- 曲面满足全部几何条件。模二闭测地线基实际存在，但不存在满足原对数上界的族。 -/
theorem counterexample :
    letI := distance
    IsRiemannianManifold J X ∧ modTwoRank X = 1 ∧ 0 < surfaceArea X ∧
      (∃ γ : Fin 1 → ClosedGeodesic X,
        (∃ B : Module.Basis (Fin 1) F₂ (H1 F₂ X), ∀ i, B i = loopClass F₂ (γ i).path) ∧
        (∏ i, (γ i).len) ≤ (64 * L 1)^1 * (surfaceArea X / 1)^((1:ℝ)/2)) ∧
      ∀ (c : ℝ) (γ : Fin 1 → ClosedGeodesic X),
        ¬ (∏ i, (γ i).len) ≤ (c * Real.log (1:ℝ))^1 *
          (surfaceArea X / 1)^((1:ℝ)/2) := by
  let _ := distance
  let _ := riemannian
  refine ⟨riemannian,rank_one,surfaceArea_pos,?_,fun c γ => rank_one_obstruction c γ⟩
  obtain ⟨γ,hF,_,hl⟩ := CanonicalSurface.length_product X rank_one one_pos
  exact ⟨γ,hF,by simpa only [Nat.cast_one] using hl⟩

theorem no_short_basis (c : ℝ) :
    letI := distance
    ¬ HasShortBasis F₂ X (modTwoRank X) (c * Real.log (modTwoRank X)) := by
  let _ := distance
  rw [rank_one]
  rintro ⟨γ,_,hl⟩
  apply rank_one_obstruction c γ
  simpa only [Nat.cast_one,inv_one,Real.rpow_one,Real.log_one,mul_zero,
    zero_mul,pow_one] using hl

/-- 将 BKPClaim 的 2 ≤ b 放宽为 0 < b，其余量词完全保留，所得命题为假。 -/
theorem not_all_positive_ranks :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Plane M] [IsManifold J ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace J x)]
      [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
      [IsRiemannianManifold J M],
      0 < modTwoRank M →
        HasShortBasis F₂ M (modTwoRank M) (c * Real.log (modTwoRank M)) := by
  rintro ⟨c,_,h⟩
  let _ := distance
  let _ := riemannian
  exact no_short_basis c (h X (rank_one.symm ▸ one_pos))

/-- 直接按长度乘积写出原式。这里 b 独立量化，要求它恰为该曲面的模二秩。 -/
theorem not_log_product :
    ¬ ∃ c : ℝ, ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Plane M] [IsManifold J ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace J x)]
      [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
      [IsRiemannianManifold J M],
      ∀ b : ℕ, modTwoRank M = b → 0 < b →
      ∃ γ : Fin b → ClosedGeodesic M,
        (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ M), ∀ i, B i = loopClass F₂ (γ i).path) ∧
        (∏ i, (γ i).len) ≤ (c * Real.log b)^b * (surfaceArea M / b)^((b:ℝ)/2) := by
  rintro ⟨c,h⟩
  let _ := distance
  let _ := riemannian
  obtain ⟨γ,_,hγ⟩ := h X 1 rank_one one_pos
  exact rank_one_obstruction c γ (by simpa only [Nat.cast_one] using hγ)

end BKP.ExampleProjective
