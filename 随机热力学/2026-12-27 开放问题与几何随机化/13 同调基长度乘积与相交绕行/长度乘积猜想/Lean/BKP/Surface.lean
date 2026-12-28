module

public import BKP.Local
public import BKP.Represent
public import BKP.Area

/-!
# 光滑曲面上的无条件步骤

在这里实例化此前的度量空间结论。所需的短圈阈值、内在距离性质、代表存在
和有限生成都已证明。本文件不要求用户额外提供它们，也不预设长度估计成立。
-/
@[expose] public noncomputable section
namespace BKP
open Bundle Manifold Singular
open scoped Bundle ENNReal ContDiff

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) M]

/-- 对实际的任意系数环，只要闭路已组成一组基，就可以逐条缩短。 -/
theorem short_basis_iff_loops (R : Type) [CommRing R] [Nontrivial R] {b : ℕ} {C : ℝ} :
    HasShortBasis R M b C ↔ ∃ (x : Fin b → M) (p : ∀ i, Path (x i) (x i)),
      (∀ i, (p i).length ≠ ⊤) ∧
      (∃ B : Module.Basis (Fin b) R (H1 R M), ∀ i, B i = loopClass R (p i)) ∧
      (∏ i, (p i).length.toReal) ^ ((b : ℝ)⁻¹) ≤ C * Real.sqrt (surfaceArea M / b) := by
  constructor
  · rintro ⟨γ, hg, h⟩
    exact ⟨fun i => (γ i).base, fun i => (γ i).path, fun i => (γ i).rectifiable, hg, h⟩
  · rintro ⟨x, p, hf, ⟨B, hB⟩, h⟩
    exact hasShortBasis_of_loops riemannian_intrinsic (local_null_length R)
      (Fintype.card_fin b) p hf B hB h

variable [Nonempty M]

theorem surface_H1_finite (R : Type*) [CommRing R] : Module.Finite R (H1 R M) :=
  finite_H1 riemannian_intrinsic (local_null_ball R)

theorem surface_shortest_sum :
    OptimalModTwoBasis M (fun length => ∑ i, length i) :=
  shortest_sum_basis riemannian_intrinsic (local_null_ball F₂)

theorem surface_shortest_product :
    OptimalModTwoBasis M (fun length => ∏ i, length i) :=
  shortest_product_basis riemannian_intrinsic (local_null_ball F₂)

end BKP
