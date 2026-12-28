module

public import BKP.IntersectionTwoLevels

/-!
# 可定向紧曲面的一维整同调

先在一切紧光滑曲面上用有向公共边的关系消去奇挠，再在可定向情形用整数提升排除二挠。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle
open scoped Topology

open scoped ContDiff Bundle


local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [CompactSpace M]

/-- 即使曲面不可定向或不连通，任意整系数挠元也被二消去。 -/
theorem surface_torsion_twice {z : H1 ℤ M} {n : ℤ} (hn : n ≠ 0) (hz : n • z = 0) :
    (2:ℤ) • z = 0 := by
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  let A := Mosaic.atlas (LinearMap.id : ChainsMod ℤ M →ₗ[ℤ] ChainsMod ℤ M)
  obtain ⟨k,D,c,h⟩ := Mosaic.subordinate A.U A.isOpen A.center
  exact Mosaic.torsion_twice D c A h hn hz

variable [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M]

theorem surface_torsion_free (ho : SurfaceOrientable M) :
    Module.IsTorsionFree ℤ (H1 ℤ M) := by
  apply Submodule.isTorsionFree_iff_torsion_eq_bot.mpr
  apply bot_unique
  intro z hz
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff z).mp hz
  have hn : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  change z = 0
  exact two_torsion_free ho (surface_torsion_twice (z := z) hn ha)

/-- 整系数自由性独立于整系数交形式的构造。 -/
theorem surface_free (ho : SurfaceOrientable M) : Module.Free ℤ (H1 ℤ M) := by
  let : Module.Finite ℤ (H1 ℤ M) := finite_H1 riemannian_intrinsic (local_null_ball ℤ)
  let : Module.IsTorsionFree ℤ (H1 ℤ M) := surface_torsion_free ho
  infer_instance

def surface_integral_basis (ho : SurfaceOrientable M) :
    Module.Basis (Fin (modTwoRank M)) ℤ (H1 ℤ M) := by
  letI : Module.Finite ℤ (H1 ℤ M) := finite_H1 riemannian_intrinsic (local_null_ball ℤ)
  letI : Module.Free ℤ (H1 ℤ M) := surface_free ho
  exact Module.finBasisOfFinrankEq ℤ _ (surface_integral_rank ho)

end BKP.Intersection
