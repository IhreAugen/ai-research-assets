module

public import BKP.IntersectionLift
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# 整系数与模二的一维秩相等

将整系数同调除去挠子模。可定向时所有挠元都在模二核中，
故无挠商模的任一整基降为模二基。这一步本身没有预设或推出奇阶挠元消失。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Tube
open scoped Topology

open scoped Bundle ContDiff Classical


section Reduction
variable {L V ι : Type*} [AddCommGroup L] [AddCommGroup V] [Fintype ι]
  {n : ℕ} [Module (ZMod n) V] (q : L →ₗ[ℤ] V)
  (hq : Function.Surjective q) (hk : ∀ z : L, q z = 0 → ∃ y : L, (n:ℤ) • y = z)
  (B : Module.Basis ι ℤ L)

include hk in
theorem reduce_independent :
    LinearIndependent (ZMod n) (fun i => q (B i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  choose b hb using fun i => ZMod.intCast_surjective (a i)
  have hq' : q (∑ i, b i • B i) = 0 := by
    rw [map_sum]
    simpa only [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod n),hb] using ha
  obtain ⟨z,hz⟩ := hk _ hq'
  have he : (n:ℤ) * B.coord j z = b j := by
    have h := congrArg (B.coord j) hz
    simpa [map_sum,Module.Basis.coord_apply,Finsupp.single_apply] using h
  rw [← hb,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨_,he.symm⟩

include hq in
theorem reduce_span :
    ⊤ ≤ Submodule.span (ZMod n) (range (fun i => q (B i))) := by
  intro u _
  obtain ⟨v,rfl⟩ := hq u
  rw [← B.sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod n)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

def reduce_basis (hq : Function.Surjective q)
    (hk : ∀ z : L, q z = 0 → ∃ y : L, (n:ℤ) • y = z) :
    Module.Basis ι (ZMod n) V :=
  Module.Basis.mk (reduce_independent q hk B) (reduce_span q hq B)

end Reduction


local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M]

/-- 整同调的最大无挠商。 -/
abbrev FreePart (X : Type*) [TopologicalSpace X] :=
  (H1 ℤ X) ⧸ Submodule.torsion ℤ (H1 ℤ X)

theorem torsion_le_ker (ho : SurfaceOrientable M) :
    Submodule.torsion ℤ (H1 ℤ M) ≤ LinearMap.ker (fromInt F₂) := by
  intro z hz
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff z).mp hz
  have hn : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  exact LinearMap.mem_ker.mpr ((fromInt_zero_iff 2 z).mpr (torsion_even ho hn ha))

def freeMap (ho : SurfaceOrientable M) : FreePart M →ₗ[ℤ] H1 F₂ M :=
  (Submodule.torsion ℤ (H1 ℤ M)).liftQ (fromInt F₂) (torsion_le_ker ho)

theorem freeMap_surj (ho : SurfaceOrientable M) : Function.Surjective (freeMap ho) := by
  intro z
  obtain ⟨u,rfl⟩ := fromInt_surjective 2 M z
  exact ⟨(Submodule.torsion ℤ (H1 ℤ M)).mkQ u,rfl⟩

theorem freeMap_ker (ho : SurfaceOrientable M) (z : FreePart M) (hz : freeMap ho z = 0) :
    ∃ w : FreePart M, (2:ℤ) • w = z := by
  let q := (Submodule.torsion ℤ (H1 ℤ M)).mkQ
  obtain ⟨u,rfl⟩ := (Submodule.torsion ℤ (H1 ℤ M)).mkQ_surjective z
  obtain ⟨v,hv⟩ := (fromInt_zero_iff 2 u).mp hz
  exact ⟨q v,by rw [← map_zsmul]; exact congrArg q hv⟩


/-- 任一无挠商模上的整基都给出模二基。 -/
def free_basis_modTwo {ι : Type*} [Fintype ι] (ho : SurfaceOrientable M)
    (B : Module.Basis ι ℤ (FreePart M)) : Module.Basis ι F₂ (H1 F₂ M) :=
  reduce_basis (n := 2) (freeMap ho) B (freeMap_surj ho) (freeMap_ker ho)

theorem free_basis_modTwo_apply {ι : Type*} [Fintype ι] (ho : SurfaceOrientable M)
    (B : Module.Basis ι ℤ (FreePart M)) (i : ι) :
    free_basis_modTwo ho B i = freeMap ho (B i) := by
  rw [free_basis_modTwo,reduce_basis,Module.Basis.mk_apply]

theorem surface_integral_rank (ho : SurfaceOrientable M) :
    Module.finrank ℤ (H1 ℤ M) = modTwoRank M := by
  let : Module.Finite ℤ (H1 ℤ M) := finite_H1 riemannian_intrinsic (local_null_ball ℤ)
  let B := Module.finBasis ℤ (FreePart M)
  have he : Module.finrank ℤ (FreePart M) = Module.finrank ℤ (H1 ℤ M) :=
    finrank_quotient_eq_of_le_torsion le_rfl
  rw [← he,modTwoRank,Module.finrank_eq_card_basis (free_basis_modTwo ho B),
    Fintype.card_fin]

end BKP.Intersection
