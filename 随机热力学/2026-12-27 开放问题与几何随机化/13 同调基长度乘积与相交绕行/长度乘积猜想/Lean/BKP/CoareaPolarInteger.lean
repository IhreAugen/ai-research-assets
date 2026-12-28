module

public import BKP.CoareaPolarSelect
public import BKP.IntersectionLift
public import BKP.CoareaPolarTree

/-!
# 模二独立缝的整数独立性

若有非平凡整数关系，约化后所有系数必须偶。二倍映射的单射性
允许将关系全部除二。对任一指定系数的绝对值上界归纳，即得矛盾。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

open BKP.Singular BKP.Intersection BKP.Coarea.Oriented BKP.Coarea.Contour

variable [Nonempty M] [CompactSpace M] {k l : ℕ}

theorem independent_of_modTwo {α : Fin k → RingLoop M}
    (ho : SurfaceOrientable M) (hi : LinearIndependent F₂ (fun i ↦ cls (α i))) :
    LinearIndependent ℤ (fun i ↦ clsZ (α i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have aux (n : ℕ) (b : Fin k → ℤ)
      (hb : ∑ i, b i • clsZ (α i) = 0) (hn : (b j).natAbs ≤ n) : b j = 0 := by
    induction n generalizing b with
    | zero => omega
    | succ n ih =>
      have h₂ : ∑ i, (b i : F₂) • cls (α i) = 0 := by
        have h := congrArg (fromInt F₂) hb
        simpa only [map_sum,map_zsmul,map_zero,clsZ,cls,fromInt_loop,
          ← Int.cast_smul_eq_zsmul F₂] using h
      have he (i) : (2:ℤ) ∣ b i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) 2).mp
          (Fintype.linearIndependent_iff.mp hi _ h₂ i)
      choose c hc using he
      have h₀ : ∑ i, c i • clsZ (α i) = 0 := by
        apply two_torsion_free ho
        rw [Finset.smul_sum]
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul,hc i]).trans hb
      have h' := hc j
      have h'' := ih c h₀ (by omega)
      omega
  exact aux _ a ha le_rfl

namespace Labelling

variable (L : Labelling S k l)

theorem independent_integer (ho : SurfaceOrientable M) (ha : Seam.Admissible A) :
    LinearIndependent ℤ (fun i ↦ clsZ (L.alpha i)) := by
  have hi : LinearIndependent F₂ (fun c : ↥A ↦ Seam.cls c.val) := ha.independent
  exact independent_of_modTwo ho (hi.comp L.dbl L.dbl_inj)

omit [Nonempty M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] in
theorem double_range (ho : SurfaceOrientable M) :
    range (Sum.elim L.plusPole L.minusPole) = (S.poles : Set S.Capped) := by
  rw [← L.poles_range]
  apply Subset.antisymm
  · rintro _ ⟨i|i,rfl⟩
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr (.inl i),rfl⟩
  rintro _ ⟨i|i|i,rfl⟩
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr i,rfl⟩
  have h₁ := AreaForm.band_sign (S.band (L.sgl i)) ho
  rw [L.one] at h₁
  norm_num at h₁

omit [Nonempty M] [CompactSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] in
theorem double_injective : Injective (Sum.elim L.plusPole L.minusPole) := by
  have he : Sum.elim L.plusPole L.minusPole =
      points L.plusPole L.minusPole L.singlePole ∘ Sum.map id Sum.inl := by
    funext i
    cases i <;> rfl
  rw [he]
  exact L.poles_injective.comp ((Sum.map_injective.mpr ⟨injective_id,Sum.inl_injective⟩))

end Labelling
end BKP.Tube.System
