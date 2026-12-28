module

public import BKP.CrossingSign
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# 一维临界值与沿圈正则性

Mathlib 的同维 Sard 引理适用于从直线到直线的函数。这里给出与切片计数
相同的正则值量词。允许在任意子集上讨论，且不需事先知道临界集可测。
-/

@[expose] public noncomputable section
namespace BKP.Ball
open Set MeasureTheory Filter
variable {S : Set ℝ} {g : ℝ → ℝ}

/-- 导数在任意子集上为零，则该子集的像为零测集。 -/
theorem stationary_null (h : ∀ x ∈ S, HasDerivAt g 0 x) : volume (g '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fun _ => 0) volume
  · intro x hx
    have he : ContinuousLinearMap.toSpanSingleton ℝ (0:ℝ) = 0 := by ext; simp
    have hh := (h x hx).hasFDerivAt
    rw [he] at hh
    exact hh.hasFDerivWithinAt
  · intro _ _
    simp

theorem ae_regularOn (h : ∀ x ∈ S, DifferentiableAt ℝ g x) :
    ∀ᵐ t : ℝ, RegularOn g t S := by
  let Z := {x ∈ S | deriv g x = 0}
  have hz : volume (g '' Z) = 0 := stationary_null fun x hx =>
    hx.2 ▸ (h x hx.1).hasDerivAt
  rw [ae_iff]
  refine measure_mono_null ?_ hz
  intro t ht
  by_contra hn
  exact ht fun x hx he => ⟨deriv g x,(h x hx).hasDerivAt,
    fun hd => hn ⟨x,⟨hx,hd⟩,he⟩⟩

end BKP.Ball
