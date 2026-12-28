module

public import BKP.CoareaPolarDifference

/-!
# 从源圈选择到实际整数闭路

原缝或一个源圈的投影给出一条真实闭路，需要时把它反向。
一圈只取一次，不要求目标像简单。整数矩阵的列符号依缝而定，
与所选源圈无关。各行保持原图标记边的费用上界。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour.Family.Split

open BKP.Lattice BKP.Tree
open scoped ENNReal

variable {S : Type*} [MetricSpace S] {k : ℕ}

def turn (b : Bool) (q : RingLoop S) : RingLoop S := if b then q else opposite q

@[simp] theorem turn_length (b : Bool) (q : RingLoop S) :
    (turn b q).2.length = q.2.length := by
  cases b <;> simp [turn,opposite,Path.length_symm]

theorem clsZ_turn (b : Bool) (q : RingLoop S) :
    clsZ (turn b q) = sign b • clsZ q := by
  cases b <;> simp [turn,clsZ_opposite,sign]

/-- 在既定的原缝方向下作整系数换基，保留实际长度预算。 -/
structure IntegralRows (α β : Fin k → RingLoop S) (fee : Fin k → ℝ) where
  C : Matrix (Fin k) (Fin k) ℤ
  unit : IsUnit C
  row : ∀ i, clsZ (β i) = ∑ j, C i j • clsZ (α j)
  length : ∀ i, (β i).2.length ≤ ENNReal.ofReal (fee i)

variable {α β : Fin k → RingLoop S} {fee : Fin k → ℝ}

theorem IntegralRows.finite (H : IntegralRows α β fee) (i) :
    (β i).2.length ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.length i)

theorem IntegralRows.bound (H : IntegralRows α β fee) (hf : ∀ i, 0 ≤ fee i) (i) :
    (β i).2.length.toReal ≤ fee i :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.length i)).trans (ENNReal.toReal_ofReal (hf i)).le

theorem IntegralRows.det (H : IntegralRows α β fee) : IsUnit H.C.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp H.unit

def IntegralRows.of_signed {D : Fin k → Set X} {u v : Fin k → X}
    (h : IsUnit (signed D u v).det) (d : Fin k → Bool)
    (hr : ∀ i, clsZ (β i) = ∑ j, (bit (D i) (u j) - bit (D i) (v j)) •
      (sign (d j) • clsZ (α j)))
    (hl : ∀ i, (β i).2.length ≤ ENNReal.ofReal (fee i)) : IntegralRows α β fee where
  C := signed D u v * Matrix.diagonal (sign ∘ d)
  unit := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr h).mul
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro i
    cases hd : d i <;> simp [hd,sign]
  row := by
    intro i
    rw [hr]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal,mul_smul]; rfl
  length := hl

omit [MetricSpace X] [ChartedSpace Plane X] in
theorem singleton_sum {u v : Fin k → X} (hu : Injective u) (hv : ∀ j i, v j ≠ u i)
    (d : Fin k → Bool) (i : Fin k) :
    clsZ (turn (d i) (α i)) =
      ∑ j, (bit {u i} (u j) - bit {u i} (v j)) • (sign (d j) • clsZ (α j)) := by
  rw [clsZ_turn,Finset.sum_eq_single i]
  · simp [bit,hv]
  · intro j _ hn
    simp [bit,hv,hu.eq_iff,hn]
  simp

end BKP.Coarea.Oriented
