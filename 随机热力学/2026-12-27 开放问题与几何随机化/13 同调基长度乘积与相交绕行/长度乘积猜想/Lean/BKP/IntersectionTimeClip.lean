module

public import BKP.IntersectionContours

/-!
# 把单调局部坐标延拓为一周增长一的实函数

先在坐标两端作光滑常值截断，再平移到各个周期。只在常值区内连接，故接缝处仍光滑。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding
open scoped Topology

open scoped Classical Bundle ContDiff ENNReal

namespace Parameter

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)


/-- 非降光滑截断，在中间一段恰为恒等。 -/
def clip (u : ℝ) : ℝ := 1 - Bend.amount (1/2) (1 - Bend.amount (1/2) u)

theorem clip_smooth : ContDiff ℝ ∞ clip :=
  contDiff_const.sub ((Bend.amount_smooth _).comp (contDiff_const.sub (Bend.amount_smooth _)))

theorem clip_mono : Monotone clip := by
  intro x y h
  exact sub_le_sub_left (Bend.amount_mono (by norm_num : (0:ℝ) < 1/2)
    (sub_le_sub_left (Bend.amount_mono (by norm_num : (0:ℝ) < 1/2) h) 1)) 1

theorem amount_left {u : ℝ} (hu : u ≤ 0) : Bend.amount (1/2) u = 0 := by
  rw [Bend.amount,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem amount_right {u : ℝ} (hu : 1/4 ≤ u) : Bend.amount (1/2) u = u := by
  rw [Bend.amount,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem clip_left {u : ℝ} (hu : u ≤ 0) : clip u = 0 := by
  rw [clip,amount_left hu,sub_zero,amount_right (by norm_num),sub_self]

theorem clip_right {u : ℝ} (hu : 1 ≤ u) : clip u = 1 := by
  rw [clip,amount_right (u := u) (by linarith),amount_left (by linarith),sub_zero]

theorem clip_center {u : ℝ} (hu : u ∈ Ioo (1/4:ℝ) (3/4)) : clip u = u := by
  rw [clip,amount_right hu.1.le,amount_right (by linarith [hu.2]),sub_sub_cancel]

/-- 在一个周期中只在中心的三分之一以内变化。 -/
structure Rise (a : ℝ) where
  z : ℝ → ℝ
  mono : Monotone z
  left : ∀ s, s ≤ a - 1/3 → z s = 0
  right : ∀ s, a + 1/3 ≤ s → z s = 1

namespace Rise
variable {a : ℝ} (A : Rise a)

theorem bounds (s : ℝ) : A.z s ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact (A.left _ (min_le_right s _)).symm.trans_le (A.mono (min_le_left _ _))
  exact (A.mono (le_max_left s _)).trans_eq (A.right _ (le_max_right _ _))

def count (a s : ℝ) : ℤ := ⌊s-a+1/2⌋
def degree (s : ℝ) : ℝ := count a s + A.z (s-count a s)

theorem shifted (s : ℝ) (n : ℤ) : A.degree (s+n) = A.degree s + n := by
  have he : count a (s+n) = count a s + n := by
    rw [count,count,show s+n-a+1/2 = s-a+1/2+n by ring,Int.floor_add_intCast]
  rw [degree,degree,he,Int.cast_add,add_sub_add_right_eq_sub]
  ring

theorem nondecreasing : Monotone A.degree := by
  intro s t h
  have hle : count a s ≤ count a t := Int.floor_mono (by linarith)
  rw [degree,degree]
  rcases hle.eq_or_lt with he|hl
  · rw [he]
    exact add_le_add le_rfl (A.mono (sub_le_sub h le_rfl))
  have h₁ : (count a s:ℝ)+1 ≤ count a t := by exact_mod_cast hl
  exact (add_le_add le_rfl (A.bounds _).2).trans
    (h₁.trans (le_add_of_nonneg_right (A.bounds _).1))


theorem near_center {s : ℝ} (hs : |s-a| < 2/3) : A.degree s = A.z s := by
  have hl : (count a s:ℝ) ≤ s-a+1/2 := Int.floor_le _
  have hr : s-a+1/2 < (count a s:ℝ) + 1 := Int.lt_floor_add_one _
  have h₁ : (-2:ℤ) < count a s := by
    have hh : (-2:ℝ) < count a s := by linarith [(abs_lt.mp hs).1]
    exact_mod_cast hh
  have h₂ : count a s < (2:ℤ) := by
    have hh : (count a s:ℝ) < 2 := by linarith [(abs_lt.mp hs).2]
    exact_mod_cast hh
  rcases (show count a s = -1 ∨ count a s = 0 ∨ count a s = 1 by omega) with h|h|h
  · rw [h] at hr
    norm_num at hr
    rw [degree,h,Int.cast_neg,Int.cast_one,A.left s (by linarith),
      A.right _ (by linarith [(abs_lt.mp hs).1])]
    ring
  · rw [degree,h,Int.cast_zero,sub_zero,zero_add]
  rw [h,Int.cast_one] at hl
  rw [degree,h,Int.cast_one,A.right s (by linarith),
    A.left _ (by linarith [(abs_lt.mp hs).2]),add_zero]

theorem shifted_near (s : ℝ) :
    ∃ n : ℤ, ∀ᶠ t in 𝓝 s, A.degree t = A.z (t-n) + n := by
  let n := count a s
  have hl : (n:ℝ) ≤ s-a+1/2 := Int.floor_le _
  have hr : s-a+1/2 < (n:ℝ) + 1 := Int.lt_floor_add_one _
  have hh : |s-n-a| < 2/3 := abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨n,?_⟩
  have hc : Continuous (fun t : ℝ => |t-n-a|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with t ht
  exact (show A.degree t = A.degree (t-n) + n by
    rw [← A.shifted,sub_add_cancel]).trans (by rw [A.near_center ht])

end Rise

end Parameter
end BKP.Intersection
