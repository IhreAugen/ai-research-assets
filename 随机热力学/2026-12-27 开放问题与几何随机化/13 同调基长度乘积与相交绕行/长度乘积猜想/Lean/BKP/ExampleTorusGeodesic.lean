module

public import BKP.ExampleTorusLift

/-!
# 直线闭测地线及坐标基的精确长度

直线段投影的长度等于原段长度。参数越过零点时，可把一个端点的
提升挪动一个整周期。这样直接验证闭测地线定义中的圆周距离条件。
-/

@[expose] public noncomputable section

open Set unitInterval BKP.Singular
open scoped ENNReal Classical

namespace BKP.ExampleTorus

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000

theorem quotient_zero : quotient 0 = 0 := by
  simp [quotient,wrap]
  rfl

theorem line_dist (v : Plane) (s t : ℝ) :
    dist (s • v) (t • v) = ‖v‖ * |s - t| := by
  rw [dist_eq_norm, ← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]

/-- 选择离第一个端点较近的一份提升，处理参数接缝。 -/
theorem nearest_period {v : Plane} (hv : quotient v = 0) (s t : I) :
    ∃ z : Plane, quotient z = quotient ((t:ℝ) • v) ∧
      dist ((s:ℝ) • v) z = ‖v‖ * circleGap s t := by
  unfold circleGap
  rcases le_total |(s:ℝ) - t| (1 - |(s:ℝ) - t|) with h | h
  · rw [min_eq_left h]
    exact ⟨_,rfl,line_dist v _ _⟩
  rw [min_eq_right h]
  rcases le_total (t:ℝ) s with ht | ht
  · refine ⟨((t:ℝ)+1) • v,?_,?_⟩
    · rw [add_smul,one_smul,quotient_add,hv,add_zero]
    rw [line_dist,abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonpos (by linarith [s.property.2,t.property.1] : (s:ℝ) - (t + 1) ≤ 0)]
    ring
  · refine ⟨((t:ℝ)-1) • v,?_,?_⟩
    · rw [sub_smul,one_smul,quotient_sub,hv,sub_zero]
    rw [line_dist,abs_of_nonpos (sub_nonpos.mpr ht),
      abs_of_nonneg (by linarith [t.property.2,s.property.1] : 0 ≤ (s:ℝ) - (t - 1))]
    ring

variable {v : Plane} {p : Path (0:T) 0}

theorem line_length (h : ∀ t : I, p t = quotient ((t:ℝ) • v)) :
    p.length = ENNReal.ofReal ‖v‖ := by
  apply le_antisymm
  · apply Geodesic.Speed.length _ (norm_nonneg v)
    intro s t
    rw [h,h,Subtype.dist_eq, Real.dist_eq,← line_dist]
    exact quotient_dist _ _
  · let u : C(I,Plane) := ⟨fun t ↦ (t:ℝ) • v,by fun_prop⟩
    have he := lift_bound p u (fun t ↦ (h t).symm)
    change edist ((0:ℝ) • v) ((1:ℝ) • v) ≤ _ at he
    simpa only [zero_smul,one_smul,edist_dist,dist_zero_left] using he

theorem line_local {s t : I} (hv : quotient v = 0)
    (h : ∀ t : I, p t = quotient ((t:ℝ) • v)) (hs : ‖v‖ * circleGap s t ≤ 1/2) :
    dist (p s) (p t) = ‖v‖ * circleGap s t := by
  obtain ⟨z,hz,hd⟩ := nearest_period hv s t
  rw [h,h,← hz,short_distance (hd.le.trans hs),hd]

def straight (p : Path (0:T) 0) (v : Plane) (hv : quotient v = 0) (hn : 0 < ‖v‖)
    (h : ∀ t : I, p t = quotient ((t:ℝ) • v)) : ClosedGeodesic T where
  base := 0
  path := p
  rectifiable := by rw [line_length h]; exact ENNReal.ofReal_ne_top
  positive := by rw [line_length h]; exact ENNReal.ofReal_pos.mpr hn
  localMin := by
    refine ⟨(1/2)/‖v‖,by positivity,?_⟩
    intro s t hs
    rw [line_length h, ENNReal.toReal_ofReal hn.le]
    apply line_local hv h
    rw [mul_comm]
    exact ((lt_div_iff₀ hn).mp hs).le

def east := Tube.coordinates.symm (1,0)
def north := Tube.coordinates.symm (0,1)

theorem east_norm : ‖east‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  change Real.sqrt (‖(1 : ℝ)‖^2 + ‖(0 : ℝ)‖^2) = 1
  simp

theorem north_norm : ‖north‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  change Real.sqrt (‖(0 : ℝ)‖^2 + ‖(1 : ℝ)‖^2) = 1
  simp

theorem east_line (t : ℝ) : quotient (t • east) = pair (wrap t) 0 := by
  simp [east,quotient,wrap,pair,map_smul]

theorem north_line (t : ℝ) : quotient (t • north) = pair 0 (wrap t) := by
  simp [north,quotient,wrap,pair,map_smul]

theorem horizontal_line (t : I) : horizontal t = quotient ((t:ℝ) • east) := (east_line t).symm
theorem vertical_line (t : I) : vertical t = quotient ((t:ℝ) • north) := (north_line t).symm

theorem east_period : quotient east = 0 := by
  simpa using (horizontal_line 1).symm

theorem north_period : quotient north = 0 := by
  simpa using (vertical_line 1).symm

def parallel : ClosedGeodesic T := straight horizontal east east_period
    (by rw [east_norm]; exact zero_lt_one) horizontal_line

def meridian : ClosedGeodesic T := straight vertical north north_period
    (by rw [north_norm]; exact zero_lt_one) vertical_line

theorem horizontal_length : horizontal.length = 1 := by
  rw [line_length horizontal_line,east_norm,ENNReal.ofReal_one]

theorem vertical_length : vertical.length = 1 := by
  rw [line_length vertical_line,north_norm,ENNReal.ofReal_one]

theorem parallel_len : parallel.len = 1 := by
  change horizontal.length.toReal = _
  rw [horizontal_length,ENNReal.toReal_one]

theorem meridian_len : meridian.len = 1 := by
  change vertical.length.toReal = _
  rw [vertical_length,ENNReal.toReal_one]

/-- 同一族闭测地线在每一种系数下都成基。 -/
def standard : Fin 2 → ClosedGeodesic T := ![parallel,meridian]

theorem standard_basis (R : Type*) [CommRing R] (i : Fin 2) :
    basis R i = loopClass R (standard i).path := by
  fin_cases i
  · exact basis_zero R
  · exact basis_one R

theorem standard_product : (∏ i, (standard i).len) = 1 := by
  rw [Fin.prod_univ_two]
  exact (congrArg₂ (· * ·) parallel_len meridian_len).trans (one_mul _)

theorem geodesic_bound {R : Type*} [CommRing R] (γ : ClosedGeodesic T)
    (h : loopClass R γ.path ≠ 0) : 1 ≤ γ.len := by
  simpa [ClosedGeodesic.len] using ENNReal.toReal_mono γ.rectifiable (systolic_bound γ.path h)

theorem lower_product {R : Type*} [CommRing R] [Nontrivial R]
    (γ : Fin 2 → ClosedGeodesic T) (B : Module.Basis (Fin 2) R (H1 R T))
    (h : ∀ i, B i = loopClass R (γ i).path) : 1 ≤ ∏ i, (γ i).len := by
  have hi (i) := geodesic_bound (R := R) (γ i) (by rw [← h i]; exact B.ne_zero i)
  rw [Fin.prod_univ_two]
  exact one_le_mul_of_one_le_of_one_le (hi _) (hi _)

theorem optimal_basis (R : Type*) [CommRing R] [Nontrivial R] :
    IsLeast {l : ℝ | ∃ γ : Fin 2 → ClosedGeodesic T, ∃ B : Module.Basis (Fin 2) R (H1 R T),
      (∀ i, B i = loopClass R (γ i).path) ∧ ∏ i, (γ i).len = l} 1 := by
  refine ⟨⟨standard, basis R, standard_basis R,standard_product⟩,?_⟩
  rintro _ ⟨γ,B,h,rfl⟩
  exact lower_product γ B h

/-- 对这一个面积为一的环面，归一化长度常数的精确阈值为根号二。 -/
theorem common_iff (C : ℝ) : HasCommonBasis T 2 C ↔ Real.sqrt 2 ≤ C := by
  have he : Real.sqrt 2 * Real.sqrt (1/2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  have hp : 0 < Real.sqrt (1/2) := by positivity
  constructor
  · rintro ⟨γ,⟨B,hB⟩,_,hl⟩
    rw [area_one, Nat.cast_ofNat] at hl
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [he]
    exact (Real.one_le_rpow (lower_product γ B hB) (by positivity)).trans hl
  intro h
  refine ⟨standard, ⟨basis ℤ, standard_basis ℤ⟩, ⟨basis F₂, standard_basis F₂⟩,?_⟩
  rw [standard_product,Real.one_rpow,area_one,Nat.cast_ofNat]
  exact he.ge.trans (mul_le_mul_of_nonneg_right h hp.le)

end BKP.ExampleTorus
