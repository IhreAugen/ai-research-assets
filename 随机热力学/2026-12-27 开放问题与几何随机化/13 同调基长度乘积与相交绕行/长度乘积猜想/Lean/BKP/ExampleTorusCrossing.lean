module

public import BKP.ExampleTorusGeodesic

/-!
# 单交点对在单位方环面上的直接核验

两条坐标闭测地线仅在原点相交。由圆参数下的实际导数给出两条切向，
并独立检查按整个曲面构造出来的模二交形式在两条坐标圈上取值一。
-/

@[expose] public noncomputable section

open Set Filter unitInterval Manifold Bundle BKP.Singular
open scoped Topology Bundle ContDiff RealInnerProductSpace Classical

namespace BKP.ExampleTorus

local notation "J" => 𝓘(ℝ, Plane)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000

theorem wrap_injective {s t : I} (hs : s ∈ Ico (0:I) 1) (ht : t ∈ Ico (0:I) 1)
    (he : wrap s = wrap t) : s = t := by
  have h : ∀ a : I, a ∈ Ico (0:I) 1 → (a:ℝ) ∈ Ico (0:ℝ) (0+1) :=
    fun _ ha ↦ ⟨ha.1,by rw [zero_add]; exact ha.2⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (h s hs) (h t ht)).mp he)

theorem parallel_simple : Pair.Simple parallel := by
  intro s hs t ht he
  exact wrap_injective hs ht (congrArg fst he)

theorem meridian_simple : Pair.Simple meridian := by
  intro s hs t ht he
  exact wrap_injective hs ht (congrArg snd he)

theorem meet_once : Pair.Trace parallel ∩ Pair.Trace meridian = {(0:T)} := by
  ext x
  constructor
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    have h₁ : fst x = 0 := by rw [← ht]; rfl
    have h₂ : snd x = 0 := by rw [← hs]; rfl
    exact Prod.ext h₁ h₂
  · rintro rfl
    exact ⟨⟨0,horizontal.source⟩,⟨0,vertical.source⟩⟩

theorem crossing_one (K : Pair.Intersection T) :
    K.form (Pair.Cls parallel) (Pair.Cls meridian) = 1 := by
  have dichotomy : ∀ v : F₂, v = 0 ∨ v = 1 := by decide
  rcases dichotomy (K.form (Pair.Cls parallel) (Pair.Cls meridian)) with he | he
  · exfalso
    have hn : Pair.Cls parallel ≠ 0 := by
      change loopClass F₂ horizontal ≠ 0
      rw [← basis_zero]
      exact (basis F₂).ne_zero _
    apply hn
    apply K.nonsingular.1
    intro y
    obtain ⟨a,b,h⟩ := expression F₂ y
    change y = a • Pair.Cls parallel + b • Pair.Cls meridian at h
    rw [h,map_add,map_smul,map_smul,K.alternating,he,smul_zero,smul_zero,zero_add]
  exact he

theorem circle_value (c : ClosedGeodesic T) (f : Circle → T)
    (h : ∀ t : I, c.path t = f (wrap t)) (z : Circle) : Pair.circle c z = f z := by
  let a := AddCircle.equivIco (1 : ℝ) 0 z
  let t : I := ⟨a.val,a.property.1, by simpa using a.property.2.le⟩
  have he : wrap t = z := AddCircle.coe_equivIco (a := 0) (y := z)
  rw [← he]
  exact (Pair.circle_eq c t).trans (h t)

theorem run_parallel (t : ℝ) : Pair.run parallel 0 1 t = quotient (t • east) := by
  rw [Pair.run,parallel_len,show ((0:I):ℝ) = 0 from rfl,zero_add,one_mul,div_one,east_line]
  exact circle_value parallel (fun x ↦ pair x 0) (fun _ ↦ rfl) (wrap t)

theorem run_meridian (t : ℝ) : Pair.run meridian 0 1 t = quotient (t • north) := by
  rw [Pair.run,meridian_len,show ((0:I):ℝ) = 0 from rfl,zero_add,one_mul,div_one,north_line]
  exact circle_value meridian (pair 0) (fun _ ↦ rfl) (wrap t)

def tangentVector (v : Plane) : TangentSpace J (0:T) := Pair.atCenter 0 v

theorem tangentVector_eq (v : Plane) : (show Plane from tangentVector v) = v :=
  axes 0 0 (chart_source _) v

theorem tangentVector_norm (v : Plane) : ‖tangentVector v‖ = ‖v‖ := by
  rw [norm_tangent,tangentVector_eq]

theorem run_deriv (c : ClosedGeodesic T) (v : Plane)
    (h : ∀ t, Pair.run c 0 1 t = quotient (t • v)) :
    HasDerivAt (Pair.tangentCoordinates (0:T) ∘ Pair.run c 0 1) (tangentVector v) 0 := by
  let δ := chart 0 (quotient 0) - (0:Plane)
  have he := translation 0 0 (by rw [quotient_zero]; exact chart_source _)
  have ht : Filter.Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 (0:Plane)) := by
    simpa using (show Continuous (fun t : ℝ ↦ t • v) by fun_prop).tendsto (0:ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ t • v + δ) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).add_const δ
  apply ((Pair.atCenter (0:T)).hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with t ht'
  rw [Function.comp_apply,h]
  exact congrArg (Pair.atCenter (0:T)) ht'

theorem tangent_independent :
    LinearIndependent ℝ ![tangentVector east, tangentVector north] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  rw [Fin.sum_univ_two] at ha
  change a 0 • (show Plane from tangentVector east) + a 1 •
    (show Plane from tangentVector north) = (0:Plane) at ha
  rw [tangentVector_eq,tangentVector_eq] at ha
  have he := congrArg Tube.coordinates ha
  simp [east,north,map_smul,Prod.ext_iff] at he
  fin_cases i
  · exact he.1
  · exact he.2

theorem tangent_orthogonal : ⟪tangentVector east,tangentVector north⟫ = 0 := by
  change dot (show Plane from tangentVector east) (show Plane from tangentVector north) = _
  rw [tangentVector_eq,tangentVector_eq]
  change ⟪east,north⟫ = _
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change (0:ℝ) * 1 + 1 * 0 = 0
  norm_num

theorem unit_pair (K : Pair.Intersection T) : Pair.HasOrientedPair K 1 := by
  have hw := run_deriv meridian north run_meridian
  exact ⟨parallel,meridian,0,0,0,tangentVector east,tangentVector north,parallel_simple,
    meridian_simple,crossing_one K,meet_once,horizontal.source,vertical.source,
    run_deriv parallel east run_parallel,hw,(tangentVector_norm _).trans east_norm,
    (tangentVector_norm _).trans north_norm,tangent_independent,by rw [parallel_len,meridian_len,one_mul],
    fun b ↦ Pair.positive_crossing b tangent_independent hw⟩

theorem oriented_pair : Pair.HasOrientedPair (Intersection.orientedPairing surface_oriented) 1 :=
  unit_pair _

/-- 由于单交点的两条曲线都非零同调，乘积一也是该条件的最优上界。 -/
theorem oriented_pair_iff (K : Pair.Intersection T) (C : ℝ) :
    Pair.HasOrientedPair K C ↔ 1 ≤ C := by
  constructor
  · rintro ⟨c,d,_,_,_,_,_,_,_,h,_,_,_,_,_,_,_,_,hl,_⟩
    have hc : Pair.Cls c ≠ 0 := by
      intro hz
      rw [hz,map_zero,LinearMap.zero_apply] at h
      exact zero_ne_one h
    have hd : Pair.Cls d ≠ 0 := by
      intro hz
      rw [hz,map_zero] at h
      exact zero_ne_one h
    exact (one_le_mul_of_one_le_of_one_le (geodesic_bound c hc) (geodesic_bound d hd)).trans hl
  exact fun h ↦ (unit_pair K).mono h

end BKP.ExampleTorus
