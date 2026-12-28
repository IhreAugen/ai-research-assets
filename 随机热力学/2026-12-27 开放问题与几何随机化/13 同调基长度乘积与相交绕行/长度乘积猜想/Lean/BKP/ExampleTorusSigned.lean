module

public import BKP.ExampleTorusCrossing

/-!
# 单位方环面的整数有向交数

以第一坐标为沿带参数，第二坐标为横向坐标，在赤道附近取一条开带。
把测试截线平移到横坐标四分之一处，第二条坐标圈恰向上穿越一次。
在平面正方向下，这给出交数 +1，进而得到任意整数同调类的行列式公式。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection BKP.Coarea
open scoped Topology Bundle ContDiff RealInnerProductSpace Classical

namespace BKP.ExampleTorus

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000

theorem parameter_at (z : Point) : parameter z = pair (wrap z.1) (wrap z.2) := by
  simp [parameter,quotient,pair]

theorem parameter_diffeo (z : Point) : Tube.DiffeoAt parameter z := by
  let x := parameter z
  let p := Tube.coordinates.symm z
  let δ := chart x x - p
  let W : Point → Plane := fun q ↦ Tube.coordinates.symm q + δ
  have hs : ContDiff ℝ ∞ W :=
    Tube.coordinates.symm.contDiff.add contDiff_const
  have hz : W z = Tube.point x := by
    change p + (chart x x - p) = chart x x
    rw [add_comm,sub_add_cancel]
  have hd : HasFDerivAt W Tube.coordinates.symm.toContinuousLinearMap z :=
    Tube.coordinates.symm.toContinuousLinearMap.hasFDerivAt.add_const δ
  have hi : Injective (fderiv ℝ W z) := by
    rw [hd.fderiv]
    exact Tube.coordinates.symm.injective
  have hh := (Tube.chart_diffeo x (Eventually.of_forall
    (fun q ↦ hs.contDiffAt (x := q))) hz hi).self_of_nhds
  apply hh.congr
  apply Eventually.of_forall
  intro q
  change parameter q = (chart x).symm (Tube.coordinates.symm q + (chart x x - p))
  have hx : quotient (chart x x) = x := chart_quotient x (chart_source x)
  rw [chart_inverse,quotient_add,quotient_sub,hx,show quotient p = x from rfl,sub_self,add_zero]
  rfl

theorem wrap_inj_short {s t : ℝ} (h : |s-t| < 1) (he : wrap s = wrap t) : s = t :=
  Classical.byContradiction fun hn ↦ h.not_ge (lift_spacing he hn)

def strip : Ribbon T where
  U := parameter
  width := 1/2
  pos := by norm_num
  period r _ t := by
    simp [parameter_at,wrap]
  regular z _ := parameter_diffeo z
  inj z w hz hw ht he := by
    rw [parameter_at,parameter_at] at he
    have hr : |z.2 - w.2| < 1 := by
      rw [abs_lt] at hz hw ⊢
      constructor <;> linarith
    exact Prod.ext (wrap_inj_short ht (congrArg fst he)) (wrap_inj_short hr (congrArg snd he))

theorem strip_class : strip.cls = loopClass ℤ horizontal := by
  have h : (strip.loop strip.center_lt).toContinuousMap = horizontal.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change parameter (t,0) = pair (wrap t) 0
    simp [parameter_at,wrap]
  apply Subtype.ext
  change edge ℤ (strip.loop strip.center_lt).toContinuousMap = _
  rw [h]
  rfl

theorem meridian_level {s : ℝ} (hs : |s| < 1/2) :
    strip.level (pair 0 (wrap s)) = s := by
  have h := strip.level_at (0,s) hs
  change strip.level (parameter (0,s)) = s at h
  simpa [parameter_at,wrap] using h

theorem quarter : |(1:ℝ)/4| < strip.width := by
  change |(1:ℝ)/4| < 1/2
  norm_num

theorem vertical_cut (t : I) (hn : (t:ℝ) ≠ 1/4) :
    vertical t ∉ range (strip.loop quarter) := by
  rintro ⟨s,hs⟩
  change parameter (s,1/4) = pair 0 (wrap t) at hs
  rw [parameter_at] at hs
  apply hn
  apply wrap_inj_short _ (congrArg snd hs.symm)
  rw [abs_lt]
  constructor <;> linarith [t.property.1,t.property.2]

/-- 向上穿越四分之一水平截线，在其两侧分别取零与 a 作为原函数。 -/
theorem vertical_read (a : ℤ) :
    (strip.potential quarter a).functional (loopClass ℤ vertical) = a := by
  let A := strip.potential quarter a
  let q := vertical.toContinuousMap
  let g : I → ℤ := fun t ↦ if (1:ℝ)/4 < t then a else 0
  have h (t : I) : ∃ i, q t ∈ A.U i ∧ ∀ᶠ s in 𝓝 t,
      g s - g t = A.value i (q s) - A.value i (q t) := by
    rcases lt_trichotomy (t:ℝ) (1/4) with ht | ht | ht
    · refine ⟨false,vertical_cut t ht.ne,?_⟩
      filter_upwards [continuous_subtypeVal.continuousAt.eventually (gt_mem_nhds ht)] with s hs
      change g s - g t = 0 - 0
      simp only [g,ite_eq_right (not_lt.mpr ht.le),
        ite_eq_right (not_lt.mpr (show (s:ℝ) ≤ 1/4 from le_of_lt hs))]
    · have h₀ : |(t:ℝ)| < 1/2 := by rw [ht];norm_num
      have hq : q t ∈ strip.zone := by
        have hh := strip.mem_zone (0,t) h₀
        change parameter (0,t) ∈ strip.zone at hh
        change pair 0 (wrap t) ∈ strip.zone
        simpa [parameter_at,wrap] using hh
      refine ⟨true,hq,?_⟩
      filter_upwards [continuous_subtypeVal.abs.continuousAt.eventually
        (gt_mem_nhds h₀)] with s hs
      change g s - g t = strip.step (1/4) a (pair 0 (wrap s)) - strip.step (1/4) a (pair 0 (wrap t))
      unfold Ribbon.step
      rw [meridian_level hs,meridian_level h₀]
    · refine ⟨false,vertical_cut t ht.ne',?_⟩
      filter_upwards [continuous_subtypeVal.continuousAt.eventually (lt_mem_nhds ht)] with s hs
      change g s - g t = 0 - 0
      simp only [g,ite_eq_left ht,ite_eq_left (show (1:ℝ)/4 < s from hs),sub_self]
  have hh (t : I) : ∀ᶠ s in 𝓝 t, A.primitive q s - g s = A.primitive q t - g t := by
    obtain ⟨i,hi,hs⟩ := h t
    filter_upwards [hs,A.primitive_fits q t i hi] with s he hv
    omega
  have he := constant_of_local (fun t ↦ A.primitive q t - g t) hh 1 0
  rw [Potential.eval_loop]
  change A.primitive q 1 - A.primitive q 0 = _
  have h₀ : g 0 = 0 := by
    change (if (1:ℝ)/4 < 0 then a else 0) = 0
    norm_num
  have h₁ : g 1 = a := by
    change (if (1:ℝ)/4 < 1 then a else 0) = a
    norm_num
  change A.primitive q 1 - g 1 = A.primitive q 0 - g 0 at he
  omega

theorem signed_crossing (V : SignedVolume T) :
    V.form (loopClass ℤ horizontal) (loopClass ℤ vertical) = strip.face V := by
  rw [← strip_class,V.left]
  rw [Ribbon.row,← strip.translate quarter (by norm_num)]
  exact vertical_read _

/-- 这里指定平面给出的正向，而非任取一个定向的存在性见证。 -/
def positiveVolume : SignedVolume T where
  vol _ := planeArea
  ne _ := planeArea_ne
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let vol : Tube.Volume.TopForm T := fun _ ↦ planeArea
    apply (continuousAt_continuousAlternatingMap_bundle (Tube.Volume.sectionOf vol)).mpr
    refine ⟨continuousAt_id,?_⟩
    apply (continuousAt_const (y := planeArea)).congr_of_eventuallyEq
    filter_upwards [(chart x).open_source.mem_nhds (chart_source x)] with y hy
    change Tube.Volume.coord vol x y = planeArea
    ext v
    rw [Tube.Volume.coord_apply]
    change planeArea (fun i ↦ (Tube.Smoothing.tangent x).symmL ℝ y (v i)) = planeArea v
    simp only [axes x y hy]

local instance dim_two : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩

theorem planeArea_base : planeArea Tube.Volume.base = 1 := by
  change Tube.Volume.base.orientation.volumeForm Tube.Volume.base = 1
  have h : Tube.Volume.base.orientation.volumeForm = Tube.Volume.base.det :=
    Tube.Volume.base.orientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl
  rw [h,Module.Basis.det_self]

theorem parameter_axes (p : Point) :
    (fun i ↦ (show Plane from mfderiv P J parameter p (AreaForm.axes i))) = Tube.Volume.base := by
  funext i
  have h := patch_field 0 p (AreaForm.axes i)
  change (show Plane from mfderiv P J (patch 0).e p (AreaForm.axes i)) = _ at h
  rw [patch_map] at h
  apply h.trans
  ext j
  fin_cases i <;> fin_cases j <;> simp [Tube.Volume.base,AreaForm.axes, Tube.coordinates]

theorem positive_face : strip.face positiveVolume = 1 := by
  have h : strip.jac positiveVolume (0,0) = 1 := by
    change planeArea (fun i ↦ (show Plane from mfderiv P J parameter (0,0) (AreaForm.axes i))) = 1
    rw [parameter_axes,planeArea_base]
  rw [Ribbon.face,h,Ribbon.sgn,ite_eq_left zero_lt_one]

theorem crossing_integer :
    positiveVolume.form (loopClass ℤ horizontal) (loopClass ℤ vertical) = 1 :=
  (signed_crossing positiveVolume).trans positive_face

theorem integer_determinant (x y : H1 ℤ T) :
    positiveVolume.form x y =
      (winds ℤ x).1 * (winds ℤ y).2 - (winds ℤ x).2 * (winds ℤ y).1 := by
  have h : positiveVolume.form (loopClass ℤ vertical) (loopClass ℤ horizontal) = -1 := by
    rw [positiveVolume.skew, crossing_integer]
  calc
    _ = positiveVolume.form ((winds ℤ x).1 • loopClass ℤ horizontal +
          (winds ℤ x).2 • loopClass ℤ vertical)
          ((winds ℤ y).1 • loopClass ℤ horizontal + (winds ℤ y).2 • loopClass ℤ vertical) :=
      congrArg₂ (fun z w ↦ positiveVolume.form z w) (integer_expression x) (integer_expression y)
    _ = _ := by
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,positiveVolume.alternating,crossing_integer,h]
      ring

end BKP.ExampleTorus
