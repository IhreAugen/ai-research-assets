module

public import BKP.CoareaFrame
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# 从子浸没坐标的局部距离估计推出共面积

每一点冻结度量矩阵后，要求坐标图在足够小的邻域上
把冻结距离改变至多任给的乘法因子 r>1。此假设只涉及点对距离。
利用同一估计同时推出面积密度、逐条切片的弧长密度，进而得到共面积公式。
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace BKP.Coarea

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- 以中心点处的度量测量坐标差，局部比较曲面距离。 -/
def Freezing (T : Tensor) (ψ : Point → X) : Prop :=
  ∀ p ∈ T.V, ∀ r : ℝ≥0, 1 < r →
    ∃ W : Set Point, IsOpen W ∧ p ∈ W ∧ W ⊆ T.V ∧
      ∀ u ∈ W, ∀ v ∈ W,
        dist (ψ u) (ψ v) ≤ (r : ℝ) * Real.sqrt ((T.G p).square (u.1 - v.1) (u.2 - v.2)) ∧
        Real.sqrt ((T.G p).square (u.1 - v.1) (u.2 - v.2)) ≤ (r : ℝ) * dist (ψ u) (ψ v)

/-- 局部几何数据。参数化在坐标域外可作任意可测延拓。 -/
structure Coordinates (f g : X → ℝ) (U : Set X) where
  T : Tensor
  ψ : Point → X
  measurable : Measurable ψ
  image : ψ '' T.V = U
  injective : InjOn ψ T.V
  adapted : ∀ p ∈ T.V, f (ψ p) = p.1
  gradient : ∀ p ∈ T.V, (T.G p).grad (g (ψ p))
  det_cont : ContinuousOn (fun p ↦ (T.G p).det) T.V
  zz_cont : ContinuousOn (fun p ↦ (T.G p).zz) T.V
  freeze : Freezing T ψ

variable {f g : X → ℝ} {U : Set X}

namespace Coordinates

variable (C : Coordinates f g U)

omit [BorelSpace X] in
theorem frame_bounds (p : Point) (hp : p ∈ C.T.V) (r : ℝ≥0) (hr : 1 < r) :
    ∃ W : Set Point, IsOpen W ∧ p ∈ W ∧ W ⊆ C.T.V ∧
      ∀ u ∈ W, ∀ v ∈ W,
        dist (C.ψ u) (C.ψ v) ≤ (r : ℝ) * dist ((C.T.G p).frame u) ((C.T.G p).frame v) ∧
        dist ((C.T.G p).frame u) ((C.T.G p).frame v) ≤ (r : ℝ) * dist (C.ψ u) (C.ψ v) := by
  obtain ⟨W, ho, hw, hs, hb⟩ := C.freeze p hp r hr
  refine ⟨W, ho, hw, hs, ?_⟩
  intro u hu v hv
  rw [Form.frame_dist (C.T.pos p hp)]
  exact hb u hu v hv

omit [BorelSpace X] in
theorem plane_model (p : Point) (hp : p ∈ C.T.V) (r : ℝ≥0) (hr : 1 < r) :
    Nonempty (Model plane C.ψ (fun w ↦ Real.sqrt (C.T.G w).det) 2
      (planeScale : ℝ≥0∞) C.T.V Flat p r) := by
  obtain ⟨W, ho, hw, hs, hb⟩ := C.frame_bounds p hp r hr
  refine ⟨⟨W, ho, hw, hs, (C.T.G p).frame, ?_, fun u hu v hv ↦ (hb u hu v hv).1,
    fun u hu v hv ↦ (hb u hu v hv).2⟩⟩
  intro s _
  simpa only [Nat.cast_two] using Form.frame_area (C.T.pos p hp) s

def cut (a : ℝ) : Set ℝ := Prod.mk a ⁻¹' C.T.V

omit [BorelSpace X] in
theorem line_model (a z : ℝ) (hz : z ∈ C.cut a) (r : ℝ≥0) (hr : 1 < r) :
    Nonempty (Model volume (fun w : ℝ ↦ C.ψ (a,w)) (fun w ↦ Real.sqrt (C.T.G (a,w)).zz)
      1 1 (C.cut a) ℝ z r) := by
  obtain ⟨W, ho, hw, hs, hb⟩ := C.frame_bounds (a,z) hz r hr
  have hi (u : ℝ) (hu : (a,u) ∈ W) (v : ℝ) (hv : (a,v) ∈ W) := by
    have h := hb _ hu _ hv
    rw [Form.vertical_dist (C.T.pos (a,z) hz)] at h
    exact h
  refine ⟨⟨Prod.mk a ⁻¹' W, ho.preimage (continuous_const.prodMk continuous_id), hw,
    preimage_mono hs, (fun w ↦ Real.sqrt (C.T.G (a,z)).zz * w), ?_,
    fun u hu v hv ↦ (hi u hu v hv).1, fun u hu v hv ↦ (hi u hu v hv).2⟩⟩
  intro s _
  rw [Nat.cast_one, one_mul]
  exact calibrated_length _ (Real.sqrt_nonneg _) s

omit [BorelSpace X] in
theorem cut_image (a : ℝ) :
    (fun z : ℝ ↦ C.ψ (a,z)) '' C.cut a = U ∩ level f a := by
  conv_rhs => rw [← C.image]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨(a,z), hz, rfl⟩, C.adapted (a,z) hz⟩
  · rintro ⟨⟨⟨u,z⟩, hz, rfl⟩, he⟩
    have h : u = a := (C.adapted (u,z) hz).symm.trans he
    subst u
    exact ⟨z, hz, rfl⟩

omit [BorelSpace X] in
theorem cut_injective (a : ℝ) : InjOn (fun z : ℝ ↦ C.ψ (a,z)) (C.cut a) :=
  fun _ hx _ hy he ↦ congrArg Prod.snd (C.injective hx hy he)

variable [SecondCountableTopology X]

/-- 推出所有 Borel 子片上的面积表示。 -/
theorem area : (μHE[2] : Measure X).restrict U = Measure.map C.ψ (plane.withDensity C.T.area) := by
  apply map_restrict_of_image (d := fun w ↦ Real.sqrt (C.T.G w).det)
    C.measurable C.T.domain C.image
  intro s hs hm
  rw [calibrated_area]
  have h := coordinate_density C.T.det_meas.sqrt C.det_cont.sqrt
    (fun p hp ↦ Real.sqrt_pos.2 (Form.det_pos (C.T.pos p hp))) C.injective
    (fun _ ht ht' ↦ ht'.image_of_measurable_injOn C.measurable (C.injective.mono ht))
    C.plane_model hm hs
  simpa only [Nat.cast_two] using h

/-- 每一个固定参数值都可使用，包括切片为空或不连通的情形。 -/
theorem arc (a : ℝ) : (μH[1] : Measure X).restrict (U ∩ level f a) =
    Measure.map (fun z : ℝ ↦ C.ψ (a,z)) (volume.withDensity (fun z ↦ C.T.speed (a,z))) := by
  have hc : Continuous (Prod.mk a : ℝ → Point) := continuous_const.prodMk continuous_id
  have hm : Measurable (fun z : ℝ ↦ C.ψ (a,z)) := C.measurable.comp hc.measurable
  have he : (fun z ↦ C.T.speed (a,z)) =
      (C.cut a).indicator (fun z ↦ ENNReal.ofReal (Real.sqrt (C.T.G (a,z)).zz)) := by
    ext z
    by_cases hz : (a,z) ∈ C.T.V <;> simp [Tensor.speed, cut, hz]
  rw [he]
  apply map_restrict_of_image (d := fun w ↦ Real.sqrt (C.T.G (a,w)).zz)
    hm (hc.measurable C.T.domain) (C.cut_image a)
  intro s hs hs'
  have h := coordinate_density (C.T.zz_meas.sqrt.comp hc.measurable)
    (C.zz_cont.sqrt.comp hc.continuousOn (show MapsTo (Prod.mk a) (C.cut a) C.T.V
      from fun _ hp ↦ hp))
    (fun p hp ↦ Real.sqrt_pos.2 (Form.zz_pos (C.T.pos (a,p) hp))) (C.cut_injective a)
    (fun _ ht ht' ↦ ht'.image_of_measurable_injOn hm ((C.cut_injective a).mono ht))
    (C.line_model a) hs' hs
  simpa only [Nat.cast_one, one_mul, Function.comp_apply] using h

def toChart : Chart μHE[2] μH[1] f g U where
  T := C.T
  ψ := C.ψ
  measurable := C.measurable
  image := C.image
  adapted := C.adapted
  gradient := C.gradient
  area := C.area
  arc := C.arc

end Coordinates

variable [SecondCountableTopology X]

theorem Atlas.of_coordinates (hf : Measurable f) (hg : Measurable g)
    (hs : volume (f '' {x | g x = 0}) = 0)
    (hc : ∀ x ∈ regular g, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (Coordinates f g U)) :
    Atlas μHE[2] μH[1] f g := by
  refine ⟨hf, hg, hs, ?_⟩
  intro x hx
  obtain ⟨W, ho, hw, ⟨C⟩⟩ := hc x hx
  exact ⟨W, ho, hw, ⟨C.toChart⟩⟩

end BKP.Coarea
