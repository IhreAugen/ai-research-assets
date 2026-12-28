module
public import BKP.DistanceSlope
public import BKP.VelocityField

/-!
# 沿闭测地线取距离势

在当前点的后方取一段足够短的弧。取到弧起点的距离乘以常速，
得到一个局部光滑函数。沿曲线的微分等于与速度作内积。
-/

@[expose] public noncomputable section
namespace BKP.GeodesicODE
open Set Filter Manifold Bundle Function unitInterval
open scoped ContDiff Bundle Topology RealInnerProductSpace
local notation "J" => 𝓘(ℝ, Plane)
local notation "R₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]

omit [ChartedSpace Plane M] [IsManifold J ∞ M] in
theorem local_metric (c : ClosedGeodesic M) (u : ℝ) :
    ∃ U ∈ 𝓝 u, ∀ s ∈ U, ∀ r ∈ U, dist (Rounding.run c.path s) (Rounding.run c.path r) =
      c.len * |s - r| := by
  let z := AddCircle.equivIco (1:ℝ) 0 (u : AddCircle (1:ℝ))
  let s : I := ⟨z.val,z.property.1,by simpa using z.property.2.le⟩
  have hs : ((s : ℝ) : AddCircle (1:ℝ)) = (u : AddCircle (1:ℝ)) :=
    AddCircle.coe_equivIco (a := 0) (y := (u : AddCircle (1:ℝ)))
  let a : ℝ → ℝ := fun t => c.len * (t-u)
  have he : Rounding.run c.path = Pair.run c s 1 ∘ a := by
    funext t
    simp only [Rounding.run,Function.comp_apply,Pair.run,a,one_mul,
      mul_div_cancel_left₀ _ c.len_pos.ne',AddCircle.coe_add,hs,AddCircle.coe_sub,add_sub_cancel]
    rfl
  obtain ⟨δ,hδ,h⟩ := Pair.run_isometry c s
  refine ⟨{r | |a r| < δ},?_,?_⟩
  · have hc : Continuous (fun r => |a r|) := by unfold a; fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (show |a u| < δ by simpa [a])
  · intro v hv w hw
    rw [he, Function.comp_apply, Function.comp_apply,h (a v) (a w) hv hw]
    simp [a,← mul_sub,abs_mul,c.len_pos.le]

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem smooth (c : ClosedGeodesic M) (s : ℝ) :
    ContMDiffAt R₁ J ∞ (Rounding.run c.path) s :=
  VelocityField.smooth (Rounding.run_continuous c.path).continuousAt
    (Intersection.geodesic_periodic c s)

theorem speed (c : ClosedGeodesic M) (s : ℝ) :
    ‖mfderiv R₁ J (Rounding.run c.path) s 1‖ = c.len := by
  obtain ⟨U,hU,h⟩ := local_metric c s
  have hd := Tube.velocity_limit ((smooth c s).mdifferentiableAt (by simp))
  apply tendsto_nhds_unique hd
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with t ht hst
  have hs : 0 < t - s := sub_pos.mpr hst
  rw [h s (mem_of_mem_nhds hU) t ht,abs_sub_comm,abs_of_pos hs,mul_div_cancel_right₀ _ hs.ne']

/-- 光滑距离势沿所选弧线性增长。 -/
theorem potential (c : ClosedGeodesic M) (t : ℝ) :
    ∃ (φ : M → ℝ) (a : ℝ), (∀ y z, φ z - φ y ≤ c.len * dist y z) ∧
      (∀ᶠ y in 𝓝 (Rounding.run c.path t), ContMDiffAt J R₁ ∞ φ y) ∧
      ∀ᶠ s in 𝓝 t, φ (Rounding.run c.path s) = c.len ^ 2 * (s - a) := by
  let u := Rounding.run c.path
  have hu : Continuous u := Rounding.run_continuous c.path
  obtain ⟨U,hU,h⟩ := local_metric c t
  have hs := hu.continuousAt.eventually (CoreIntegral.Drawing.square_near (u t))
  obtain ⟨a,ha,haU,ha'⟩ := ((show ∀ᶠ a in 𝓝[<] t, a < t from self_mem_nhdsWithin).and
    ((show ∀ᶠ a in 𝓝[<] t, a ∈ U from mem_nhdsWithin_of_mem_nhds hU).and
      (hs.filter_mono nhdsWithin_le_nhds))).exists
  have hat : a < t := ha
  have hn : u t ≠ u a := by
    rw [← dist_pos,show dist (u t) (u a) = _ from h t (mem_of_mem_nhds hU) a haU]
    exact mul_pos c.len_pos (abs_pos.mpr (sub_ne_zero.mpr hat.ne'))
  refine ⟨fun z => c.len * dist z (u a), a, ?_,?_,?_⟩
  · intro y z
    rw [← mul_sub,dist_comm y z]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (dist_triangle _ _ _)) c.len_pos.le
  · filter_upwards [ha', isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      (show u t ≠ u a from hn)] with y hy hy'
    have hne : dist y (u a) ≠ 0 := dist_ne_zero.mpr hy'
    have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (dist y (u a) ^ 2) :=
      contDiffAt_id.sqrt (show dist y (u a) ^ 2 ≠ (0:ℝ) from pow_ne_zero 2 hne)
    have hm : ContMDiffAt J R₁ ∞ (fun z : M => Real.sqrt (dist z (u a)^2)) y :=
      (contMDiffAt_iff_contDiffAt.mpr hsqrt).comp y hy
    simp only [Real.sqrt_sq (dist_nonneg (α := M))] at hm
    exact contMDiffAt_const.mul hm
  · filter_upwards [hU,Ioi_mem_nhds hat] with s hs hst
    change c.len * dist (Rounding.run c.path s) (Rounding.run c.path a) = _
    rw [h _ hs _ haU,abs_of_pos (sub_pos.mpr hst)]
    ring

theorem calibrated (c : ClosedGeodesic M) (t : ℝ) :
    ∃ φ : M → ℝ, (∀ y z, φ z - φ y ≤ c.len * dist y z) ∧
      (∀ᶠ y in 𝓝 (Rounding.run c.path t), ContMDiffAt J R₁ ∞ φ y) ∧
      ∀ᶠ s in 𝓝 t, ∀ v : TangentSpace J (Rounding.run c.path s),
        ⟪mfderiv R₁ J (Rounding.run c.path) s 1,v⟫ = mvfderiv J φ (Rounding.run c.path s) v := by
  obtain ⟨φ,a,hl,hφ,h⟩ := potential c t
  refine ⟨φ,hl,hφ,?_⟩
  filter_upwards [(Rounding.run_continuous c.path).continuousAt.eventually hφ,
    eventually_eventually_nhds.mpr h] with s hs he
  have hf := hs.mdifferentiableAt (by simp)
  refine saturated (mvfderiv J φ (Rounding.run c.path s)) (bound hf hl) (speed c s) ?_
  have hd : HasDerivAt (fun r : ℝ => c.len^2 * (r-a)) (c.len^2) s := by
    simpa using ((hasDerivAt_id' s).sub_const a).const_mul (c.len^2)
  exact (derivative ((smooth c s).mdifferentiableAt (by simp)) hf).unique
    (hd.congr_of_eventuallyEq he)

end BKP.GeodesicODE
