module

public import BKP.CanonicalSurface
public import Mathlib.Topology.Covering.AddCircle

/-!
# 非空的具体模型：方形平坦环面

由平面到两个单位加法圆的商映射构造光滑图册。重叠处的坐标变换
局部就是平移，所以同一欧氏内积与正向二形式在所有图中相容。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open scoped Topology Bundle ContDiff RealInnerProductSpace Classical

namespace BKP.ExampleTorus

local notation "J" => 𝓘(ℝ, Plane)

abbrev Circle := AddCircle (1 : ℝ)

/-- 保持两圆乘积的拓扑，不继承其最大值距离。 -/
def T := Circle × Circle

instance topology : TopologicalSpace T := inferInstanceAs (TopologicalSpace (Circle × Circle))
instance hausdorff : T2Space T := inferInstanceAs (T2Space (Circle × Circle))
instance compact : CompactSpace T := inferInstanceAs (CompactSpace (Circle × Circle))
instance connected : ConnectedSpace T := inferInstanceAs (ConnectedSpace (Circle × Circle))
instance group : AddCommGroup T := inferInstanceAs (AddCommGroup (Circle × Circle))

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def wrap : ℝ → Circle := (↑)

theorem wrap_local : IsLocalHomeomorph wrap := AddCircle.isLocalHomeomorph_coe (1 : ℝ)

theorem wrap_onto : Surjective wrap := QuotientAddGroup.mk_surjective

def quotient (v : Plane) : T :=
  (wrap (Tube.coordinates v).1,wrap (Tube.coordinates v).2)

theorem quotient_add (v w : Plane) : quotient (v+w) = quotient v + quotient w := by
  simp [quotient,wrap,map_add]
  rfl

theorem quotient_sub (v w : Plane) : quotient (v-w) = quotient v - quotient w := by
  simp [quotient,wrap,map_sub]
  rfl

theorem quotient_onto : Surjective quotient := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := wrap_onto x
  obtain ⟨v,rfl⟩ := wrap_onto y
  exact ⟨Tube.coordinates.symm (u,v),by simp [quotient]⟩

theorem quotient_local : IsLocalHomeomorph quotient := by
  have h : IsLocalHomeomorph (Prod.map wrap wrap) := by
    intro p
    obtain ⟨e,he,he'⟩ := wrap_local p.1
    obtain ⟨f,hf,hf'⟩ := wrap_local p.2
    refine ⟨e.prod f,⟨he,hf⟩,?_⟩
    exact congrArg₂ Prod.map he' hf'
  exact h.comp Tube.coordinates.toHomeomorph.isLocalHomeomorph

def chart (x : T) := quotient_local.localInverseAt (quotient_onto x).choose

theorem chart_source (x : T) : x ∈ (chart x).source := by
  have h := quotient_local.apply_self_mem_localInverseAt_source (x := (quotient_onto x).choose)
  rwa [(quotient_onto x).choose_spec] at h

theorem chart_inverse (x : T) : ⇑(chart x).symm = quotient :=
  quotient_local.localInverseAt_symm _

instance charts : ChartedSpace Plane T where
  atlas := range chart
  chartAt := chart
  mem_chart_source := chart_source
  chart_mem_atlas x := mem_range_self x

theorem chart_quotient (x : T) {p : Plane} (hp : quotient p ∈ (chart x).source) :
    quotient (chart x (quotient p)) = quotient p := by
  exact (congrFun (chart_inverse x) _).symm.trans ((chart x).left_inv hp)

/-- 局部单射性保证两张逆图的差在小邻域内保持常数。 -/
theorem translation (x : T) (p : Plane) (hp : quotient p ∈ (chart x).source) :
    (chart x ∘ quotient) =ᶠ[𝓝 p] (fun z ↦ z + (chart x (quotient p) - p)) := by
  let a := chart x (quotient p)
  let U := (quotient_local.localInverseAt a).target
  have hn : U ∈ 𝓝 a := (quotient_local.localInverseAt a).open_target.mem_nhds
    (quotient_local.self_mem_localInverseAt_target (x := a))
  have hh : ContinuousAt (chart x ∘ quotient) p :=
    ((chart x).continuousOn.continuousAt ((chart x).open_source.mem_nhds hp)).comp
      quotient_local.continuous.continuousAt
  have hh' : ContinuousAt (fun z ↦ z + (a - p)) p := by fun_prop
  have hd : U ∈ 𝓝 (p + (a - p)) := by simpa [add_comm] using hn
  filter_upwards [quotient_local.continuous.continuousAt.preimage_mem_nhds
    ((chart x).open_source.mem_nhds hp),hh.preimage_mem_nhds hn,hh'.preimage_mem_nhds hd]
    with z hz hu hv
  apply quotient_local.injOn_localInverseAt_target (x := a) hu hv
  change quotient (chart x (quotient z)) = quotient (z + (a - p))
  rw [quotient_add,quotient_sub,chart_quotient x hz,
    show quotient a = quotient p from chart_quotient x hp,sub_self,add_zero]

instance manifold : IsManifold J ∞ T := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ p hp
  change ContDiffWithinAt ℝ ∞ (chart y ∘ (chart x).symm) _ p
  have hy : (chart x).symm p ∈ (chart y).source := hp.1.2
  rw [chart_inverse] at hy ⊢
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (translation y p hy)
    |>.contDiffWithinAt

theorem tangent_identity (x y : T) (hy : y ∈ (chart x).source) :
    tangentCoordChange J x y y = ContinuousLinearMap.id ℝ Plane := by
  rw [tangentCoordChange_def]
  change fderivWithin ℝ (chart y ∘ (chart x).symm) (range (id : Plane → Plane)) (chart x y) = _
  rw [range_id,fderivWithin_univ,chart_inverse]
  have h : quotient (chart x y) = y := (congrFun (chart_inverse x) _).symm.trans
    ((chart x).left_inv hy)
  have hh := translation y (chart x y) (by rw [h]; exact chart_source y)
  rw [hh.fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) _).add_const _).fderiv

theorem axes (x y : T) (hy : y ∈ (chart x).source) (v : Plane) :
    (Tube.Smoothing.tangent x).symmL ℝ y v = v := by
  change (trivializationAt Plane (TangentSpace J) x).symmL ℝ y v = v
  rw [TangentBundle.symmL_trivializationAt_eq_core («I» := J) hy]
  exact congrArg (fun L : Plane →L[ℝ] Plane ↦ L v) (tangent_identity x y hy)

open Tube.Smoothing

def dot : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ

theorem dot_pos (v : Plane) (h : v ≠ 0) : 0 < dot v v :=
  (real_inner_self_pos (x := v)).mpr h

theorem dot_symm (v w : Plane) : dot v w = dot w v := real_inner_comm w v

/-- 商图拉回的度量矩阵恒为单位矩阵。 -/
def flat : Bundle.ContMDiffRiemannianMetric J ∞ Plane (fun x : T ↦ TangentSpace J x) where
  inner _ := dot
  symm _ := dot_symm
  pos _ := dot_pos
  isVonNBounded x := fiber_bounded x dot dot_pos
  contMDiff := by
    intro x
    have hx : x ∈ (bundle x).baseSet := FiberBundle.mem_baseSet_trivializationAt' _
    apply ((bundle x).contMDiffAt_section_iff (IB := J) hx).mpr
    apply (contMDiffAt_const (c := dot)).congr_of_eventuallyEq
    filter_upwards [(chart x).open_source.mem_nhds (chart_source x)] with y hy
    change coords x y dot = dot
    ext v w
    rw [coords_apply _ _ _ (show y ∈ (tangent x).baseSet from hy),axes x y hy,axes x y hy]
    rfl

instance euclidean : RiemannianBundle (fun x : T ↦ TangentSpace J x) :=
  ⟨flat.toRiemannianMetric⟩

instance euclidean_smooth :
    IsContMDiffRiemannianBundle J ∞ Plane (fun x : T ↦ TangentSpace J x) :=
  ⟨flat.inner,flat.contMDiff,fun _ _ _ ↦ rfl⟩

local instance plane_dim : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩

def planeArea : Plane [⋀^Fin 2]→L[ℝ] ℝ :=
  Tube.Volume.base.orientation.volumeForm.mkContinuous 1
    (fun v ↦ by simpa using Tube.Volume.base.orientation.abs_volumeForm_apply_le v)

theorem planeArea_ne : planeArea ≠ 0 := by
  intro h
  have he := congrArg (fun L : Plane [⋀^Fin 2]→L[ℝ] ℝ ↦ L Tube.Volume.base) h
  change Tube.Volume.base.orientation.volumeForm Tube.Volume.base = 0 at he
  have ht := Tube.Volume.base.orientation.volumeForm_robust'
    (EuclideanSpace.basisFun (Fin 2) ℝ) Tube.Volume.base
  change _ = |Tube.Volume.base.det Tube.Volume.base| at ht
  rw [he,Module.Basis.det_self] at ht
  norm_num at ht

/-- 相同的有向面积形式在各张图中拼成处处非零的连续截面。 -/
theorem oriented : CanonicalSurface.Orientable T := by
  let vol : Tube.Volume.TopForm T := fun _ ↦ planeArea
  refine ⟨vol,fun _ ↦ planeArea_ne,continuous_iff_continuousAt.mpr ?_⟩
  intro x
  apply (continuousAt_continuousAlternatingMap_bundle (Tube.Volume.sectionOf vol)).mpr
  refine ⟨continuousAt_id,?_⟩
  apply (continuousAt_const (y := planeArea)).congr_of_eventuallyEq
  filter_upwards [(chart x).open_source.mem_nhds (chart_source x)] with y hy
  change Tube.Volume.coord vol x y = planeArea
  ext v
  rw [Tube.Volume.coord_apply]
  change planeArea (fun i ↦ (tangent x).symmL ℝ y (v i)) = planeArea v
  simp only [axes x y hy]

/-- 由平坦张量的黎曼路径长度诱导的距离。 -/
instance intrinsic : MetricSpace T := CanonicalSurface.metric T

instance metric_is : IsRiemannianManifold J T := CanonicalSurface.metric_is T

theorem intrinsic_distance (x y : T) :
    edist x y = riemannianEDist J x y := rfl

theorem surface_oriented : SurfaceOrientable T :=
  (CanonicalSurface.orientable_iff T).mp oriented

theorem finite_homology (R : Type*) [CommRing R] :
    Module.Finite R (H1 R T) := surface_H1_finite R

end BKP.ExampleTorus
