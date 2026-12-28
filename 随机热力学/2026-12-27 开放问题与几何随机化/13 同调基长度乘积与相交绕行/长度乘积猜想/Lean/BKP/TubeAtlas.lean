module
public import BKP.TubeChange

/-!
# 封帽面的光滑图册

原曲面的图限制到开补集，与每张完整帽图一道组成封帽面的图册。
兼容性的四类转换分别通过原曲面、极坐标外环和闭帽分离得到。
-/

@[expose] public noncomputable section
open scoped Classical Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open Topology BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

def coordinates : Plane ≃L[ℝ] Point :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

def planar := coordinates.symm.toHomeomorph.toOpenPartialHomeomorph

lemma planar_diff : ContMDiff J₂ J₀ ∞ planar := coordinates.symm.toContinuousLinearMap.contMDiff

lemma planar_diff_inv : ContMDiff J₀ J₂ ∞ planar.symm := coordinates.toContinuousLinearMap.contMDiff

namespace System
variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

variable [Nonempty M]

def bodyChart (x : M) := S.fromSurface.symm.trans (chartAt Plane x)

def capChart (a : S.Side) := (S.attach_chart a).symm.trans planar

def chooseChart : S.Capped → OpenPartialHomeomorph S.Capped Plane
  | .base x => S.bodyChart x.val
  | .disk a _ => S.capChart a

lemma bodyChart_source (x : M) (hx : x ∈ S.fromSurface.source) :
    S.fromSurface x ∈ (S.bodyChart x).source :=
  ⟨S.fromSurface.map_source hx,show S.fromSurface.symm (S.fromSurface x) ∈
    (chartAt Plane x).source by rw [S.fromSurface.left_inv hx]; exact mem_chart_source _ _⟩

lemma choose_source (y : S.Capped) : y ∈ (S.chooseChart y).source := by
  cases y with
  | base x =>
    have h := S.bodyChart_source x.val (by rw [S.from_surface_source]; exact x.property)
    rw [S.from_surface_apply] at h
    exact h
  | disk a p => exact ⟨S.disk_target a p,mem_univ _⟩

instance cappedCharts : ChartedSpace Plane S.Capped where
  atlas := range S.bodyChart ∪ range S.capChart
  chartAt := S.chooseChart
  mem_chart_source := S.choose_source
  chart_mem_atlas := by
    intro y
    cases y with
    | base x => exact Or.inl ⟨x.val,rfl⟩
    | disk a p => exact Or.inr ⟨a,rfl⟩

instance cappedManifold : IsManifold J₀ ∞ S.Capped := by
  apply isManifold_of_contDiffOn
  intro e f he hf p hp
  change ContDiffWithinAt ℝ ∞ (e.symm.trans f) _ p
  have hz : p ∈ (e.symm.trans f).source := hp.1
  apply ContDiffAt.contDiffWithinAt
  rcases he with ⟨x,rfl⟩ | ⟨a,rfl⟩ <;> rcases hf with ⟨y,rfl⟩ | ⟨b,rfl⟩
  · exact smooth_between S.fromSurface S.fromSurface _ _ contMDiffOn_chart_symm
      contMDiffOn_chart (smooth_same _) p hz
  · exact smooth_between S.fromSurface (S.attach_chart b) _ _ contMDiffOn_chart_symm
      planar_diff.contMDiffOn (S.smooth_base_to_cap b) p hz
  · exact smooth_between (S.attach_chart a) S.fromSurface _ _ planar_diff_inv.contMDiffOn
      contMDiffOn_chart (S.smooth_cap_to_base a) p hz
  exact smooth_between (S.attach_chart a) (S.attach_chart b) _ _
    planar_diff_inv.contMDiffOn planar_diff.contMDiffOn (S.smooth_cap_to_cap a b) p hz

end System

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N Y : Type*}
  [TopologicalSpace N] [TopologicalSpace Y] [ChartedSpace E N]
  [ChartedSpace Plane Y] [IsManifold J₀ ∞ Y]

lemma smooth_embedding (e : OpenPartialHomeomorph N Y)
    (C : OpenPartialHomeomorph N Plane) (hC : ContMDiffOn 𝓘(ℝ,E) J₀ ∞ C C.source)
    (h : e.symm.trans C ∈ atlas Plane Y) {x : N} (hx : x ∈ e.source) (hc : x ∈ C.source) :
    ContMDiffAt 𝓘(ℝ,E) J₀ ∞ e x := by
  have he : C x ∈ (e.symm.trans C).target := ⟨C.map_source hc,
    show C.symm (C x) ∈ e.source by rwa [C.left_inv hc]⟩
  have hi := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas («I» := J₀) (n := ∞) h) he
  apply (hi.comp (f := C) _ (hC.contMDiffAt (C.open_source.mem_nhds hc))).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hc] with u hu
  exact congrArg e (C.left_inv hu).symm

lemma smooth_coordinates (e : OpenPartialHomeomorph N Y)
    (C : OpenPartialHomeomorph N Plane) (hC : ContMDiffOn J₀ 𝓘(ℝ,E) ∞ C.symm C.target)
    (h : e.symm.trans C ∈ atlas Plane Y) {x : Y} (hx : x ∈ e.target)
    (hc : e.symm x ∈ C.source) : ContMDiffAt J₀ 𝓘(ℝ,E) ∞ e.symm x := by
  have he : x ∈ (e.symm.trans C).source := ⟨hx,hc⟩
  have hi := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas («I» := J₀) (n := ∞) h) he
  apply ((hC.contMDiffAt (C.open_target.mem_nhds (C.map_source hc))).comp
    (f := e.symm.trans C) x hi).congr_of_eventuallyEq
  filter_upwards [(e.symm.trans C).open_source.mem_nhds he] with u hu
  exact (C.left_inv (show e.symm u ∈ C.source from hu.2)).symm

end General

namespace System
variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

variable [Nonempty M]

lemma body_mem_atlas (x : M) : S.bodyChart x ∈ atlas Plane S.Capped :=
  Or.inl ⟨x,rfl⟩

lemma cap_mem_atlas (a : S.Side) : S.capChart a ∈ atlas Plane S.Capped :=
  Or.inr ⟨a,rfl⟩

theorem surface_smooth :
    ContMDiffOn J₀ J₀ ∞ S.fromSurface S.fromSurface.source := by
  intro x hx
  exact (smooth_embedding S.fromSurface (chartAt Plane x) contMDiffOn_chart
    (S.body_mem_atlas x) hx (mem_chart_source _ _)).contMDiffWithinAt

theorem surface_smooth_symm :
    ContMDiffOn J₀ J₀ ∞ S.fromSurface.symm S.fromSurface.target := by
  intro x hx
  exact (smooth_coordinates S.fromSurface (chartAt Plane (S.fromSurface.symm x))
    contMDiffOn_chart_symm (S.body_mem_atlas _) hx (mem_chart_source _ _)).contMDiffWithinAt

theorem attach_smooth (a : S.Side) :
    ContMDiffOn J₂ J₀ ∞ (S.attach_chart a) (S.attach_chart a).source := by
  intro p hp
  exact (smooth_embedding (S.attach_chart a) planar planar_diff.contMDiffOn
    (S.cap_mem_atlas a) hp (mem_univ _)).contMDiffWithinAt

theorem attach_smooth_symm (a : S.Side) :
    ContMDiffOn J₀ J₂ ∞ (S.attach_chart a).symm (S.attach_chart a).target := by
  intro p hp
  exact (smooth_coordinates (S.attach_chart a) planar planar_diff_inv.contMDiffOn
    (S.cap_mem_atlas a) hp (mem_univ _)).contMDiffWithinAt

end System
end BKP.Tube
