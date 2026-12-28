module
public import BKP.TubeClosed

/-!
# 切面与扩展帽坐标的变换

从原曲面的开补集到封帽面有自然的部分同胚。与帽坐标转换时，
正向恰为外环参数化，反向由局部微分同胚给出。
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

variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

namespace System
variable [Nonempty M]

include S in
lemma space_nonempty : (Seam.space A).Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · have he : Seam.space (∅ : Finset (Seam.Loop M)) = univ := by
      simp [Seam.space,Seam.removed]
    rw [he]; exact univ_nonempty
  exact ⟨_,S.rim_inside (S.front ⟨i,hi⟩) 0 ⟨half_pos S.pos,half_lt_self S.pos⟩⟩

def fromSurface : OpenPartialHomeomorph M S.Capped :=
  let _ : Nonempty ↥(Seam.space A) := S.space_nonempty.to_subtype
  let v := (Seam.space_open A).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let b := S.base_open.toOpenPartialHomeomorph _
  v.symm.trans b

lemma from_surface_source : S.fromSurface.source = Seam.space A := by
  let _ : Nonempty ↥(Seam.space A) := S.space_nonempty.to_subtype
  let v := (Seam.space_open A).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let b := S.base_open.toOpenPartialHomeomorph _
  change (v.symm.trans b).source = _
  rw [OpenPartialHomeomorph.trans_source,show b.source = univ from rfl,preimage_univ,
    inter_univ]
  change (Subtype.val : ↥(Seam.space A) → M) '' univ = _
  rw [image_univ,Subtype.range_val]

lemma from_surface_target :
    S.fromSurface.target = range (Capped.base (S := S)) := by
  let _ : Nonempty ↥(Seam.space A) := S.space_nonempty.to_subtype
  let v := (Seam.space_open A).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let b := S.base_open.toOpenPartialHomeomorph _
  change (v.symm.trans b).target = _
  rw [OpenPartialHomeomorph.trans_target,show v.symm.target = univ from rfl,
    preimage_univ,inter_univ]
  change Capped.base '' univ = _
  rw [image_univ]

lemma from_surface_apply (x : ↥(Seam.space A)) :
    S.fromSurface x.val = Capped.base x := by
  let _ : Nonempty ↥(Seam.space A) := S.space_nonempty.to_subtype
  let v := (Seam.space_open A).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  have h : v.symm x.val = x := v.left_inv (mem_univ x)
  change Capped.base (v.symm x.val) = _
  rw [h]

lemma from_surface_symm (x : ↥(Seam.space A)) :
    S.fromSurface.symm (Capped.base x) = x.val := by
  rw [← S.from_surface_apply,S.fromSurface.left_inv (by rw [S.from_surface_source]; exact x.property)]

lemma overlap (a : S.Side) {p : Point} (hp : p ∈ S.shell a) :
    S.fromSurface.symm (S.attach_chart a p) = S.ann a p := by
  rw [S.attach_chart_apply,S.attach_base _ _ hp,S.from_surface_symm]

lemma smooth_cap_to_base (a : S.Side) (p : Point) (hp : p ∈ (S.attach_chart a).source)
    (h : S.attach_chart a p ∈ S.fromSurface.target) :
    ContMDiffAt J₂ J₀ ∞ (S.fromSurface.symm ∘ S.attach_chart a) p := by
  rw [S.from_surface_target] at h
  have hs := (S.attach_in_base_iff a hp).mp h
  apply (S.shell_regular a hs).1.congr_of_eventuallyEq
  filter_upwards [(S.shell_open a).mem_nhds hs] with q hq
  exact S.overlap a hq

lemma smooth_base_to_cap (a : S.Side) (x : M) (hx : x ∈ S.fromSurface.source)
    (h : S.fromSurface x ∈ (S.attach_chart a).target) :
    ContMDiffAt J₀ J₂ ∞ ((S.attach_chart a).symm ∘ S.fromSurface) x := by
  let F := (S.attach_chart a).symm ∘ S.fromSurface
  have hc : ContinuousAt F x := ((S.attach_chart a).continuousAt_symm h).comp
    (S.fromSurface.continuousAt hx)
  have hv : ∀ᶠ y in 𝓝 x, F y ∈ S.shell a ∧ S.ann a (F y) = y := by
    filter_upwards [S.fromSurface.open_source.mem_nhds hx,
      (S.fromSurface.continuousAt hx).eventually ((S.attach_chart a).open_target.mem_nhds h)]
      with y hy ht
    have hp : F y ∈ S.patch a := (S.attach_chart a).map_target ht
    have he : S.attach_chart a (F y) = S.fromSurface y := (S.attach_chart a).right_inv ht
    have hs : F y ∈ S.shell a := by
      apply (S.attach_in_base_iff a hp).mp
      rw [← S.from_surface_target,← S.attach_chart_apply,he]
      exact S.fromSurface.map_source hy
    exact ⟨hs,by rw [← S.overlap a hs,he,S.fromSurface.left_inv hy]⟩
  obtain ⟨_,e,he,heq,hi⟩ := S.shell_regular a hv.self_of_nhds.1
  rw [hv.self_of_nhds.2] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards [hc.eventually heq,hc.eventually (e.open_source.mem_nhds he),hv] with y hy hm hu
  have hl : e (F y) = y := hy.symm.trans hu.2
  exact (e.left_inv hm).symm.trans (congrArg e.symm hl)

end System

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N Y : Type*}
  [TopologicalSpace N] [TopologicalSpace Y] [ChartedSpace E N]

lemma smooth_same (e : OpenPartialHomeomorph N Y) (x : N) (hx : x ∈ e.source)
    (_ : e x ∈ e.target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e.symm ∘ e) x := by
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact e.left_inv hz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*}
  [TopologicalSpace P] [ChartedSpace F P]

/-- 改换局部模型空间时，在两端复合光滑坐标。 -/
lemma smooth_between (e : OpenPartialHomeomorph N Y) (f : OpenPartialHomeomorph P Y)
    (C : OpenPartialHomeomorph N Plane) (D : OpenPartialHomeomorph P Plane)
    (hC : ContMDiffOn J₀ 𝓘(ℝ,E) ∞ C.symm C.target)
    (hD : ContMDiffOn 𝓘(ℝ,F) J₀ ∞ D D.source)
    (h : ∀ x ∈ e.source, e x ∈ f.target → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (f.symm ∘ e) x)
    (z : Plane) (hz : z ∈ ((e.symm.trans C).symm.trans (f.symm.trans D)).source) :
    ContDiffAt ℝ ∞ ((e.symm.trans C).symm.trans (f.symm.trans D)) z := by
  have hc : z ∈ C.target := hz.1.1
  have he : C.symm z ∈ e.source := hz.1.2
  have hf : e (C.symm z) ∈ f.target := hz.2.1
  have hd : f.symm (e (C.symm z)) ∈ D.source := hz.2.2
  exact contMDiffAt_iff_contDiffAt.mp
    ((hD.contMDiffAt (D.open_source.mem_nhds hd)).comp (f := (f.symm ∘ e) ∘ C.symm) z
      ((h _ he hf).comp z (hC.contMDiffAt (C.open_target.mem_nhds hc))))

end General

namespace System

lemma smooth_cap_to_cap (a b : S.Side) (p : Point)
    (hp : p ∈ (S.attach_chart a).source)
    (h : S.attach_chart a p ∈ (S.attach_chart b).target) :
    ContMDiffAt J₂ J₂ ∞ ((S.attach_chart b).symm ∘ S.attach_chart a) p := by
  have hab : a = b := by
    by_contra hn
    exact Set.disjoint_left.mp (S.chart_apart hn) ((S.attach_chart a).map_source hp) h
  subst b
  exact smooth_same _ _ hp h

end System
end BKP.Tube
