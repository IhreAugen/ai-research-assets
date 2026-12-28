module
public import BKP.SignedJacobian

/-!
# 单圈的整数读数满足反对称交换律

任意两条光滑单圈可以有无穷多个相切点。将一方的截线平移至横坐标限制
在另一条圈上的正则值。线性积分不变，平移后的几何交点全部横截。
按交点比较两边的局部跳跃，得到整数反对称性。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Intersection

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 95000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

namespace Ribbon
variable (B C : Ribbon M) {r s : ℝ}

/-- 一维沙尔定理足够，交点参数允许来自任意周期。 -/
theorem regular_shift (hs : |s| < C.width) :
    ∃ r : ℝ, 0 < r ∧ |r| < B.width ∧
      Ball.RegularOn (B.level ∘ C.axis s) r (C.axis s ⁻¹' B.zone) := by
  have he : volume (Ioo 0 B.width) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr B.pos)).ne'
  have hd : ∀ t ∈ C.axis s ⁻¹' B.zone, DifferentiableAt ℝ (B.level ∘ C.axis s) t :=
    fun t ht => (B.derivative C hs t ht).differentiableAt
  obtain ⟨r,hr,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae he
    (ae_restrict_of_ae (Ball.ae_regularOn hd))
  exact ⟨r,hr.1,by rw [abs_of_pos hr.1]; exact hr.2,h⟩

variable [IsManifold J ∞ M] (V : SignedVolume M)

def row := (B.potential B.center_lt (B.face V)).functional

lemma agreed (hr : |r| < B.width) (hs : |s| < C.width)
    (hreg : Ball.RegularOn (B.level ∘ C.axis s) r (C.axis s ⁻¹' B.zone))
    (t u : I) (he : C.loop hs t = B.loop hr u) :
    ∃ w, (B.potential hr (B.face V)).Jumps (C.loop hs) t w ∧
      (C.potential hs (-C.face V)).Jumps (B.loop hr) u w := by
  have h₁ : C.axis s t ∈ B.zone := by
    change C.loop hs t ∈ B.zone
    rw [he]
    exact B.mem_zone (u,r) hr
  have h₂ : B.axis r u ∈ C.zone := by
    change B.loop hr u ∈ C.zone
    rw [← he]
    exact C.mem_zone (t,s) hs
  have h₃ : (B.level ∘ C.axis s) t = r :=
    (congrArg B.level he).trans (B.level_axis hr u)
  obtain ⟨d,hd,hn⟩ := hreg t h₁ h₃
  have ht := B.derivative C hs t h₁
  have hu := C.derivative B hr u h₂
  have hn' : B.vertical (C.U (t,s)) (C.tangent (t,s)) ≠ 0 := fun hz => hn ((hd.unique ht).trans hz)
  obtain ⟨hm,hw⟩ := B.swap_at_crossing C V (z := (u,r)) (w := (t,s)) hr hs he.symm hn'
  refine ⟨_,B.jump C hr hs _ t ⟨u,he.symm⟩ ht hn',?_⟩
  have hh := C.jump B hs hr (-C.face V) u ⟨t,he⟩ hu hm
  unfold axis at hh
  rw [← hw] at hh
  exact hh

theorem exchange : B.row V C.cls = - C.row V B.cls := by
  obtain ⟨r,hr,hw,hs⟩ := B.regular_shift C C.center_lt
  have h := Potential.compare (B.potential hw (B.face V))
    (C.potential C.center_lt (-C.face V)) (C.loop C.center_lt) (B.loop hw)
    (C.simple C.center_lt) (B.simple hw) (B.quiet hw _ _) (C.quiet C.center_lt _ _)
    (fun t u _ _ => B.agreed C V hw C.center_lt hs t u)
  rw [B.translate hw hr.le] at h
  have h' := C.rescale C.center_lt (C.face V) (-1) (B.loop hw)
  rw [neg_one_mul,neg_one_mul] at h'
  rw [h',B.homology hw] at h
  exact h

theorem self_zero : B.row V B.cls = 0 := by
  have h := B.exchange B V
  omega

end Ribbon
end BKP.Intersection
