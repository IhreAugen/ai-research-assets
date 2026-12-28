module

public import BKP.CoareaPolarSigned

/-!
# 边界定向的局部坐标工具

在原点附近的一张可微图中，面积密度连续非零，故缩图后同号。
反射纵坐标翻转面积密度，反射两个坐标保留面积密度并交换内外侧。
下文只在正则边界点使用这一微分计算。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

variable {e : OpenPartialHomeomorph X Point} {d : Point ≃ₜ Point}

def Regular (e : OpenPartialHomeomorph X Point) (x : X) : Prop :=
  ContMDiffAt J P 1 e x ∧ ContMDiffAt P J 1 e.symm (e x)

theorem Regular.post (h : Regular e x) (hd : ContDiffAt ℝ 1 d (e x))
    (hi : ContDiffAt ℝ 1 d.symm (d (e x))) : Regular (e.transHomeomorph d) x := by
  refine ⟨hd.contMDiffAt.comp x h.1,?_⟩
  have hb : ContMDiffAt P J 1 e.symm (d.symm (d (e x))) := by
    rw [d.symm_apply_apply]
    exact h.2
  exact hb.comp (d (e x)) hi.contMDiffAt

theorem post_area (vol : TopForm X) (h : Regular e x) {L : Point →L[ℝ] Point}
    (hi : HasFDerivAt d.symm L (d (e x))) :
    AreaForm.density vol (e.transHomeomorph d).symm (e.transHomeomorph d x) =
      jac L * AreaForm.density vol e.symm (e x) := by
  have hb : ContMDiffAt P J 1 e.symm (d.symm (d (e x))) := by
    rw [d.symm_apply_apply]
    exact h.2
  have he := area_jac vol hb hi
  rw [d.symm_apply_apply] at he
  exact he

theorem Regular.near [IsManifold J ∞ X] (h : Regular e x) : ∀ᶠ y in 𝓝 x, Regular e y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h.1).and
    (h.1.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h.2))

theorem Regular.nonzero [IsManifold J ∞ X] (h : Regular e x) (hx : x ∈ e.source) (hv : Orientation vol) :
    AreaForm.density vol e.symm (e x) ≠ 0 := by
  have hf : ContMDiffAt J P 1 e (e.symm (e x)) := by rw [e.left_inv hx]; exact h.1
  have eq : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with q hq
    exact e.right_inv hq
  have hcomp := mfderiv_comp (e x) (hf.mdifferentiableAt one_ne_zero)
    (h.2.mdifferentiableAt one_ne_zero)
  apply density_ne hv.ne
  have hl : LeftInverse (mfderiv J P e (e.symm (e x))) (mfderiv P J e.symm (e x)) := by
    intro v
    have h' := congr($hcomp v)
    rw [eq.mfderiv_eq,mfderiv_id] at h'
    exact h'.symm
  exact hl.injective

theorem Regular.constant_sign [IsManifold J ∞ X] (h : Regular e x) (hx : x ∈ e.source)
    (hv : Orientation vol) : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧
      ∀ᶠ y in 𝓝 x, 0 < k * AreaForm.density vol e.symm (e y) := by
  have hc := (density_continuousAt (vol := vol) hv.cont h.2).comp h.1.continuousAt
  rcases (h.nonzero hx hv).lt_or_gt with hneg|hpos
  · refine ⟨-1,Or.inr rfl,?_⟩
    filter_upwards [hc.eventually (Iio_mem_nhds hneg)] with y hy
    simpa using (show AreaForm.density vol e.symm (e y) < 0 from hy)
  refine ⟨1,Or.inl rfl,?_⟩
  filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with y hy
  simpa using (show 0 < AreaForm.density vol e.symm (e y) from hy)

/-- 反射纵坐标。横坐标的意义完全不变。 -/
def flipY : Point ≃ₜ Point where
  toFun q := (q.1,-q.2)
  invFun q := (q.1,-q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def flipYLin : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem flipY_positive (h : Regular e x) (hn : AreaForm.density vol e.symm (e x) < 0) :
    Positive vol (e.transHomeomorph flipY) x := by
  obtain ⟨hf,hi⟩ := h.post (d := flipY) flipYLin.contDiff.contDiffAt flipYLin.contDiff.contDiffAt
  refine ⟨hf,hi,?_⟩
  rw [post_area vol h (d := flipY) (L := flipYLin) flipYLin.hasFDerivAt]
  simpa [jac,flipYLin] using hn

theorem frame_of_sign (hx : x ∈ e.source) (hz : (e x).1 = 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < (e y).1) {k : ℝ} (hk : k = 1 ∨ k = -1)
    (hh : ∀ᶠ y in 𝓝 x, y ∈ frontier U → y ≠ x → Regular e y ∧
      0 < k * AreaForm.density vol e.symm (e y)) : Nonempty (Frame vol U x) := by
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp (he.and hh)
  rcases hk with rfl|rfl
  · refine ⟨⟨⟨e.restrOpen W ho,⟨hx,hm⟩,hz,fun _ hy ↦ (hw hy.2).1⟩,?_⟩⟩
    intro y hy hb hn
    obtain ⟨hr,hp⟩ := (hw hy.2).2 hb hn
    exact ⟨hr.1,hr.2,by simpa using hp⟩
  refine ⟨⟨⟨(e.transHomeomorph flipY).restrOpen W ho,⟨hx,hm⟩,hz,fun _ hy ↦ (hw hy.2).1⟩,?_⟩⟩
  intro y hy hb hn
  obtain ⟨hr,hp⟩ := (hw hy.2).2 hb hn
  exact flipY_positive hr (by simpa using hp)

/-- 缩小邻域后，局部相同的两个区域共用同一有向图。 -/
theorem Frame.transfer (A : Frame vol U x) (he : V =ᶠ[𝓝 x] U) :
    Nonempty (Frame vol V x) := by
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp (he.and (same_frontier he))
  refine ⟨⟨⟨A.e.restrOpen W ho,⟨A.mem,hm⟩,A.zero,fun y hy ↦
    (hw hy.2).1.trans (A.inside _ hy.1)⟩,?_⟩⟩
  exact fun y hy hb hn ↦ A.regular y hy.1 ((hw hy.2).2.mp hb) hn

end BKP.Coarea.Oriented
