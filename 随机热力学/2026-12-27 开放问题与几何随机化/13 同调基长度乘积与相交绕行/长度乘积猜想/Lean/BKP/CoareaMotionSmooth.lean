module

public import BKP.CoareaMotionTree

/-!
# 从一阶可逆性恢复边界图的任意阶光滑性

一阶连续可微局部逆足以推出导数可逆。若坐标函数在开图域上是
任意阶光滑的，便可在每一点应用逆函数定理。不能只利用一点的
无穷阶光滑性来断言在某个公共邻域中逐点无穷阶光滑。
-/

@[expose] public noncomputable section

open Set Filter Bundle Manifold
open scoped Topology ContDiff Bundle

namespace BKP.Coarea.Motion

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

theorem smooth_inverse (e : OpenPartialHomeomorph Point Point) {p : Point}
    (hp : p ∈ e.target) (hf : ContDiffAt ℝ ∞ e (e.symm p))
    (hd : DifferentiableAt ℝ e.symm p) : ContDiffAt ℝ ∞ e.symm p := by
  have hc := hf.differentiableAt (by simp)
  have hi : e ∘ e.symm =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_target.mem_nhds hp] with z hz
    exact e.right_inv hz
  have he := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hc hd,fderiv_id] at he
  let L := fderiv ℝ e (e.symm p)
  have hs : Function.Surjective L.toLinearMap :=
    fun q ↦ ⟨fderiv ℝ e.symm p q,congr($he q)⟩
  have hj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hs
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hj,hs⟩).toContinuousLinearEquiv
  exact e.contDiffAt_symm (f₀' := A) hp hc.hasFDerivAt hf

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

def Smooth (C : Patch M) : Prop :=
  ContMDiffOn P J ∞ C.e C.e.source ∧ ContMDiffOn J P ∞ C.e.symm C.e.target

variable [IsManifold J ∞ M]

theorem smooth_chart (x : M) : ∃ C : Patch M, x ∈ C.e.target ∧ Smooth C := by
  let e := Isodiametric.e
  let d := e.symm.toHomeomorph.toOpenPartialHomeomorph
  let D := d.trans (chartAt Plane x).symm
  have hd : ContMDiff P J ∞ d := e.symm.toContinuousLinearMap.contMDiff
  have hi : ContMDiff J P ∞ d.symm := e.toContinuousLinearMap.contMDiff
  have hf : ContMDiffOn P J ∞ D D.source := by
    have h : ContMDiffOn J J ∞ (chartAt Plane x).symm (chartAt Plane x).target :=
      contMDiffOn_chart_symm
    exact h.comp hd.contMDiffOn (fun _ hp ↦ hp.2)
  have hb : ContMDiffOn J P ∞ D.symm D.target :=
    hi.comp_contMDiffOn ((contMDiffOn_chart (I := J) (x := x)).mono (fun _ hp ↦ hp.1))
  exact ⟨⟨D,hf.of_le (by simp),hb.of_le (by simp)⟩,⟨mem_chart_source Plane x,mem_univ _⟩,hf,hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- 光滑坐标有一阶连续可微的逆，就有光滑的逆。 -/
theorem smooth_of_coordinates (C : Patch M) (hc : ContMDiffOn J P ∞ C.e.symm C.e.target) :
    Smooth C := by
  refine ⟨?_,hc⟩
  intro p hp
  obtain ⟨D,hy,hd,hd'⟩ := smooth_chart (C.e p)
  let e := D.e.trans C.e.symm
  have he : p ∈ e.target := ⟨hp,hy⟩
  have hf : ContMDiffOn P P ∞ e e.source :=
    hc.comp (hd.mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
  have hh : ContMDiffOn P P 1 e.symm e.target :=
    (hd'.of_le (by simp)).comp (C.forward.mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
  have hi : ContMDiffAt P P ∞ e.symm p :=
    contMDiffAt_iff_contDiffAt.mpr (smooth_inverse e he
      ((hf.contMDiffAt (e.open_source.mem_nhds (e.map_target he))).contDiffAt)
      ((hh.contMDiffAt (e.open_target.mem_nhds he)).contDiffAt.differentiableAt one_ne_zero))
  have hd₁ : ContMDiffAt P J ∞ D.e (e.symm p) :=
    hd.contMDiffAt (D.e.open_source.mem_nhds (D.e.map_target hy))
  apply ContMDiffAt.contMDiffWithinAt
  apply (hd₁.comp p hi).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds he] with q hq
  exact (D.e.right_inv hq.2).symm



variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
/-- 从光滑标量与一条原图中的线性坐标得到整张光滑子浸没图。 -/
theorem smooth_adapted {f : M → ℝ} (hf : ContMDiff J L₁ ∞ f) {x : M}
    (hn : slope f x ≠ 0) :
    ∃ C : Patch M, x ∈ C.e.target ∧ Smooth C ∧ C.Adapted f := by
  obtain ⟨C,hx,_,hb⟩ := smooth_chart x
  obtain ⟨hg,hg'⟩ := C.local_nonzero hx ((hf x).of_le (by simp)) hn
  obtain ⟨B,hB⟩ := complement hg'
  let g := f ∘ C.e
  let p := C.e.symm x
  let L := (fderiv ℝ g p).prod B
  have hi : Function.Injective L.toLinearMap := hB
  have hs := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  let F := fun q : Point ↦ (g q,B q)
  have hd : ContDiffAt ℝ 1 F p := hg.prodMk B.contDiff.contDiffAt
  have ha : HasFDerivAt F (A : Point →L[ℝ] Point) p :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt.prodMk B.hasFDerivAt
  let e := hd.toOpenPartialHomeomorph F ha one_ne_zero
  have he : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source ha one_ne_zero
  have hinv : ContDiffAt ℝ 1 e.symm (F p) := hd.to_localInverse ha one_ne_zero
  let U := {q : Point | ContDiffAt ℝ 1 e.symm q}
  have hu : F p ∈ interior U :=
    mem_interior_iff_mem_nhds.mpr (hinv.eventually (by simp))
  let d := e.symm.restr U
  let E := d.trans C.e
  have he' : x ∈ E.target := ⟨hx,he,hu⟩
  have h₁ : ContMDiffOn P J 1 E E.source := by
    have hc : ContDiffOn ℝ 1 d d.source :=
      fun _ h ↦ (show ContDiffAt ℝ 1 e.symm _ from interior_subset h.2).contDiffWithinAt
    exact C.forward.comp ((contMDiffOn_iff_contDiffOn.mpr hc).mono (fun _ h ↦ h.1))
      (fun _ h ↦ h.2)
  have h₂ : ContMDiffOn J P ∞ E.symm E.target := by
    have hz : ContMDiffOn J L₁ ∞ (B ∘ C.e.symm) E.target :=
      B.contMDiff.comp_contMDiffOn (hb.mono (fun _ h ↦ h.1))
    apply (hf.contMDiffOn.prodMk_space hz).congr
    intro y hy
    change (f (C.e (C.e.symm y)),B (C.e.symm y)) = _
    rw [C.e.right_inv hy.1]
    rfl
  let D : Patch M := ⟨E,h₁,h₂.of_le (by simp)⟩
  refine ⟨D,he',smooth_of_coordinates D h₂,?_⟩
  intro q hq
  have h : e (e.symm q) = q := e.right_inv hq.1.1
  exact congrArg Prod.fst h

end BKP.Coarea.Motion
