module

public import BKP.CoareaMollify
public import BKP.CoareaSubmersion
public import BKP.AreaPositive
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# 任意精度的光滑坐标与局部磨光

在中心点把拉回度量固定为正交坐标。通过此前的点对双向比较，
原函数在这些坐标下是 r-Lipschitz，磨光后换回曲面仅付出第二个因子 r。
坐标邻域的选择只依赖 r，之后可任意缩小数值误差。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Smoothing

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]

theorem smooth_chart (x : M) : ∃ C : Patch M, x ∈ C.e.target ∧
    ContMDiffOn J P ∞ C.e.symm C.e.target := by
  let e := Isodiametric.e
  let d := e.symm.toHomeomorph.toOpenPartialHomeomorph
  let D := d.trans (chartAt Plane x).symm
  have hd : ContMDiff P J 1 d := e.symm.toContinuousLinearMap.contMDiff
  have hi : ContMDiff J P ∞ d.symm := e.toContinuousLinearMap.contMDiff
  have hf : ContMDiffOn P J 1 D D.source := by
    have h : ContMDiffOn J J 1 (chartAt Plane x).symm (chartAt Plane x).target :=
      contMDiffOn_chart_symm
    exact h.comp hd.contMDiffOn (fun _ hp ↦ hp.2)
  have hb : ContMDiffOn J P ∞ D.symm D.target :=
    hi.comp_contMDiffOn ((contMDiffOn_chart (I := J) (x := x)).mono (fun _ hp ↦ hp.1))
  exact ⟨⟨D,hf,hb.of_le (by simp)⟩, ⟨mem_chart_source Plane x, Set.mem_univ _⟩, hb⟩

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 同一张图上的全部点对同时满足近等距估计。 -/
theorem smooth_frame (x : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ (U : Set M) (A : M → Plane), IsOpen U ∧ x ∈ U ∧ ContMDiffOn J J ∞ A U ∧
      ∀ y ∈ U, ∀ z ∈ U, dist y z ≤ (r : ℝ) * dist (A y) (A z) ∧
        dist (A y) (A z) ≤ (r : ℝ) * dist y z := by
  obtain ⟨C,hx,hc⟩ := smooth_chart x
  let p := C.e.symm x
  let L := (C.form p).frameLinear
  obtain ⟨W,ho,hw,hs,hb⟩ := C.pullback.freezing p (C.e.map_target hx) r hr
  let U := C.e.target ∩ C.e.symm ⁻¹' W
  have ha : ContMDiffOn J J ∞ (L ∘ C.e.symm) U :=
    L.contMDiff.comp_contMDiffOn (hc.mono inter_subset_left)
  refine ⟨U,L ∘ C.e.symm,C.e.isOpen_inter_preimage_symm ho,⟨hx,hw⟩,ha,?_⟩
  intro y hy z hz
  have h := hb (C.e.symm y) hy.2 (C.e.symm z) hz.2
  rw [← Form.frame_dist (C.tensor.pos p (C.e.map_target hx)), C.e.right_inv hy.1,
    C.e.right_inv hz.1] at h
  exact h

/-- 逼近区间与光滑性仅要求在 U 中，后续会用支撑在 U 内的单位分解粘合。 -/
def CanApproximate (u : M → ℝ) (K : ℝ≥0) (U : Set M) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ g : M → ℝ,
    ContMDiffOn J L₁ ∞ g U ∧ LipschitzOnWith K g U ∧ ∀ y ∈ U, |g y - u y| ≤ δ

theorem local_smooth {u : M → ℝ} (hu : LipschitzWith 1 u) {r : ℝ≥0} (hr : 1 < r)
    (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ CanApproximate u (r*r) U := by
  obtain ⟨U,A,ho,hx,hA,hb⟩ := smooth_frame x hr
  refine ⟨U,ho,hx,?_⟩
  intro δ hδ
  have he : ∀ y ∈ U, ∀ z ∈ U, dist (u y) (u z) ≤ (r : ℝ) * dist (A y) (A z) := by
    intro y hy z hz
    exact (show dist (u y) (u z) ≤ dist y z by simpa using hu.dist_le_mul y z).trans
      (hb y hy z hz).1
  obtain ⟨g,hg,hk,hi⟩ := smooth_in_coords he hδ
  refine ⟨g ∘ A, (contMDiff_iff_contDiff.mpr hg).comp_contMDiffOn hA, ?_, hi⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [NNReal.coe_mul, mul_assoc]
  exact (hk.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hb y hy z hz).2 r.coe_nonneg)

/-- 固定光滑权重在紧曲面上的一个全局 Lipschitz 常数。
此处只需有限，故可使用任意局部图，不必保持接近一的常数。 -/
theorem finite_lipschitz [CompactSpace M] {f : M → ℝ} (hf : ContMDiff J L₁ ∞ f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hloc : LocallyLipschitzOn (univ : Set M) f := by
    intro x _
    rw [nhdsWithin_univ]
    let e := chartAt Plane x
    have hx : x ∈ e.source := mem_chart_source Plane x
    have he : ContMDiffOn J J 1 e.symm e.target := contMDiffOn_chart_symm
    have hfe : ContDiffAt ℝ 1 (f ∘ e.symm) (e x) :=
      ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn he
        |>.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).contDiffAt
    obtain ⟨K,t,ht,hK⟩ := hfe.exists_lipschitzOnWith
    obtain ⟨R,L,hR,_,hL⟩ := BKP.forward_chart_patch x
    let U := ball x R ∩ e.source ∩ e ⁻¹' t
    have hU : U ∈ 𝓝 x := inter_mem
      (inter_mem (ball_mem_nhds _ hR) (e.open_source.mem_nhds hx))
      ((e.continuousAt hx).preimage_mem_nhds ht)
    refine ⟨K*L,U,hU,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hl : dist (e y) (e z) ≤ (L : ℝ) * dist y z := hL.dist_le_mul y hy.1.1 z hz.1.1
    have hi := hK.dist_le_mul (e y) hy.2 (e z) hz.2
    simp only [Function.comp_apply, e.left_inv hy.1.2, e.left_inv hz.1.2] at hi
    rw [NNReal.coe_mul, mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left hl K.coe_nonneg)
  obtain ⟨K,hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, fun y z ↦ hK (mem_univ y) (mem_univ z)⟩

end BKP.Coarea.Smoothing
