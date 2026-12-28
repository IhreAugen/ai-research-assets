module

public import BKP.CoareaInverse
public import BKP.CoareaIso

/-!
# 从非零微分构造子浸没坐标

先将曲面的任意一张图写成两个实坐标。若函数在该图中的导数为零，
复合逆坐标映射便知它在曲面上的微分也为零。
用平面的逆函数定理把第一坐标换成函数值，正反两个方向均限制在相交部分。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {f : M → ℝ}

namespace Patch

/-- 取原图并将欧氏平面的坐标写成两个实数。 -/
theorem exists_at [IsManifold J ∞ M] (x : M) : ∃ C : Patch M, x ∈ C.e.target := by
  let e := Isodiametric.e
  let d := e.symm.toHomeomorph.toOpenPartialHomeomorph
  let D := d.trans (chartAt Plane x).symm
  have hd : ContMDiff P J 1 d := e.symm.toContinuousLinearMap.contMDiff
  have hi : ContMDiff J P 1 d.symm := e.toContinuousLinearMap.contMDiff
  have hf : ContMDiffOn P J 1 D D.source := by
    have h : ContMDiffOn J J 1 (chartAt Plane x).symm (chartAt Plane x).target :=
      contMDiffOn_chart_symm
    exact h.comp hd.contMDiffOn (fun _ hp ↦ hp.2)
  have hb : ContMDiffOn J P 1 D.symm D.target :=
    hi.comp_contMDiffOn ((contMDiffOn_chart (I := J) (x := x)).mono (fun _ hp ↦ hp.1))
  exact ⟨⟨D, hf, hb⟩, mem_chart_source Plane x, Set.mem_univ _⟩

variable (C : Patch M)

/-- 在原图前复合一次平面坐标变换。 -/
def adjust (d : OpenPartialHomeomorph Point Point) (hf : ContDiffOn ℝ 1 d d.source)
    (hb : ContDiffOn ℝ 1 d.symm d.target) : Patch M where
  e := d.symm.trans C.e
  forward := C.forward.comp ((contMDiffOn_iff_contDiffOn.mpr hb).mono (fun _ h ↦ h.1))
    (fun _ h ↦ h.2)
  backward := (contMDiffOn_iff_contDiffOn.mpr hf).comp
    (C.backward.mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
/-- 在已有图中，标量微分非零的点仍是非临界点。 -/
theorem local_nonzero {x : M} (hx : x ∈ C.e.target)
    (hf : ContMDiffAt J L₁ 1 f x) (hn : slope f x ≠ 0) :
    ContDiffAt ℝ 1 (f ∘ C.e) (C.e.symm x) ∧ fderiv ℝ (f ∘ C.e) (C.e.symm x) ≠ 0 := by
  have hp := C.e.map_target hx
  have hg : ContMDiffAt P L₁ 1 (f ∘ C.e) (C.e.symm x) := by
    apply ContMDiffAt.comp (I' := J)
    · rw [C.e.right_inv hx]
      exact hf
    · exact C.forward.contMDiffAt (C.e.open_source.mem_nhds hp)
  refine ⟨hg.contDiffAt, ?_⟩
  intro hz
  have he : f =ᶠ[𝓝 x] (f ∘ C.e) ∘ C.e.symm := by
    filter_upwards [C.e.open_target.mem_nhds hx] with y hy
    exact congrArg f (C.e.right_inv hy).symm
  have hd := he.mfderiv_eq (I := J) (I' := L₁)
  rw [mfderiv_comp x (hg.mdifferentiableAt one_ne_zero) (C.diff_inv hx),
    mfderiv_eq_fderiv, hz] at hd
  apply hn
  unfold slope
  have hzero : mfderiv J L₁ f x = 0 := by rw [hd]; simp
  exact (mfderiv J L₁ f x).opNorm_zero_iff.mpr hzero

/-- 以逆函数定理得到第一坐标等于 f 的图。 -/
theorem exists_adapted {x : M} (hx : x ∈ C.e.target)
    (hf : ContMDiffAt J L₁ 1 f x) (hn : slope f x ≠ 0) :
    ∃ D : Patch M, x ∈ D.e.target ∧ D.Adapted f := by
  obtain ⟨hg, hz⟩ := C.local_nonzero hx hf hn
  obtain ⟨d, hp, h₁, h₂, hi⟩ := straighten hg hz
  refine ⟨C.adjust d h₁ h₂, ⟨hx, hp⟩, ?_⟩
  intro q hq
  have he := hi (d.symm q)
  rw [d.right_inv hq.1] at he
  exact he.symm

end Patch

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

theorem regular_patch {x : M} (hf : ContMDiffAt J L₁ 1 f x) (hn : x ∈ regular (slope f)) :
    ∃ D : Patch M, x ∈ D.e.target ∧ D.Adapted f := by
  obtain ⟨C,hx⟩ := Patch.exists_at x
  exact C.exists_adapted hx hf hn

end BKP.Coarea
