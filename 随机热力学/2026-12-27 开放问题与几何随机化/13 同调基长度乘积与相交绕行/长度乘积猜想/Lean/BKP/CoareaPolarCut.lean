module

public import BKP.CoareaPolarTransverse

/-!
# 定向区域的正则切除

同一个水平既是曲面上的正则值，也避开旧角点，
还在与旧边界的每个交点给出可定向的象限图。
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

open MeasureTheory
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {f : X → ℝ} {t : ℝ} [IsManifold J ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
theorem good_cut (hv : Orientation vol) (hf : ContMDiff J L₁ ∞ f)
    (hr : ∀ y, f y = t → mfderiv J L₁ f y ≠ 0) :
    Good vol {y | f y < t} := by
  have hs (x : X) (hx : x ∈ frontier {y | f y < t}) : Side {y | f y < t} x := by
    have he := cut_frontier hf.continuous hx
    have hn : slope f x ≠ 0 := fun h ↦ hr x he ((mfderiv J L₁ f x).opNorm_zero_iff.mp h)
    obtain ⟨C,hm,hc,ha⟩ := smooth_adapted hf hn
    have hid (y : X) (hy : y ∈ C.e.target) : f y = (C.e.symm y).1 := by
      have h := ha _ (C.e.map_target hy)
      rwa [C.e.right_inv hy] at h
    refine ⟨C,True,t,hm,hc,?_,?_⟩
    · simp [signShift,← hid x hm,he]
    · filter_upwards [C.e.open_target.mem_nhds hm] with y hy
      simp [signShift,← hid y hy]
  exact ⟨tame_cut hf hr,fun x hx ↦ frame_side hv (hs x hx)⟩

variable [SecondCountableTopology X] [CompactSpace X]

/-- 一次切除可以选在任何给定的开区间中。 -/
theorem Good.cut (hv : Orientation vol) (H : Good vol U) (hf : ContMDiff J L₁ ∞ f) {l r : ℝ} (hl : l < r) :
    ∃ t ∈ Ioo l r, Good vol (U ∩ {y | f y < t}) ∧
      (frontier U ∩ frontier {y | f y < t}).Finite := by
  have hreg : ∀ᵐ t : ℝ, ∀ y, f y = t → mfderiv J L₁ f y ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (by
      intro y hy
      by_contra hn
      exact hy (fun z h h' ↦ hn ⟨z,h',h⟩)) (Sard.scalar hf)
  have hi : volume (Ioo l r) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)).ne'
  obtain ⟨t,ht,hr,hc,hc'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
    (ae_restrict_of_ae (hreg.and ((H.toTame.transverse hf).and (H.transverse hv hf))))
  have hfin := cross_finite H.opened hf.continuous hc
  refine ⟨t,ht,H.inter (good_cut hv hf hr) hfin ?_,hfin⟩
  rintro x ⟨hx,hy⟩
  exact hc' x hx (cut_frontier hf.continuous hy)

end BKP.Coarea.Oriented
