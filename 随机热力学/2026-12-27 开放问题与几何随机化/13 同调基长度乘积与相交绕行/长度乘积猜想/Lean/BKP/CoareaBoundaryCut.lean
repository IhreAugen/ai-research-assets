module

public import BKP.CoareaBoundaryTame

/-!
# 一次正则切除

切除函数的正大值所占部分，选取同时为曲面和原有各条光滑边界
正则值的参数。新旧边界的交点由交叉图隔离，因此在紧曲面上只有有限个。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Contour

variable {M : Type*} [MetricSpace M] {U : Set M} {x : M} {f : M → ℝ} {t : ℝ}

theorem cut_frontier (hf : Continuous f) (hx : x ∈ frontier {y | f y < t}) : f x = t := by
  have ho : IsOpen {y | f y < t} := isOpen_lt hf continuous_const
  rw [ho.frontier_eq] at hx
  exact le_antisymm (closure_minimal (s := {y | f y < t})
    (t := {y | f y ≤ t}) (fun y h ↦ (show f y < t from h).le)
    (isClosed_le hf continuous_const) hx.1) (not_lt.mp hx.2)

theorem cross_finite [CompactSpace M] (ho : IsOpen U) (hf : Continuous f)
    (hc : ∀ x ∈ frontier U, f x = t → Nonempty (Cross U f x)) :
    (frontier U ∩ frontier {y | f y < t}).Finite := by
  apply (isClosed_frontier.inter isClosed_frontier).isCompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨hx,hy⟩
  have he := cut_frontier hf hy
  obtain ⟨C⟩ := hc x hx he
  refine ⟨C.e.source,C.e.open_source,
    eq_singleton_iff_unique_mem.mpr ⟨⟨C.mem,hx,hy⟩,?_⟩⟩
  rintro y ⟨hm,hb,hf'⟩
  exact C.isolated ho y hm hb ((cut_frontier hf hf').trans he.symm)

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
theorem tame_cut (hf : ContMDiff J L₁ ∞ f)
    (hr : ∀ y, f y = t → mfderiv J L₁ f y ≠ 0) :
    Tame {y | f y < t} := by
  have hs (x : M) (hx : x ∈ frontier {y | f y < t}) : Side {y | f y < t} x := by
    have he := cut_frontier hf.continuous hx
    have hn : slope f x ≠ 0 := fun h ↦ hr x he ((mfderiv J L₁ f x).opNorm_zero_iff.mp h)
    obtain ⟨C,hm,hc,ha⟩ := smooth_adapted hf hn
    have hid (y : M) (hy : y ∈ C.e.target) : f y = (C.e.symm y).1 := by
      have h := ha _ (C.e.map_target hy)
      rwa [C.e.right_inv hy] at h
    refine ⟨C,True,t,hm,hc,?_,?_⟩
    · simp [signShift,← hid x hm,he]
    · filter_upwards [C.e.open_target.mem_nhds hm] with y hy
      simp [signShift,← hid y hy]
  exact ⟨isOpen_lt hf.continuous continuous_const,fun x hx ↦ (hs x hx).half,
    Set.finite_empty.subset (fun x h ↦ (h.2 (hs x h.1)).elim)⟩

variable [SecondCountableTopology M] [CompactSpace M]

/-- 一次切除可以选在任何给定的开区间中。 -/
theorem Tame.cut (H : Tame U) (hf : ContMDiff J L₁ ∞ f) {l r : ℝ} (hl : l < r) :
    ∃ t ∈ Ioo l r, Tame (U ∩ {y | f y < t}) ∧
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
  obtain ⟨t,ht,hr,hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
    (ae_restrict_of_ae (hreg.and (H.transverse hf)))
  have hfin := cross_finite H.opened hf.continuous hc
  refine ⟨t,ht,H.inter (tame_cut hf hr) hfin ?_,hfin⟩
  rintro x ⟨hx,hy⟩
  have he := cut_frontier hf.continuous hy
  obtain ⟨C⟩ := hc x hx he
  rw [← he]
  exact C.half

end BKP.Coarea.Contour
