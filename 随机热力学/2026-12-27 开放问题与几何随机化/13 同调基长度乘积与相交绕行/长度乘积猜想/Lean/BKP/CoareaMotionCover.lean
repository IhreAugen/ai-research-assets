module

public import BKP.CoareaMotionLocal
public import BKP.CoareaSubmersion
public import Mathlib.Topology.PartitionOfUnity

/-!
# 在初始正则水平附近同时控制所有截弧

初始水平紧，且与有限奇点集不交。先选有限个避开奇点的正则坐标邻域，
再选从属于它们的单位分解。紧性保证所有足够接近的水平也在其作用范围内。
各项密度分别具备共同支配，先在扩展非负数中相加，不预设弧长有限。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal Classical
open Set Filter MeasureTheory Bundle Manifold

namespace BKP.Coarea.Motion

variable {M : Type*} [MetricSpace M] {f w : M → ℝ} {a : ℝ → ℝ} {E : ℝ → Set M}
  {F : Finset M}

theorem local_weight {χ : M → ℝ} (hc : Continuous χ)
    (hs : tsupport χ ⊆ (F : Set M)ᶜ) (hw : ContinuousOn w (F : Set M)ᶜ) :
    Continuous (fun x ↦ χ x * max (w x) 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · have ho := F.finite_toSet.isClosed.isOpen_compl
    exact hc.continuousAt.mul ((hw.continuousAt (ho.mem_nhds (hs hx))).max continuousAt_const)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change χ y = 0 at hy
    simp [hy]

theorem nearby_levels [CompactSpace M] {V : Set M} (ho : IsOpen V) (hf : Continuous f)
    (ha : ContinuousAt a 0) (hV : level f (a 0) ⊆ V) :
    ∀ᶠ δ in 𝓝 0, level f (a δ) ⊆ V := by
  have hc := (ho.isClosed_compl.isCompact.image hf).isClosed
  have hn : a 0 ∉ f '' Vᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (hV he)
  filter_upwards [ha.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hn)] with δ hδ x hx
  by_contra h
  exact hδ ⟨x,h,hx⟩

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 从属单位分解把整条截取水平的质量精确表示为有限个单图积分之和。 -/
theorem partition_arcs {ι : Type*} [Fintype ι] {K : Set M} (C : ι → Patch M)
    (χ : PartitionOfUnity ι M K) (hs : ∀ i, tsupport (χ i) ⊆ (C i).e.target ∩ (F : Set M)ᶜ)
    (ha : ∀ i, (C i).Adapted f) (hw : ContinuousOn w (F : Set M)ᶜ)
    (hE : Clip f a E) (hK : ∀ᶠ δ in 𝓝 0, E δ ⊆ K) :
    Nonempty (Arcs (fun δ ↦
      ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))) (E δ))) := by
  let q (i : ι) (x : M) := χ i x * max (w x) 0
  have hq (i : ι) : Continuous (q i) :=
    local_weight (χ i).continuous ((hs i).trans inter_subset_right) hw
  have hn (i : ι) (x : M) : 0 ≤ q i x := mul_nonneg (χ.nonneg i x) (le_max_right _ _)
  have ht (i : ι) : tsupport (q i) ⊆ (C i).e.target := by
    have h : tsupport (q i) ⊆ tsupport (χ i) := tsupport_mul_subset_left
    exact h.trans ((hs i).trans inter_subset_left)
  let P := fun i δ ↦ ∫⁻ x in E δ, ENNReal.ofReal (q i x) ∂μH[1]
  have hP (i : ι) : Nonempty (Arcs (P i)) :=
    local_arcs (C i) (ha i) (hq i) (hn i) (ht i) hE
  obtain ⟨A⟩ := Arcs.sum hP
  refine ⟨A.congr ?_⟩
  filter_upwards [hK] with δ hδ
  change ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))) (E δ) =
    ∑ i, ∫⁻ x in E δ, ENNReal.ofReal (q i x) ∂μH[1]
  rw [withDensity_apply _ (hE.measurable δ), ← lintegral_finsetSum _
    (f := fun i x ↦ ENNReal.ofReal (q i x)) (fun i _ ↦ (hq i).measurable.ennreal_ofReal)]
  refine setLIntegral_congr_fun (hE.measurable δ) ?_
  intro x hx
  have hχ : ∑ i, χ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one (hδ hx)
  change ENNReal.ofReal (w x) = ∑ i, ENNReal.ofReal (q i x)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn i x)]
  unfold q
  rw [← Finset.sum_mul, hχ, one_mul]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- 足够接近一条避开 F 的正则水平时，无需假设临近水平已经有弧长公式。 -/
theorem clip_arcs (hf : ContMDiff J L₁ 1 f)
    (hw : ContinuousOn w (F : Set M)ᶜ) (hE : Clip f a E)
    (hr : ∀ x ∈ level f (a 0), mfderiv J L₁ f x ≠ 0 ∧ x ∉ F) :
    Nonempty (Arcs (fun δ ↦
      ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))) (E δ))) := by
  let L := level f (a 0)
  have hc : IsClosed L := isClosed_eq hf.continuous continuous_const
  have hh (x : L) : ∃ C : Patch M, (x : M) ∈ C.e.target ∧ C.Adapted f := by
    apply regular_patch (hf x)
    show slope f x ≠ 0
    exact fun h ↦ (hr x x.property).1 ((mfderiv J L₁ f x).opNorm_zero_iff.mp h)
  choose C hx ha using hh
  let U (i : L) := (C i).e.target ∩ (F : Set M)ᶜ
  have ho (i : L) : IsOpen (U i) :=
    (C i).e.open_target.inter F.finite_toSet.isClosed.isOpen_compl
  have hcov : L ⊆ ⋃ i, U i := fun x h ↦
    mem_iUnion.mpr ⟨⟨x,h⟩, hx ⟨x,h⟩, (hr x h).2⟩
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover U ho hcov
  have hk : L ⊆ ⋃ i : s, U i := by simpa only [Set.iUnion_subtype] using hs
  obtain ⟨V,hv,hv₁,hv₂⟩ := normal_exists_closure_subset hc
    (isOpen_iUnion fun i : s ↦ ho i) hk
  obtain ⟨χ,hχ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_closure
    (fun i : s ↦ U i) (fun i ↦ ho i) hv₂
  refine partition_arcs (fun i : s ↦ C i) χ hχ (fun i ↦ ha i) hw hE ?_
  filter_upwards [nearby_levels hv hf.continuous hE.value hv₁] with δ hδ
  exact (hE.onLevel δ).trans (hδ.trans subset_closure)

end BKP.Coarea.Motion
