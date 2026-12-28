module

public import BKP.CoareaMotion
public import BKP.CoareaGradient

/-!
# 固定坐标图上的移动水平弧

连续权 q 的支撑紧含于坐标图。它在坐标中的像仍是紧集，
故弧长密度向外延拓为零后连续，且全部切片共用一个可积支配函数。
唯一的间断可能来自截取的指示函数，已由 Clip.stable 控制。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal Classical
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Motion

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {f q : M → ℝ} {a : ℝ → ℝ} {E : ℝ → Set M}

/-- 局部权支撑在参数域中的像。 -/
def box (C : Patch M) (q : M → ℝ) : Set Point := C.e.symm '' tsupport q

theorem box_subset (C : Patch M) (hs : tsupport q ⊆ C.e.target) :
    box C q ⊆ C.e.source := by
  rintro _ ⟨y,hy,rfl⟩
  exact C.e.map_target (hs hy)

theorem box_compact [CompactSpace M] (C : Patch M) (hs : tsupport q ⊆ C.e.target) :
    IsCompact (box C q) :=
  (isClosed_tsupport q).isCompact.image_of_continuousOn (C.e.symm.continuousOn.mono hs)

omit [ChartedSpace Plane M] in
theorem zero_of_outside {s : Set M} (hs : tsupport q ⊆ s) {x : M} (hx : x ∉ s) :
    q x = 0 := not_not.mp (fun he ↦ hx (hs (subset_tsupport q he)))

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

def amp (C : Patch M) (q : M → ℝ) : Point → ℝ :=
  C.e.source.indicator fun p ↦ Real.sqrt (C.form p).zz * q (C.e p)

theorem amp_nonneg (C : Patch M) (hn : ∀ x, 0 ≤ q x) (p : Point) : 0 ≤ amp C q p := by
  by_cases hp : p ∈ C.e.source
  · rw [amp, indicator_of_mem hp]
    exact mul_nonneg (Real.sqrt_nonneg _) (hn _)
  · rw [amp, indicator_of_notMem hp]

theorem amp_zero (C : Patch M) (p : Point) (hp : p ∉ box C q) : amp C q p = 0 := by
  by_cases h : p ∈ C.e.source
  · have hv : q (C.e p) = 0 := by
      by_contra he
      exact hp ⟨C.e p, subset_tsupport q he, C.e.left_inv h⟩
    rw [amp, indicator_of_mem h, hv, mul_zero]
  · rw [amp, indicator_of_notMem h]

/-- 各水平切片在实参数直线上的真实弧长密度。 -/
def density (C : Patch M) (q : M → ℝ) (a : ℝ → ℝ) (E : ℝ → Set M) (δ : ℝ) (z : ℝ) : ℝ :=
  if C.extend (a δ,z) ∈ E δ then amp C q (a δ,z) else 0

theorem density_nonneg (C : Patch M) (hn : ∀ x, 0 ≤ q x) (δ z : ℝ) :
    0 ≤ density C q a E δ z := by
  unfold density
  split
  · exact amp_nonneg C hn _
  · exact le_rfl

theorem density_le (C : Patch M) (hn : ∀ x, 0 ≤ q x) (δ z : ℝ) :
    density C q a E δ z ≤ amp C q (a δ,z) := by
  unfold density
  split
  · exact le_rfl
  · exact amp_nonneg C hn _

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [CompactSpace M]

theorem amp_cont (C : Patch M) (hq : Continuous q) (hs : tsupport q ⊆ C.e.target) :
    Continuous (amp C q) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ box C q
  · have hu := box_subset C hs hp
    have h := C.pullback.regular.zz.continuousAt
      (show C.tensor.V ∈ 𝓝 p from C.e.open_source.mem_nhds hu)
    have hc : ContinuousAt (fun y ↦ Real.sqrt (C.form y).zz * q (C.e y)) p :=
      h.sqrt.mul (hq.continuousAt.comp (C.e.continuousAt hu))
    apply hc.congr
    filter_upwards [C.e.open_source.mem_nhds hu] with y hy
    simp [amp,hy]
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(box_compact C hs).isClosed.isOpen_compl.mem_nhds hp] with y hy
    exact (amp_zero C y hy).symm

theorem uniform_bound (C : Patch M) (hq : Continuous q) (hn : ∀ x, 0 ≤ q x)
    (hs : tsupport q ⊆ C.e.target) (a : ℝ → ℝ) (E : ℝ → Set M) :
    ∃ b : ℝ → ℝ, Integrable b volume ∧ ∀ δ z, density C q a E δ z ≤ b z := by
  have hc := box_compact C hs
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (amp_cont C hq hs).continuousOn
  have hz := hc.image continuous_snd
  refine ⟨(Prod.snd '' box C q).indicator (fun _ ↦ |B|), ?_, ?_⟩
  · rw [integrable_indicator_iff hz.measurableSet]
    exact integrableOn_const hz.measure_lt_top.ne
  · intro δ z
    refine (density_le C hn δ z).trans ?_
    by_cases hp : (a δ,z) ∈ box C q
    · rw [indicator_of_mem (show z ∈ Prod.snd '' box C q from ⟨_,hp,rfl⟩)]
      have hb := hB _ hp
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans (hb.trans (le_abs_self _))
    · rw [amp_zero C _ hp]
      exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _

variable [MeasurableSpace M]

theorem density_limit (C : Patch M) (ha : C.Adapted f) (hq : Continuous q)
    (hs : tsupport q ⊆ C.e.target) (hE : Clip f a E) :
    ∀ᵐ z ∂volume, Tendsto (fun δ ↦ density C q a E δ z) (𝓝[>] 0) (𝓝 (density C q a E 0 z)) := by
  obtain ⟨N,hN,hst⟩ := hE.stable
  let B := (fun y ↦ (C.e.symm y).2) '' N
  have hn : ∀ᵐ z : ℝ, z ∉ B := by
    rw [ae_iff]
    simpa using (hN.image (fun y ↦ (C.e.symm y).2)).measure_zero volume
  filter_upwards [hn] with z hz
  let p := (a 0,z)
  have ht : Tendsto (fun δ ↦ (a δ,z)) (𝓝[>] 0) (𝓝 p) :=
    (hE.value.tendsto.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  by_cases hp : p ∈ box C q
  swap
  · have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), density C q a E δ z = 0 := by
      filter_upwards [ht.eventually ((box_compact C hs).isClosed.isOpen_compl.mem_nhds hp)]
        with δ hδ
      simp [density, amp_zero C _ hδ]
    have h0 : density C q a E 0 z = 0 := by simp [density, amp_zero C p hp, p]
    rw [h0]
    exact tendsto_const_nhds.congr' (he.mono (fun _ h ↦ h.symm))
  have hu := box_subset C hs hp
  have he : C.e p ∉ N :=
    fun h ↦ hz ⟨_,h,show (C.e.symm (C.e p)).2 = z by rw [C.e.left_inv hu]⟩
  have hpair : Tendsto (fun δ ↦ (δ, C.e (a δ,z))) (𝓝[>] 0) (𝓝 (0,C.e p)) :=
    (show Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      ((C.e.continuousAt hu).tendsto.comp ht)
  have hact : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (C.extend (a δ,z) ∈ E δ ↔ C.extend p ∈ E 0) := by
    filter_upwards [ht.eventually (C.e.open_source.mem_nhds hu),
      hpair.eventually (hst (C.e p) (ha p hu) he)] with δ hδ hs'
    rw [C.extend_eq hδ, C.extend_eq hu]
    exact hs' (ha _ hδ)
  have ha' := (amp_cont C hq hs).continuousAt.tendsto.comp ht
  by_cases hx : C.extend p ∈ E 0
  · change Tendsto _ _ (𝓝 (if C.extend p ∈ E 0 then amp C q p else 0))
    rw [ite_eq_left hx]
    apply ha'.congr'
    filter_upwards [hact] with δ hδ
    exact (ite_eq_left (hδ.mpr hx)).symm
  · change Tendsto _ _ (𝓝 (if C.extend p ∈ E 0 then amp C q p else 0))
    rw [ite_eq_right hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [hact] with δ hδ
    exact (ite_eq_right (mt hδ.mp hx)).symm

end BKP.Coarea.Motion
