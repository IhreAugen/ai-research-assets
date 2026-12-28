module

public import BKP.CoareaMotionDensity

/-!
# 局部截弧的精确加权积分公式

把支撑紧含于图像的连续权放入单图弧长公式。
仅在水平曲线上的选择集 E 被指示函数截取，不要求 E 本身是一条弧。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal Classical
open Set Filter MeasureTheory Bundle Manifold

namespace BKP.Coarea.Motion

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M]
  {f q : M → ℝ} {a : ℝ → ℝ} {E : ℝ → Set M}

theorem density_meas (C : Patch M) (ha : C.Adapted f) (hq : Continuous q)
    (hs : tsupport q ⊆ C.e.target) (hE : Clip f a E) (δ : ℝ) :
    Measurable (density C q a E δ) := by
  let p := fun z : ℝ ↦ (a δ,z)
  have hp : Measurable p := measurable_const.prodMk measurable_id
  have he : Measurable (C.extend ∘ p) := (C.toCoordinates ha).measurable.comp hp
  have hm := ((amp_cont C hq hs).measurable.comp hp).indicator (he (hE.measurable δ))
  convert hm using 1
  ext z
  by_cases hz : C.extend (a δ,z) ∈ E δ <;> simp [density,p,hz]

theorem local_formula (C : Patch M) (ha : C.Adapted f) (hq : Continuous q)
    (hs : tsupport q ⊆ C.e.target) (hE : Clip f a E) (δ : ℝ) :
    (∫⁻ x in E δ, ENNReal.ofReal (q x) ∂μH[1]) =
      ∫⁻ z, ENNReal.ofReal (density C q a E δ z) := by
  let H := (E δ).indicator (fun x ↦ ENNReal.ofReal (q x))
  let A := (C.toCoordinates ha).toChart
  let D := C.e.target ∩ level f (a δ)
  have hh : Measurable H := hq.measurable.ennreal_ofReal.indicator (hE.measurable δ)
  have hd : MeasurableSet D := by
    have hf : ContinuousOn f C.e.target := by
      apply (continuous_fst.comp_continuousOn C.e.symm.continuousOn).congr
      intro x hx
      have hi := ha _ (C.e.map_target hx)
      rw [C.e.right_inv hx] at hi
      exact hi
    have hm : Measurable (C.e.target.piecewise f (fun _ ↦ 0)) :=
      hf.measurable_piecewise continuousOn_const C.e.open_target.measurableSet
    have hh' : D = C.e.target ∩ level (C.e.target.piecewise f (fun _ ↦ 0)) (a δ) := by
      ext x
      by_cases hx : x ∈ C.e.target <;> simp [D,level,hx]
    rw [hh']
    exact C.e.open_target.measurableSet.inter (measurable_level hm _)
  have he : D.indicator H = H := by
    ext x
    by_cases hx : x ∈ D
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    by_cases hx' : x ∈ E δ
    · have hg : x ∉ C.e.target := fun h ↦ hx ⟨h,hE.onLevel δ hx'⟩
      simp [H,hx',zero_of_outside hs hg]
    · simp [H,hx']
  calc
    _ = ∫⁻ x, H x ∂μH[1] := (lintegral_indicator (hE.measurable δ) _).symm
    _ = ∫⁻ x in D, H x ∂μH[1] := by rw [← lintegral_indicator hd, he]
    _ = ∫⁻ z : ℝ, A.integrand H (a δ,z) := A.arc_integral hh _
    _ = _ := by
      apply lintegral_congr
      intro z
      change C.tensor.speed (a δ,z) * H (C.extend (a δ,z)) = _
      by_cases hp : (a δ,z) ∈ C.e.source
      · have ht : (a δ,z) ∈ C.tensor.V := hp
        rw [Tensor.speed, indicator_of_mem ht]
        by_cases hv : C.extend (a δ,z) ∈ E δ
        · rw [show H (C.extend (a δ,z)) = _ from indicator_of_mem hv _,
            density, ite_eq_left hv, amp, indicator_of_mem hp,
            ENNReal.ofReal_mul (Real.sqrt_nonneg _), C.extend_eq hp]
          rfl
        · simp [H,hv,density]
      · have ht : (a δ,z) ∉ C.tensor.V := hp
        rw [Tensor.speed, indicator_of_notMem ht, zero_mul]
        simp [density,amp,hp]

theorem local_arcs (C : Patch M) (ha : C.Adapted f) (hq : Continuous q)
    (hn : ∀ x, 0 ≤ q x) (hs : tsupport q ⊆ C.e.target) (hE : Clip f a E) :
    Nonempty (Arcs (fun δ ↦ ∫⁻ x in E δ, ENNReal.ofReal (q x) ∂μH[1])) := by
  obtain ⟨b,hb,hd⟩ := uniform_bound C hq hn hs a E
  exact ⟨⟨density C q a E, density_nonneg C hn, density_meas C ha hq hs hE, b, hb, hd,
    density_limit C ha hq hs hE, Eventually.of_forall (local_formula C ha hq hs hE)⟩⟩

end BKP.Coarea.Motion
