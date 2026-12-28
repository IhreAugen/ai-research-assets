module

public import BKP.Density

/-!
# 有重叠的参数片与单位分解

每张参数片对全参数域积分，重叠部分按一族和为一的非负连续权分摊。
在紧光滑曲面上，从属于任意有限开图覆盖的光滑单位分解总是存在。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle BKP.Coarea
open scoped Bundle ContDiff ENNReal Classical

namespace BKP.Density

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {ι : Type*}

theorem exists_subordinate [IsManifold J ∞ M] [CompactSpace M] {C : ι → Patch M}
    (hc : (⋃ i, (C i).e.target) = univ) :
    ∃ χ : SmoothPartitionOfUnity ι J M, χ.IsSubordinate (fun i ↦ (C i).e.target) :=
  SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ _ (fun i ↦ (C i).e.open_target)
    hc.ge

variable [Fintype ι] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

def weightedArea (C : ι → Patch M) (w : ι → M → ℝ) : ℝ :=
  ∑ i, ∫ p in (C i).e.source, jacobian (C i) p * w i ((C i).e p) ∂plane

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M]

/-- 在一整张图上，权函数的域外取值不影响坐标积分。 -/
theorem weighted_chart [MeasurableSpace M] [BorelSpace M]
    (C : Patch M) {w : M → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) :
    IntegrableOn (fun p ↦ jacobian C p * w (C.e p)) C.e.source plane ∧
    (∫ p in C.e.source, jacobian C p * w (C.e p) ∂plane) =
      ∫ x in C.e.target, w x ∂μHE[2] := by
  let _ := finite_surface (M := M)
  have hi : IntegrableOn w C.e.target μHE[2] :=
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)).integrableOn
  have hc := (jacobian_continuousOn C).mul (hw.comp_continuousOn C.e.continuousOn)
  have hm := hc.aestronglyMeasurable (μ := plane) C.e.open_source.measurableSet
  have h₁ : 0 ≤ᵐ[plane.restrict C.e.source] (fun p ↦ jacobian C p * w (C.e p)) :=
    Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hn _)
  have h₂ : 0 ≤ᵐ[(μHE[2] : Measure M).restrict C.e.target] w :=
    Filter.Eventually.of_forall hn
  have he : (∫⁻ p in C.e.source, ENNReal.ofReal (jacobian C p * w (C.e p)) ∂plane) =
      ∫⁻ x in C.e.target, ENNReal.ofReal (w x) ∂μHE[2] := by
    rw [← C.e.image_source_eq_target, C.surface_integral C.e.open_source.measurableSet
      Subset.rfl (w := fun x ↦ ENNReal.ofReal (w x)) hw.measurable.ennreal_ofReal]
    apply setLIntegral_congr_fun C.e.open_source.measurableSet
    intro p hp
    change ENNReal.ofReal (jacobian C p * w (C.e p)) = _
    rw [ENNReal.ofReal_mul (jacobian_pos C hp).le,jacobian,gram_det C hp]
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal h₁).mpr ?_⟩,?_⟩
  · exact he.trans_lt ((hasFiniteIntegral_iff_ofReal h₂).mp hi.hasFiniteIntegral)
  rw [integral_eq_lintegral_of_nonneg_ae h₁ hm,
    integral_eq_lintegral_of_nonneg_ae h₂ hi.aestronglyMeasurable]
  exact congrArg ENNReal.toReal he

/-- 权的非零点落在对应参数片内即可。 -/
theorem weighted_area {C : ι → Patch M} {w : ι → M → ℝ}
    (hw : ∀ i, Continuous (w i)) (hn : ∀ i x, 0 ≤ w i x)
    (hs : ∀ i, Function.support (w i) ⊆ (C i).e.target) (hu : ∀ x, ∑ i, w i x = 1) :
    weightedArea C w = surfaceArea M := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := finite_surface (M := M)
  have hi (i : ι) : Integrable (w i) μHE[2] :=
    (hw i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    weightedArea C w = ∑ i, ∫ x, w i x ∂μHE[2] := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(weighted_chart (C i) (hw i) (hn i)).2]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        by_contra fun h ↦ hx (hs i h)
    _ = ∫ x, ∑ i, w i x ∂μHE[2] := (integral_finsetSum _ fun i _ ↦ hi i).symm
    _ = surfaceArea M := by simp only [hu,integral_const,smul_eq_mul,mul_one,Measure.real,total_area]

theorem area_partition (C : ι → Patch M) (χ : PartitionOfUnity ι M univ)
    (h : χ.IsSubordinate (fun i ↦ (C i).e.target)) :
    weightedArea C (fun i ↦ ⇑(χ i)) = surfaceArea M := by
  apply weighted_area (fun i ↦ (χ i).continuous) χ.nonneg
    (fun i ↦ (subset_tsupport _).trans (h i))
  intro x
  simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)

/-- 光滑单位分解版。左侧是每张图的全域积分之和。 -/
theorem area_smooth_partition (C : ι → Patch M) (χ : SmoothPartitionOfUnity ι J M)
    (h : χ.IsSubordinate (fun i ↦ (C i).e.target)) :
    weightedArea C (fun i ↦ ⇑(χ i)) = surfaceArea M :=
  area_partition C χ.toPartitionOfUnity h

/-- 有限光滑参数片、从属分块、光滑权与两种标准面积公式同时成立。 -/
theorem exists_smooth_formula (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [CompactSpace M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
    [IsRiemannianManifold J M] :
    ∃ (n : ℕ) (C : Fin n → Patch M) (s : Fin n → Set Point)
      (χ : SmoothPartitionOfUnity (Fin n) J M), (∀ i, Motion.Smooth (C i)) ∧ Cells C s ∧
        χ.IsSubordinate (fun i ↦ (C i).e.target) ∧ chartArea C s = surfaceArea M ∧
        weightedArea C (fun i ↦ ⇑(χ i)) = surfaceArea M := by
  obtain ⟨n,C,s,hs,h⟩ := exists_smooth_cells M
  obtain ⟨χ,hχ⟩ := exists_subordinate h.cover_target
  exact ⟨n,C,s,χ,hs,h,hχ,h.area,area_smooth_partition C χ hχ⟩

end BKP.Density
