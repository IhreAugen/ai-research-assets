module

public import BKP.CoareaMotionSelect

/-!
# 光滑曲面上带实际边界的几何分区树

引理 4 的带角版本。终端、有限坏点集和权重之外不另给参数、共面积、
移动弧、横截性或边界拓扑。全部树边共享同一排列、同一半径因子和
同一内移量。边界圆携带原度量长度和单射性，可继续用于投影。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Bundle Manifold BKP.Tree BKP.Tree.Paired
open scoped Bundle ContDiff Topology Classical ENNReal

namespace BKP.Coarea.Motion

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {m : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M]

/-- 经过平移的每一条相关不等式在足够小的扰动下都给出所需的图和可求长性。 -/
theorem good_regions {F : Finset M} {f : Fin m → M → ℝ} {R c t : ℝ} {s : Fin m → ℝ}
    (hf : ∀ i, ContMDiff J L₁ ∞ (f i)) (hR : 0 < R) (ht : 0 < t)
    (hp : InPosition F f R c s t) (σ : Equiv.Perm (Fin m))
    (a : ℕ → Fin m → Fin m) (N : ℕ) :
    ∀ᶠ δ in 𝓝 0, ∀ j ≤ N, ∀ i, Good (region (moved f c s) σ R t a j i δ) := by
  filter_upwards [finite_depth hf hR ht hp σ a N] with δ hd j hj i
  rw [← history_cell]
  exact ⟨(hd j hj i).piecewise (fun q ↦ (hf q.1.2).continuous),
    (hd j hj i).circles (fun q ↦ hf q.1.2)⟩

variable [SecondCountableTopology M]

/-- 允许权重为零，只要面积总积分为正。 -/
theorem geometric_tree (hm : 0 < m) (p : Fin m → M)
    (hp : Function.Injective p) (F : Finset M) {w : M → ℝ}
    (hc : ContinuousOn w (F : Set M)ᶜ) (hw : Measurable w)
    (hi : Integrable w (areaMeasure M)) (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hpos : 0 < ∫ x, w x ∂areaMeasure M) :
    ∃ T : Terminals M m, T.p = p ∧ ∃ Z : Construction T
      ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (∫ x, w x ∂areaMeasure M) F, Nonempty (Geometry Z) := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  let _ : NullSingletonClass (μH[1] : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨R,N,hR,hcoarse,hfine⟩ := finite_scales p hp
  obtain ⟨f,hf,ha,hb,_⟩ := Smoothing.tree_distances (areaMeasure M) p N hR
  let L := local_of_smooth F hw hn hi hf ha hb (fun _ _ t ht h perm a j _ i ↦
    region_arcs hc hf hR (zero_lt_one.trans_le ht.1) h perm a j i)
  let A := L.toApproximation hw hi hn
  let c := radius R N / 50
  have hrad := radius_pos hR N
  have hc' : 0 < c := by unfold c; positivity
  obtain ⟨s,hs,htie,hgood⟩ := choose_common_offsets (μ := areaMeasure M) A.f
    (fun i ↦ (A.cont i).measurable) R hc' A.critical.N A.critical.measurable A.critical.null
  have hcont : ∀ i, Continuous (moved A.f c s i) :=
    fun i ↦ (A.cont i).add continuous_const
  let T : Terminals M m := {
    p := p, f := moved A.f c s, R := R, «J» := N, positive := hR,
    coarse := fun i k ↦ hcoarse (p i) (p k), fine := hfine,
    lower := fun i x ↦ (shifted_distance hrad (hs i) (A.accuracy i x)).1,
    upper := fun i x ↦ (shifted_distance hrad (hs i) (A.accuracy i x)).2 }
  let D : AreaData (areaMeasure M) m := {
    f := moved A.f c s, g := A.g, w := w,
    f_meas := fun i ↦ (hcont i).measurable, g_meas := A.g_meas,
    w_int := hi, w_nonneg := hn, grad_le := A.grad_le, distinct := htie }
  refine ⟨T,rfl,select_geometry T D hm F rfl hcont hpos ?_ (A.critical.moved_finite c s) ?_⟩
  · exact (A.translated_coarea D c s rfl rfl rfl).toScalar hR N
  · intro σ
    filter_upwards [hgood,shiftLaw_mem] with t ht ht'
    refine ⟨A.critical.regular hR ht' ht N,?_⟩
    intro a _
    have hinit : InPosition F f R c s t := smooth_in_position F hf hw hn hi hb ht
    refine ⟨?_,good_regions hf hR (zero_lt_one.trans_le ht'.1) hinit σ a N⟩
    intro j hj i
    exact (Classical.choice (A.arcMotion s hs t ht' ht σ a j hj i)).perimeter_tendsto

/-- 有限奇点集以外为正且连续的可积权重足够。 -/
theorem weighted_tree (hm : 0 < m) (p : Fin m → M)
    (hp : Function.Injective p) (F : Finset M) {w : M → ℝ}
    (hc : ContinuousOn w (F : Set M)ᶜ) (hpos : ∀ x ∉ F, 0 < w x)
    (hi : Integrable w (areaMeasure M)) :
    ∃ T : Terminals M m, T.p = p ∧ ∃ Z : Construction T
      ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (∫ x, w x ∂areaMeasure M) F, Nonempty (Geometry Z) := by
  let _ : Nonempty M := ⟨p ⟨0,hm⟩⟩
  let _ : NullSingletonClass (μH[2] : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (by norm_num : (0:ℝ) < 2)
  let _ : NullSingletonClass (areaMeasure M) := by
    constructor
    intro x
    simp [areaMeasure]
  have hw : Measurable w := measurable_of_measurable_on_compl_finite (F : Set M)
    F.finite_toSet hc.domRestrict.measurable
  have ha : ∀ᵐ x ∂areaMeasure M, x ∉ F := by
    rw [ae_iff]
    simpa using F.finite_toSet.measure_zero (areaMeasure M)
  have hn : 0 ≤ᵐ[areaMeasure M] w := ha.mono fun x hx ↦ (hpos x hx).le
  apply geometric_tree hm p hp F hc hw hi hn
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  have he : Function.support w =ᵐ[areaMeasure M] (univ : Set M) := by
    filter_upwards [ha] with x hx
    exact ⟨fun _ ↦ mem_univ x,fun _ ↦ (hpos x hx).ne'⟩
  rw [measure_congr he]
  have hh := surfaceArea_pos (M := M)
  rw [← areaMeasure_univ,measureReal_def] at hh
  exact (ENNReal.toReal_pos_iff.mp hh).1

end BKP.Coarea.Motion
