module

public import BKP.PaperTreeGraph
public import BKP.PaperTreeCosts
public import BKP.PaperTreeRoot

/-!
# 展开稿 §§1–3 的补充核对入口

从外部给出的仅是闭黎曼曲面、终端、禁点集和权重。原始单元与全部历史
的积分估计、共同的确定样本、内移前后周长差和最终几何均指同一组函数。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Set Filter MeasureTheory Manifold Bundle BKP.Tree BKP.Tree.Paired
open BKP.Coarea BKP.Coarea.Motion
open scoped Topology ENNReal Bundle ContDiff Classical

variable {m : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]

theorem diameter_coarse [Nonempty M] {R : ℝ} (h : ∀ x y : M, 2 * dist x y < R) :
    2 * Metric.diam (Set.univ : Set M) < R := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α:=M × M))
    (show Continuous (fun p : M × M ↦ dist p.1 p.2) from
      continuous_fst.dist continuous_snd).continuousOn
  have hd : Metric.diam (Set.univ : Set M) ≤ dist p.1 p.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg (fun x _ y _ ↦ hp (Set.mem_univ (x,y)))
  linarith [h p.1 p.2]

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

omit [CompactSpace M] [IsManifold J ∞ M] in
theorem slope_shift {f : M → ℝ} (hf : ContMDiff J L₁ ∞ f) (c : ℝ) (x : M) :
    Coarea.slope (fun y ↦ f y + c) x = Coarea.slope f x := by
  have h := mfderiv_add (g:=fun _ : M ↦ c) ((hf x).mdifferentiableAt (by simp))
    mdifferentiableAt_const
  rw [mfderiv_const] at h
  exact congrArg (fun L : TangentSpace J x →L[ℝ] ℝ ↦ ‖L‖) (h.trans (add_zero _))

variable [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [MeasurableSpace M] [BorelSpace M]
  {T : Terminals M m} {F : Finset M} {ν : Measure M} {W : ℝ}

/-- 曲面测地距离与终端、层函数、两个期望、固定样本和最终几何之间的联系。 -/
structure Experiment (Z : Construction T ν W F) : Prop extends Ledger Z where
  initial : 2 * Metric.diam (Set.univ : Set M) < T.R
  everywhere : ∀ x y : M, 2 * dist x y < T.R
  smooth : ∀ i, ContMDiff J L₁ ∞ (T.f i)
  slopes : ∀ i x, Coarea.slope (T.f i) x ≤ 3/2
  no_ties : ∀ᵐ x ∂areaMeasure M, Function.Injective (fun i ↦ T.f i x)
  order_independent : ∀ᵐ t ∂shiftLaw, RegularLevel ν T.f T.R t T.J ∧
    (∀ j ≤ T.J, TwoSides T.f (t * radius T.R j)) ∧
    ∀ σ : Equiv.Perm (Fin m), ∀ j ≤ T.J,
      (∀ i, Good (cell T.f σ (t * radius T.R j) i)) ∧
      (∀ h : History m j, Good (PaperTree.refined T.f σ T.R t h))
  raw_average :
    (∑ σ, ∫ t, ∑ j ∈ Finset.range (T.J+1), radius T.R j *
      fullCost ν T.f T.R j σ t ∂shiftLaw) / orderCount m ≤ 3 * H m * W
  refined_average :
    (∑ σ, ∫ t, ∑ j ∈ Finset.range (T.J+1),
      4 * radius T.R j * refinedCost ν T.f σ T.R t j ∂shiftLaw) / orderCount m ≤
        24 * H m * W

abbrev weighted (w : M → ℝ) : Measure M :=
  (μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))

variable [SecondCountableTopology M]

set_option maxHeartbeats 270000 in
/-- 非负可积权的版本仅需总质量严格为正。 -/
theorem experiment (hm : 0 < m) (p : Fin m → M) (hp : Function.Injective p)
    (F : Finset M) {w : M → ℝ}
    (hc : ContinuousOn w (F : Set M)ᶜ) (hw : Measurable w)
    (hi : Integrable w (areaMeasure M)) (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hpos : 0 < ∫ x, w x ∂areaMeasure M) :
    ∃ T : Terminals M m, T.p = p ∧ ∃ Z : Construction T
      (weighted w) (∫ x, w x ∂areaMeasure M) F, Experiment Z := by
  let _ : Nonempty M := ⟨p ⟨0,hm⟩⟩
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  let _ : NullSingletonClass (μH[1] : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨R,N,hR,hcoarse,hfine⟩ := finite_scales p hp
  obtain ⟨f,hf,ha,hb,hgrad⟩ := Smoothing.tree_distances (areaMeasure M) p N hR
  let L := local_of_smooth F hw hn hi hf ha hb (fun _ _ t ht h perm a j _ i ↦
    region_arcs hc hf hR (zero_lt_one.trans_le ht.1) h perm a j i)
  let A := L.toApproximation hw hi hn
  let c := radius R N / 50
  have hrad := radius_pos hR N
  have hc' : 0 < c := by unfold c; positivity
  obtain ⟨s,hs,htie,hgood⟩ := choose_common_offsets (μ:=areaMeasure M) A.f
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
  have hco := (A.translated_coarea D c s rfl rfl rfl).toScalar hR N
  have hr : ∀ᵐ t ∂shiftLaw, RegularLevel (weighted w) T.f R t N ∧
      (∀ j ≤ N, TwoSides T.f (t * radius R j)) ∧ InPosition F f R c s t ∧ 0 < t := by
    filter_upwards [hgood,shiftLaw_mem] with t ht ht'
    have hu := zero_lt_one.trans_le ht'.1
    have hinit : InPosition F f R c s t := smooth_in_position F hf hw hn hi hb ht
    exact ⟨A.critical.regular hR ht' ht N,fun j _ ↦ level_two_sides hf hinit j,hinit,hu⟩
  have hdata : ∀ᵐ t ∂shiftLaw, RegularLevel (weighted w) D.f R t N ∧
      ∀ j ≤ N, TwoSides D.f (t * radius R j) :=
    hr.mono fun _ h ↦ ⟨h.1,h.2.1⟩
  obtain ⟨Z,hZ⟩ := choose_tree T D hm F rfl hcont hpos hco (A.critical.moved_finite c s)
    (hr.mono fun t h ↦ ⟨h.1,h.2.1,fun σ ↦
      ⟨fun j _ ↦ good_cell hf hR h.2.2.2 h.2.2.1 σ j,
        fun _ _ ↦ good_refined hf hR h.2.2.2 h.2.2.1 σ,
        fun a _ ↦ ⟨fun j _ i ↦ region_perimeter hc hf hR h.2.2.2 h.2.2.1 σ a j i,
          good_regions hf hR h.2.2.2 h.2.2.1 σ a N⟩⟩⟩)
  have hv : D.f = T.f := rfl
  have hw' : D.w = w := rfl
  have raw := harmonic_cost hco hR hcont hdata
  have ref := expectation hco hR hcont hdata
  rw [hv,hw'] at raw ref
  refine ⟨T,rfl,Z,?_⟩
  constructor
  · exact hZ
  · exact diameter_coarse hcoarse
  · exact hcoarse
  · exact fun i ↦ (hf i).add contMDiff_const
  · intro i x
    change Coarea.slope (fun y ↦ f i y + c * s i) x ≤ _
    rw [slope_shift (hf i)]
    exact ((hgrad i).grad x).trans_eq (by norm_num)
  · exact htie
  · filter_upwards [hr] with t h
    exact ⟨h.1,h.2.1,fun σ j _ ↦ ⟨good_cell hf hR h.2.2.2 h.2.2.1 σ j,
      good_refined hf hR h.2.2.2 h.2.2.1 σ⟩⟩
  · exact raw
  · exact ref


/-- 引理 4 原假设。在禁点集上的任意有限赋值不会更改积分与保留的周长。 -/
theorem weighted_tree (hm : 0 < m) (p : Fin m → M)
    (hp : Function.Injective p) (F : Finset M) {w : M → ℝ}
    (hc : ContinuousOn w (F : Set M)ᶜ) (hpos : ∀ x ∉ F, 0 < w x)
    (hi : Integrable w (areaMeasure M)) :
    ∃ T : Terminals M m, T.p = p ∧ ∃ Z : Construction T
      (weighted w) (∫ x, w x ∂areaMeasure M) F, Experiment Z := by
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
  apply experiment hm p hp F hc hw hi hn
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  have he : Function.support w =ᵐ[areaMeasure M] (univ : Set M) := by
    filter_upwards [ha] with x hx
    exact ⟨fun _ ↦ mem_univ x,fun _ ↦ (hpos x hx).ne'⟩
  rw [measure_congr he]
  have hh := surfaceArea_pos (M := M)
  rw [← areaMeasure_univ,measureReal_def] at hh
  exact (ENNReal.toReal_pos_iff.mp hh).1

omit [CompactSpace M] [IsManifold J ∞ M] [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [SecondCountableTopology M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [ChartedSpace Plane M] in
/-- 对同一组边界圆逐个计加权周长，不要求权重有界。 -/
theorem sum_components {U : Set M} (C : Circles U) (ν : Measure M) :
    ν (frontier U) = ∑ i, ν (Set.range (C.loop i).2) := by
  rw [C.exact_union,measure_iUnion C.separate
    (fun i ↦ (isCompact_range (C.loop i).2.continuous).measurableSet),tsum_fintype]

omit [IsManifold J ∞ M] [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [SecondCountableTopology M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [BorelSpace M] in
/-- 可以将树边对应的开域换成紧的带角闭域，内点、边界、加权周长均可直接读取。 -/
theorem closed_subsurface {Z : Construction T ν W F} (h : Ledger Z)
    (e : Branch Z.a T.J) :
    IsCompact (closure (domain Z e)) ∧
    interior (closure (domain Z e)) = domain Z e ∧
    frontier (closure (domain Z e)) = frontier (domain Z e) ∧
    Piecewise (domain Z e) ∧ Nonempty (Circles (domain Z e)) ∧
    Disjoint (frontier (domain Z e)) (↑F ∪ Set.range T.p) := by
  obtain ⟨G⟩ := h.final_geometry
  have hp := G.piecewise e
  refine ⟨isClosed_closure.isCompact,hp.regular,hp.frontier_closure,hp,⟨G.circles e⟩,?_⟩
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact Z.avoids_forbidden (depth_le e) (below_mem e) (by simpa using hx') hx


section Representatives

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- 改动有限集上的权重值不会改变面积积分，也不会改变加权长度测度。 -/
theorem off_finite {u v : X → ℝ} {S : Set X} (hs : S.Finite) (he : EqOn u v Sᶜ) :
    (∫ x, u x ∂areaMeasure X) = ∫ x, v x ∂areaMeasure X ∧ weighted u = weighted v := by
  let _ : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (by norm_num : (0:ℝ) < 1)
  let _ : NullSingletonClass (μH[2] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (by norm_num : (0:ℝ) < 2)
  have h : areaMeasure X S = 0 := by
    simp [areaMeasure,hs.measure_zero (μH[2])]
  constructor
  · apply integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂areaMeasure X, x ∉ S by rw [ae_iff]; simpa using h] with x hx
    exact he hx
  · apply withDensity_congr_ae
    filter_upwards [show ∀ᵐ x ∂(μH[1] : Measure X), x ∉ S by
      rw [ae_iff]; simpa using hs.measure_zero (μH[1])] with x hx
    exact congrArg _ (he hx)

/-- 可数族有限长度的 Borel 水平集的并是面积零集。在其上把 1 换成 2，
所有这些水平集的加权长度都翻倍，而面积积分不变。 -/
theorem change_levels (C : ℕ → Set X)
    (hc : ∀ n, MeasurableSet (C n)) (hfin : ∀ n, μH[1] (C n) ≠ ⊤) :
    ∃ v : X → ℝ, Measurable v ∧ (∀ x, 0 < v x) ∧
      (∫ x, v x ∂areaMeasure X) = (∫ _ : X, (1:ℝ) ∂areaMeasure X) ∧
      (∀ n, weighted v (C n) = 2 * μH[1] (C n)) := by
  let S := ⋃ n, C n
  let v := S.piecewise (fun _ ↦ (2:ℝ)) (fun _ ↦ 1)
  have h0 : areaMeasure X S = 0 := by
    apply measure_iUnion_null
    intro n
    have hn := (Measure.hausdorffMeasure_zero_or_top
      (show (1:ℝ) < 2 by norm_num) (C n)).resolve_right (hfin n)
    simp [areaMeasure,hn]
  refine ⟨v,measurable_const.piecewise (MeasurableSet.iUnion hc) measurable_const,
    fun x ↦ ?_,?_,?_⟩
  · by_cases h : x ∈ S <;> simp [v,h]
  · apply integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂areaMeasure X, x ∉ S by rw [ae_iff]; simpa using h0] with x hx
    simp [v,hx]
  · intro n
    rw [weighted,withDensity_apply _ (hc n)]
    calc
      _ = ∫⁻ _ in C n, (2:ℝ≥0∞) ∂(μH[1]) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hc n)] with x hx
        have h : x ∈ S := Set.mem_iUnion.mpr ⟨n,hx⟩
        simp [v,h]
      _ = _ := by simp

end Representatives

end BKP.PaperTree
