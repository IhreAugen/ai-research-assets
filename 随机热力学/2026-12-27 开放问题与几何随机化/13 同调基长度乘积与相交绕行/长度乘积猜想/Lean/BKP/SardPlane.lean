module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# 从二维到一维的 Sard 定理

关键是同时用线段两个端点都是临界点。在小球中把梯度近似为一个仿射函数。
它在两端的误差都小，在线段中间的误差也小。在临界集上得到局部二次
Hölder 界，系数可任意小。再由 Hausdorff 测度的像估计得到零测性。
-/

@[expose] public noncomputable section
namespace BKP.Sard
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology NNReal ContDiff

section Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
variable {W : Set E} {H : E →L[ℝ] E →L[ℝ] ℝ} {ε : ℝ≥0}

/-- 在两个临界点之间，梯度的线性近似在弦向上的分量自动变小。 -/
lemma segment_bound (h : ApproximatesLinearOn (fderiv ℝ f) H W ε)
    (hw : Convex ℝ W) {x y : E} (hx : x ∈ W) (hy : y ∈ W)
    (h₀ : fderiv ℝ f x = 0) (h₁ : fderiv ℝ f y = 0)
    (z : E) (hz : z ∈ segment ℝ x y) :
    ‖fderiv ℝ f z‖ ≤ 2 * ε * ‖y-x‖ := by
  have hh := h y hy x hx
  rw [h₀, h₁, sub_zero, zero_sub, norm_neg] at hh
  have hzW := hw.segment_subset hx hy hz
  have hf := h z hzW x hx
  rw [h₀, sub_zero] at hf
  have hd : ‖z-x‖ ≤ ‖y-x‖ := by
    have hdist := mem_closedBall.mp (segment_subset_closedBall_left x y hz)
    rwa [dist_comm x y, dist_eq_norm, dist_eq_norm] at hdist
  have hm : ‖H (z-x)‖ ≤ ‖H (y-x)‖ := by
    rw [segment_eq_image] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [show (1-t) • x + t • y - x = t • (y-x) by
      rw [sub_smul, one_smul, smul_sub]; abel, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  linarith [norm_le_norm_sub_add (fderiv ℝ f z) (H (z-x)),
    mul_le_mul_of_nonneg_left hd ε.coe_nonneg]

lemma bound (h : ApproximatesLinearOn (fderiv ℝ f) H W ε)
    (hw : Convex ℝ W) (hd : ∀ u ∈ W, DifferentiableAt ℝ f u) :
    HolderOnWith (2*ε) 2 f {x ∈ W | fderiv ℝ f x = 0} := by
  intro x hx y hy
  have hm := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd z (hw.segment_subset hy.1 hx.1 hz))
    (segment_bound h hw hy.1 hx.1 hy.2 hx.2)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  apply (ENNReal.toReal_le_toReal (edist_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    ← dist_edist, ← dist_edist, dist_eq_norm, dist_eq_norm]
  norm_num
  exact hm.trans_eq (by ring)

/-- 临界集上的二次 Hölder 常数可任意小。 -/
theorem local_holder {x : E} (hf : ContDiffAt ℝ 2 f x) (hε : 0 < ε) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      HolderOnWith (2*ε) 2 f {y ∈ V | fderiv ℝ f y = 0} := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hh := hd.hasStrictFDerivAt (hd.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  obtain ⟨U,hU,hH⟩ := hh.approximates_deriv_on_nhds (Or.inr hε)
  have hm : ∀ᶠ y in 𝓝 x, y ∈ U ∧ DifferentiableAt ℝ f y := by
    filter_upwards [hU, hf.eventually (by norm_num)] with y hy h
    exact ⟨hy,h.differentiableAt (by norm_num)⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_⟩
  apply bound (H := fderiv ℝ (fderiv ℝ f) x) _ (convex_ball _ _)
  · exact fun _ h => (hb h).2
  · exact fun _ ha _ hb' => hH _ (hb ha).1 _ (hb hb').1

end Local

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {f : E → ℝ}

/-- 任一开覆盖可取可数子覆盖。保留给定的开集本身，以便保留其估计。 -/
lemma countable_cover {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {s : Set X} (hs : s.Nonempty) (P : Set X → Prop)
    (h : ∀ x ∈ s, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ P V) :
    ∃ V : ℕ → Set X, s ⊆ ⋃ n, V n ∧ ∀ n, IsOpen (V n) ∧ P (V n) := by
  let ι := {V : Set X // IsOpen V ∧ P V}
  let U (i : ι) := i.val
  have hu : s ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨V,hV,hm,hp⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨V,hV,hp⟩,hm⟩
  obtain ⟨T,hT,hc⟩ := eq_open_union_countable U (fun i => i.property.1)
  rw [← hc] at hu
  have hn : T.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hu
    simp at hu
    exact hs.ne_empty hu
  obtain ⟨j,hj⟩ := hT.exists_eq_range hn
  rw [hj, biUnion_range] at hu
  exact ⟨U ∘ j, hu, fun n => (j n).property⟩

omit [NormedSpace ℝ E] in
/-- 先把开覆盖消重。像集只需次可加，原空间中的小片严格不交。 -/
theorem local_holder_image_le {C : ℝ≥0} {T : Set E} (ht : MeasurableSet T) (hst : S ⊆ T)
    (h : ∀ x ∈ S, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ HolderOnWith C 2 f (S ∩ V)) :
    volume (f '' S) ≤ C * μH[2] T := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  obtain ⟨V,hV,hp⟩ := countable_cover hs (fun W => HolderOnWith C 2 f (S ∩ W)) h
  let U (n : ℕ) := T ∩ disjointed V n
  have hm (n : ℕ) : MeasurableSet (U n) :=
    ht.inter (MeasurableSet.disjointed (fun k => (hp k).1.measurableSet) n)
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact (disjoint_disjointed V hij).mono inter_subset_right inter_subset_right
  have hu : S ⊆ ⋃ n, U n := by
    unfold U
    rw [← inter_iUnion, iUnion_disjointed]
    exact subset_inter hst hV
  have he : S = ⋃ n, S ∩ U n := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left hu]
  have bound' (n : ℕ) : volume (f '' (S ∩ U n)) ≤ C * μH[2] (U n) := by
    have hh : HolderOnWith C 2 f (S ∩ U n) :=
      (hp n).2.mono (inter_subset_inter_right S (inter_subset_right.trans (disjointed_subset V n)))
    have hl := hh.hausdorffMeasure_image_le (d := 1) (by norm_num) (by norm_num)
    norm_num [hausdorffMeasure_real] at hl
    exact hl.trans (mul_le_mul_right (measure_mono inter_subset_right) _)
  calc
    volume (f '' S) = volume (⋃ n, f '' (S ∩ U n)) := by rw [← image_iUnion, ← he]
    _ ≤ ∑' n, volume (f '' (S ∩ U n)) := measure_iUnion_le _
    _ ≤ ∑' n, (C : ℝ≥0∞) * μH[2] (U n) := tsum_le_tsum bound'
    _ = C * μH[2] (⋃ n, U n) := by rw [measure_iUnion hdis hm, ENNReal.tsum_mul_left]
    _ ≤ C * μH[2] T := mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_left)) _

/-- 不要求临界集本身可测。仅使用一个二维 Hausdorff 测度有限的外包集合。 -/
theorem finite_sard {T : Set E} (ht : MeasurableSet T) (hfin : μH[2] T ≠ ⊤)
    (hst : S ⊆ T) (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hz : ∀ x ∈ S, fderiv ℝ f x = 0) : volume (f '' S) = 0 := by
  have hlim : Tendsto (fun ε : ℝ≥0 => ((2*ε : ℝ≥0) : ℝ≥0∞) * μH[2] T)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ≥0 => 2*ε) (𝓝[>] 0) (𝓝 0) := by
      have h' : Continuous (fun ε : ℝ≥0 => 2*ε) := by fun_prop
      simpa using (h'.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.mpr h) (b := μH[2] T)
      (Or.inr hfin)
  rw [← nonpos_iff_eq_zero]
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply local_holder_image_le ht hst
  intro x hx
  obtain ⟨V,ho,hxV,hh⟩ := local_holder (hf x hx) hε
  exact ⟨V,ho,hxV,hh.mono fun y hy => ⟨hy.2,hz y hy.1⟩⟩

/-- 二维到一维的 Sard 定理。只在所讨论的临界点要求 C²。 -/
theorem plane [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 2)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x) (hz : ∀ x ∈ S, fderiv ℝ f x = 0) :
    volume (f '' S) = 0 := by
  have hn (n : ℕ) : volume (f '' (S ∩ closedBall 0 (n:ℝ))) = 0 := by
    have hfin : μH[2] (closedBall (0:E) (n:ℝ)) ≠ ⊤ := by
      have hcast : (2:ℝ) = ↑(Module.finrank ℝ E) := by rw [hd]; norm_num
      rw [hcast]
      exact (isCompact_closedBall (0:E) (n:ℝ)).measure_lt_top.ne
    exact finite_sard measurableSet_closedBall hfin inter_subset_right
      (fun x hx => hf x hx.1) (fun x hx => hz x hx.1)
  rw [← iUnion_inter_closedBall_nat S 0, image_iUnion]
  exact measure_iUnion_null hn

end Global
end BKP.Sard
