module

public import BKP.SardPlane
public import BKP.Target
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# 曲面到一、二、三维的临界值

由可数坐标覆盖把各维数的欧氏引理搬回曲面。单函数的临界水平在球面积和
加权分区中都需要排除。二、三函数分别控制同时取值的非横截相遇和三重点。
-/

@[expose] public noncomputable section
namespace BKP.Sard
open Set MeasureTheory Metric Filter Manifold
open scoped ENNReal Topology NNReal ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "J" => 𝓘(ℝ, Plane)

/-- 一张坐标图中的曲面子集。 -/
def withinChart (x : M) (S : Set M) : Set Plane :=
  {u ∈ (chartAt Plane x).target | (chartAt Plane x).symm u ∈ S}

theorem null_of_charts [SecondCountableTopology M] {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (f : M → Y) (S : Set M)
    (h : ∀ x : M, ν ((f ∘ (chartAt Plane x).symm) '' withinChart x S) = 0) :
    ν (f '' S) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  have hh : ∀ x ∈ S, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ν (f '' (S ∩ V)) = 0 := by
    intro x _
    refine ⟨(chartAt Plane x).source, (chartAt Plane x).open_source, mem_chart_source _ _, ?_⟩
    refine measure_mono_null ?_ (h x)
    rintro _ ⟨y,⟨hy,hV⟩,rfl⟩
    have he := (chartAt Plane x).left_inv hV
    exact ⟨chartAt Plane x y,⟨(chartAt Plane x).map_source hV,he.symm ▸ hy⟩,congrArg f he⟩
  obtain ⟨V,hV,hp⟩ := countable_cover hs (fun V => ν (f '' (S ∩ V)) = 0) hh
  have he : S = ⋃ n, S ∩ V n := by rw [← inter_iUnion, inter_eq_self_of_subset_left hV]
  conv_lhs => rw [he, image_iUnion]
  exact measure_iUnion_null fun n => (hp n).2

variable [IsManifold J ∞ M]

theorem chart_smooth (x : M) {u : Plane} (hu : u ∈ (chartAt Plane x).target) :
    ContMDiffAt J J ∞ (chartAt Plane x).symm u :=
  contMDiffOn_chart_symm.contMDiffAt ((chartAt Plane x).open_target.mem_nhds hu)

variable [SecondCountableTopology M]

/-- 引理 8 与引理 4 所需的标量 Sard 定理。 -/
theorem scalar {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    volume (f '' {x | mfderiv J 𝓘(ℝ, ℝ) f x = 0}) = 0 := by
  apply null_of_charts
  intro x
  apply plane (by simp [BKP.Plane])
  · intro u hu
    have he := (hf _).comp u (chart_smooth x hu.1)
    exact (contMDiffAt_iff_contDiffAt.mp he).of_le (by simp)
  intro u hu
  have hm := mfderiv_comp u ((hf _).mdifferentiableAt (by simp))
    ((chart_smooth x hu.1).mdifferentiableAt (by simp))
  have hz : mfderiv J 𝓘(ℝ, ℝ) f ((chartAt Plane x).symm u) = 0 := hu.2
  rw [hz, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hm
  ext v
  have hv := DFunLike.congr_fun hm ((NormedSpace.fromTangentSpace u).symm v)
  simpa using congrArg (NormedSpace.fromTangentSpace _) hv

/-- 三个实函数的同步取值集在三维 Lebesgue 测度下为零。 -/
theorem triple {F : M → Fin 3 → ℝ} (hf : ContMDiff J 𝓘(ℝ, Fin 3 → ℝ) ∞ F) :
    volume (range F) = 0 := by
  rw [← image_univ]
  apply null_of_charts
  intro x
  have hd : DifferentiableOn ℝ (F ∘ (chartAt Plane x).symm) (withinChart x univ) := by
    intro u hu
    have hc := contMDiffAt_iff_contDiffAt.mp ((hf _).comp u (chart_smooth x hu.1))
    exact (hc.differentiableAt (by simp)).differentiableWithinAt
  have ht := hd.dimH_image_le.trans (dimH_mono (subset_univ _))
  rw [Real.dimH_univ_eq_finrank] at ht
  have he : (μH[↑(3:ℝ≥0)] : Measure (Fin 3 → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin 3)
  rw [← he]
  apply hausdorffMeasure_of_dimH_lt
  exact ht.trans_lt (by norm_num [Plane])

abbrev Coord := Fin 2 → ℝ

/-- 两个分量在相遇点给出局部光滑坐标。这同时保证相交横截与局部唯一。 -/
def PairAt (F : M → Coord) (x : M) : Prop :=
  ∃ e : OpenPartialHomeomorph M Coord, x ∈ e.source ∧ EqOn F e e.source ∧
    ContMDiffAt 𝓘(ℝ, Coord) J ∞ e.symm (F x)

def axes : Plane ≃L[ℝ] Coord := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

def patch (x : M) : OpenPartialHomeomorph M Coord :=
  (chartAt Plane x).transHomeomorph axes.toHomeomorph

omit [SecondCountableTopology M] in
lemma patch_smooth (x : M) {u : Coord} (hu : u ∈ (patch x).target) :
    ContMDiffAt 𝓘(ℝ, Coord) J ∞ (patch x).symm u := by
  exact (chart_smooth x (u := axes.symm u) hu).comp u
    (contMDiffAt_iff_contDiffAt.mpr axes.symm.contDiff.contDiffAt)

variable {F : M → Coord}

omit [SecondCountableTopology M] in
lemma patch_regular (hf : ContMDiff J 𝓘(ℝ, Coord) ∞ F) (x : M)
    {u : Coord} (hu : u ∈ (patch x).target)
    (hd : (fderiv ℝ (F ∘ (patch x).symm) u).det ≠ 0) :
    PairAt F ((patch x).symm u) := by
  let G := F ∘ (patch x).symm
  let A := (LinearMap.equivOfDetNeZero (fderiv ℝ G u).toLinearMap hd).toContinuousLinearEquiv
  have hG : ContDiffAt ℝ ∞ G u :=
    contMDiffAt_iff_contDiffAt.mp ((hf _).comp u (patch_smooth x hu))
  have hA : HasFDerivAt G (A : Coord →L[ℝ] Coord) u :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let Q := hG.toOpenPartialHomeomorph G hA hn
  have hq : u ∈ Q.source := hG.mem_toOpenPartialHomeomorph_source hA hn
  refine ⟨(patch x).trans Q, ⟨(patch x).map_target hu,?_⟩,?_,?_⟩
  · change (patch x) ((patch x).symm u) ∈ Q.source
    rwa [(patch x).right_inv hu]
  · intro y hy
    change F y = F ((patch x).symm (patch x y))
    rw [(patch x).left_inv hy.1]
  · have hb : ContMDiffAt 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) ∞ Q.symm (G u) :=
      contMDiffAt_iff_contDiffAt.mpr (hG.to_localInverse hA hn)
    have hz : Q.symm (G u) ∈ (patch x).target := by
      rw [show Q.symm (G u) = u from Q.left_inv hq]
      exact hu
    exact (patch_smooth x hz).comp (G u) hb

/-- 几乎每对阈值都同时给出局部坐标，不仅仅是交点集可数。 -/
theorem pair (hf : ContMDiff J 𝓘(ℝ, Coord) ∞ F) :
    volume (F '' {x | ¬ PairAt F x}) = 0 := by
  apply null_of_charts
  intro x
  let G := F ∘ (patch x).symm
  let S := {u ∈ (patch x).target | ¬ PairAt F ((patch x).symm u)}
  have hn : volume (G '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ G) volume
    · intro u hu
      have he : ContDiffAt ℝ ∞ G u :=
        contMDiffAt_iff_contDiffAt.mp ((hf _).comp u (patch_smooth x hu.1))
      exact (he.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    · intro u hu
      exact not_ne_iff.mp fun h => hu.2 (patch_regular hf x hu.1 h)
  refine measure_mono_null ?_ hn
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨axes u,?_,?_⟩
  · change axes.symm (axes u) ∈ (chartAt Plane x).target ∧
      ¬PairAt F ((chartAt Plane x).symm (axes.symm (axes u)))
    rw [axes.symm_apply_apply]
    exact hu
  · change F ((chartAt Plane x).symm (axes.symm (axes u))) = _
    rw [axes.symm_apply_apply]
    rfl

omit [SecondCountableTopology M] [IsManifold J ∞ M] in
/-- 紧曲面上的横截交点数有限。 -/
theorem finite_pair [CompactSpace M] (hf : Continuous F) (v : Coord)
    (hv : v ∉ F '' {x | ¬ PairAt F x}) : {x | F x = v}.Finite := by
  have hc : IsCompact {x | F x = v} := (isClosed_singleton.preimage hf).isCompact
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hp : PairAt F x := by
    by_contra h
    exact hv ⟨x,h,hx⟩
  obtain ⟨e,he,hm,_⟩ := hp
  refine ⟨e.source,e.open_source,eq_singleton_iff_unique_mem.mpr ⟨⟨he,hx⟩,?_⟩⟩
  rintro y ⟨hy,hy'⟩
  exact e.injOn hy he ((hm hy).symm.trans ((Eq.trans hy' (Eq.symm hx)).trans (hm he)))

/-- 可以使用任意与临界点相容的非负梯度模长表达。 -/
theorem scalar_zero {f g : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hz : ∀ x, g x = 0 → mfderiv J 𝓘(ℝ, ℝ) f x = 0) :
    volume (f '' {x | g x = 0}) = 0 :=
  measure_mono_null (image_mono (fun x h => hz x h)) (scalar hf)

end BKP.Sard
