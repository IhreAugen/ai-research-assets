module

public import BKP.GenusRank
public import BKP.Area

/-!
# 不另设路长条件的割圈数

把切割族换成有限列实际嵌入圆 ℝ/ℤ → M。光滑性和非零微分在标准周期坐标里
检验。紧参数区间上的有限长度由连续速度推出，无需指定额外的长度上界。
-/

@[expose] public noncomputable section
namespace BKP.Genus

open Set Manifold Bundle Singular unitInterval MeasureTheory
open scoped ContDiff Bundle Classical RealInnerProductSpace Topology

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)
local notation "C₁" => AddCircle (1 : ℝ)

/-- ℝ/ℤ 的标准局部参数。 -/
def period {M : Type*} (f : C₁ → M) (t : ℝ) : M := f (t : C₁)

/-- 连续嵌入，且标准周期坐标中的表达光滑、速度不为零。 -/
structure SmoothEmbedding {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (f : C₁ → M) : Prop where
  closed : Topology.IsClosedEmbedding f
  smooth : ContMDiff L J ∞ (period f)
  velocity : ∀ t : ℝ, mfderiv L J (period f) t 1 ≠ 0

/-- 仅以有限列嵌入映射及其像的补集定义可实现数目。 -/
def circleCounts (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] : Set ℕ :=
  {n | ∃ f : Fin n → C₁ → M, (∀ i, SmoothEmbedding (f i)) ∧
    Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) ∧
    IsConnected (⋃ i, range (f i))ᶜ}

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]

theorem of_loop (c : Seam.Loop M) : SmoothEmbedding (Rounding.loop c.path) :=
  ⟨c.embedding,c.contMDiff continuous_id,c.velocity_ne_zero continuous_id⟩

omit [IsManifold J ∞ M] [ChartedSpace Plane M] in
theorem range_loop {x : M} (p : Path x x) : range (Rounding.loop p) = range p := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,_,he⟩ := AddCircle.eq_coe_Ico a
    rw [← he]
    exact Rounding.run_mem p t
  · rintro ⟨t,rfl⟩
    exact ⟨((t : ℝ) : C₁),Rounding.run_eq p t⟩

namespace SmoothEmbedding

variable {f : C₁ → M} (h : SmoothEmbedding f)

/-- 在基本区间上切开参数圆。 -/
def path : Path (f 0) (f 0) where
  toFun s := period f s
  continuous_toFun := (h.smooth.continuous.comp continuous_subtypeVal)
  source' := by simp [period]
  target' := by simp [period,AddCircle.coe_period]

omit [IsManifold J ∞ M] in
theorem loop_path : Rounding.loop h.path = f := by
  funext a
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
  exact Rounding.run_eq h.path ⟨t,ht.1,ht.2.le⟩

include h in
theorem immersed (t : ℝ) : Rounding.ImmersedAt (period f) t := by
  let x := period f t
  let q := extChartAt J x ∘ period f
  have hx : period f t ∈ (chartAt Plane x).source := mem_chart_source _ _
  have hq : ContDiffAt ℝ ∞ q t :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hx).comp t (h.smooth t))
  refine ⟨x,by rwa [extChartAt_source],hq,deriv q t,?_,
    (hq.differentiableAt (by simp)).hasDerivAt⟩
  let e := trivializationAt Plane (TangentSpace J) x
  have hb : period f t ∈ e.baseSet := by
    rw [show e.baseSet = _ from TangentBundle.trivializationAt_baseSet x]
    exact hx
  have hi : Function.Injective (mfderiv J J (extChartAt J x) (period f t)) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt («I» := J) hx]
    change Function.Injective (e.continuousLinearMapAt ℝ (period f t))
    rw [← e.coe_continuousLinearEquivAt_eq hb]
    exact (e.continuousLinearEquivAt ℝ _ hb).injective
  let u := (NormedSpace.fromTangentSpace t (𝕜 := ℝ)).symm 1
  have hn : mfderiv L J q t u ≠ 0 := by
    unfold q
    rw [mfderiv_comp t (mdifferentiableAt_extChartAt hx)
      ((h.smooth t).mdifferentiableAt (by simp))]
    intro hh
    apply h.velocity t
    apply hi
    rw [map_zero]
    exact hh
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hn
  unfold u at hn
  intro he
  apply hn
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv,he,map_zero]


variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- 由切丛上连续的速度和紧区间积分自动得到有限路长。 -/
theorem finite : h.path.length ≠ ⊤ := by
  let _ := continuous_tensor (M := M)
  let F (t : ℝ) := mfderiv L J (period f) t 1
  let i : ℝ → TangentBundle L ℝ := fun t => ⟨t,(1:ℝ)⟩
  have hi : Continuous i :=
    (tangentBundleModelSpaceHomeomorph L).symm.continuous.comp
      (show Continuous (fun t : ℝ => (t,(1 : ℝ))) from continuous_id.prodMk continuous_const)
  have hc : Continuous (fun t => (F t : TangentBundle J M)) :=
    (h.smooth.continuous_tangentMap (by simp)).comp hi
  have hn : Continuous (fun t => ‖F t‖) := by
    simp_rw [norm_eq_sqrt_real_inner]
    exact (hc.inner_bundle hc).sqrt
  have hv := path_length_le_integral
    (h.smooth.of_le (by simp)).contMDiffOn h.path (fun _ => rfl)
  rw [pathELength_eq_lintegral_mfderiv_Icc] at hv
  apply ne_top_of_le_ne_top _ hv
  apply ne_of_lt
  simpa [HasFiniteIntegral,F] using hn.integrableOn_Icc (a:=0) (b:=1) |>.hasFiniteIntegral

def toLoop : Seam.Loop M where
  base := f 0
  path := h.path
  simple := Rounding.simple_iff.mp (show Rounding.Simple h.path by
    rw [Rounding.Simple,h.loop_path]
    exact h.closed.injective)
  regular := by
    intro t
    change Rounding.ImmersedAt (fun u : ℝ => Rounding.loop h.path u) t
    rw [h.loop_path]
    exact h.immersed t
  finite := h.finite

theorem image : Seam.carrier h.toLoop = range f := by
  change range h.path = _
  rw [← range_loop,h.loop_path]

end SmoothEmbedding


variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem circleCounts_eq (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] : circleCounts M = counts M := by
  ext n
  constructor
  · rintro ⟨f,hf,hd,hc⟩
    let c (i : Fin n) := (hf i).toLoop
    have he (i) : Seam.carrier (c i) = range (f i) := (hf i).image
    have hne : Function.Injective c := by
      intro i j hij
      by_contra hn
      have hv : Disjoint (range (f i)) (range (f j)) := hd hn
      rw [← he i,← he j,hij] at hv
      have hm : (c j).path 0 ∈ Seam.carrier (c j) := mem_range_self 0
      exact disjoint_left.mp hv hm hm
    let A := Finset.univ.image c
    have ht : Seam.removed A = ⋃ i, range (f i) := by
      ext x
      simp [Seam.removed,A,he]
    refine ⟨A,⟨?_,isConnected_iff_connectedSpace.mp ?_⟩,?_⟩
    · intro a ha b hb hab
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      change Disjoint (Seam.carrier (c i)) (Seam.carrier (c j))
      rw [he,he]
      exact hd (fun h => hab (congrArg c h))
    · rw [Seam.space,ht]
      exact hc
    · rw [Finset.card_image_of_injective _ hne,Finset.card_univ,Fintype.card_fin]
  · rintro ⟨A,hA,rfl⟩
    let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let f (i) := Rounding.loop (e i).val.path
    have he (i) : range (f i) = Seam.carrier (e i).val := range_loop _
    have ht : (⋃ i, range (f i)) = Seam.removed A := by
      simp_rw [he]
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨_,(e i).property,hi⟩
      · intro hx
        obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
        exact mem_iUnion.mpr ⟨i,by rwa [hi]⟩
    refine ⟨f,fun i => of_loop (e i).val,?_,?_⟩
    · intro i j hij
      rw [he,he]
      exact hA.apart (e i).property (e j).property (fun h => hij (e.injective (Subtype.ext h)))
    · rw [ht]
      exact isConnected_iff_connectedSpace.mpr hA.connected

variable [CompactSpace M] [ConnectedSpace M]

/-- 用实际嵌入圆计数。这里没有任何长度、同调类或交形式的额外假设。 -/
theorem rank_iff_circles (ho : SurfaceOrientable M) (g : ℕ) :
    modTwoRank M = 2 * g ↔ IsGreatest (circleCounts M) g := by
  rw [circleCounts_eq]
  exact rank_iff ho g

theorem circles_iff (ho : SurfaceOrientable M) (n : ℕ) :
    n ∈ circleCounts M ↔ 2 * n ≤ modTwoRank M := by
  rw [circleCounts_eq]
  exact counts_iff ho n

end BKP.Genus
