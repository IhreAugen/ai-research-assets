module

public import BKP.CoareaPolarBody
public import BKP.Geodesic
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# 文稿第 5 节引理 16，任意可求长曲线上的加权投影

对有限长度路径，累计弧长在原参数区间给出 Stieltjes 测度。
在同一张局部比较图中的每个短段上，用权重下界控制整段投影变差。
相加并令放宽因子趋于一。源曲线可以自交、回走或停顿。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory unitInterval Manifold Bundle
open BKP.Tree.Paired.Boundary
open scoped ENNReal NNReal Topology Bundle ContDiff Classical

namespace BKP.PaperAssembly

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {x y : X}

/-- 参数区间上的累计弧长，停顿对应它的常值段。 -/
def accumulated {p : Path x y} (hp : p.length ≠ ⊤) : StieltjesFunction I :=
  ⟨elapsed p,Geodesic.elapsed_mono hp,
    fun _ ↦ (elapsed_continuous hp).continuousAt.continuousWithinAt⟩

variable {p : Path x y}

/-- 半开时间段的测度正是相应子路长度。这个等式不要求路径单射。 -/
theorem mass_segment (hp : p.length ≠ ⊤) {s t : I} (hst : s ≤ t) :
    (accumulated hp).measure (Ioc s t) = eVariationOn p (Icc s t) := by
  rw [StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (elapsed p t - elapsed p s) = _
  rw [elapsed_sub hp hst, ENNReal.ofReal_toReal (subpath_finite hp s t),length_subpath p hst]
  rfl

theorem mass_full (hp : p.length ≠ ⊤) :
    (accumulated hp).measure (Ioc 0 1) = p.length := by
  have he : Icc (0:I) 1 = univ := eq_univ_of_forall (fun x ↦ x.property)
  rw [mass_segment hp zero_le_one,he,Path.length_eq_eVariationOn]

def weightedLength (p : Path x y) (hp : p.length ≠ ⊤) (w : X → ℝ≥0∞) :=
  ∫⁻ t in Ioc (0:I) 1, w (p t) ∂(accumulated hp).measure

theorem constant_weight (hp : p.length ≠ ⊤) (k : ℝ≥0∞) :
    weightedLength p hp (fun _ ↦ k) = k * p.length := by
  rw [weightedLength,setLIntegral_const,mass_full]

theorem length_finite (hp : p.length ≠ ⊤) {w : X → ℝ} (h : ContinuousOn w (range p)) :
    weightedLength p hp (fun z ↦ ENNReal.ofReal (w z)) ≠ ⊤ := by
  obtain ⟨b,hb⟩ := ((isCompact_range p.continuous).image_of_continuousOn h).bddAbove
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal b * p.length)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp) ?_
  rw [← constant_weight hp, weightedLength,weightedLength]
  exact setLIntegral_mono' measurableSet_Ioc (fun t _ ↦
    ENNReal.ofReal_le_ofReal (hb (mem_image_of_mem w (mem_range_self t))))

theorem segment_cost (hp : p.length ≠ ⊤) {ρ : X → Y} {w : X → ℝ≥0∞}
    {V : Set X} {K : ℝ≥0} {c : ℝ} {s t : I} (hst : s ≤ t)
    (hv : MapsTo p (Icc s t) V) (hl : LipschitzOnWith K ρ V)
    (hk : ∀ z ∈ V, (K:ℝ≥0∞) ≤ ENNReal.ofReal c * w z) :
    eVariationOn (ρ ∘ p) (Icc s t) ≤
      ∫⁻ u in Ioc s t, ENNReal.ofReal c * w (p u) ∂(accumulated hp).measure := by
  refine (hl.comp_eVariationOn_le hv).trans ?_
  rw [← mass_segment hp hst,← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc (fun u hu ↦ hk _ (hv (Ioc_subset_Icc_self hu)))

theorem sum_segments (μ : Measure I) (f : I → ℝ≥0∞) {t : ℕ → I} (ht : Monotone t) (n : ℕ) :
    ∑ i ∈ Finset.range n, (∫⁻ u in Ioc (t i) (t (i+1)), f u ∂μ) =
      ∫⁻ u in Ioc (t 0) (t n), f u ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,
      ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le _)) (ht (Nat.le_succ _))]

/-- 局部 Lipschitz 比较足以得到按遍历次数计费的整体估计。 -/
theorem project_length (hp : p.length ≠ ⊤) {ρ : X → Y} {w : X → ℝ≥0∞}
    (hc : ∀ z ∈ range p, ControlAt ρ w z) :
    eVariationOn (ρ ∘ p) univ ≤ weightedLength p hp w := by
  by_cases hfin : weightedLength p hp w = ⊤
  · rw [hfin]
    exact le_top
  have ht : Tendsto (fun c : ℝ ↦ ENNReal.ofReal c * weightedLength p hp w)
      (𝓝[>] 1) (𝓝 (weightedLength p hp w)) := by
    have h : Continuous (fun c : ℝ ↦ ENNReal.ofReal c * weightedLength p hp w) :=
      (ENNReal.continuous_mul_const hfin).comp ENNReal.continuous_ofReal
    simpa using (h.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with c he
  choose V K ho hx hl hk using (fun t : I ↦ hc (p t) (mem_range_self t) c he)
  have hf : univ ⊆ ⋃ t, p ⁻¹' V t := fun t _ ↦ mem_iUnion.mpr ⟨t,hx t⟩
  obtain ⟨t,h₀,hm,⟨n,hn⟩,hw⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun u ↦ (ho u).preimage p.continuous) hf
  have hd : univ = Icc (t 0) (t n) := by
    rw [h₀,hn n le_rfl]
    exact (eq_univ_of_forall (fun x : I ↦ x.property)).symm
  rw [hd, ← eVariationOn.sum' _ hm]
  have hb (i) : eVariationOn (ρ ∘ p) (Icc (t i) (t (i+1))) ≤
      ∫⁻ u in Ioc (t i) (t (i+1)), ENNReal.ofReal c * w (p u) ∂(accumulated hp).measure := by
    obtain ⟨z,hz⟩ := hw i
    exact segment_cost hp (hm (Nat.le_succ i)) hz (hl z) (hk z)
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ hb i)).trans
  rw [sum_segments _ _ hm n, h₀, hn n le_rfl,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_rfl

theorem projection (hp : p.length ≠ ⊤) {ρ : X → Y} {w : X → ℝ}
    (hw : ContinuousOn w (range p))
    (hc : ∀ z ∈ range p, ControlAt ρ (fun a ↦ ENNReal.ofReal (w a)) z) :
    ∃ q : Path (ρ x) (ρ y), (q : I → Y) = ρ ∘ p ∧ q.length ≠ ⊤ ∧
      q.length ≤ weightedLength p hp (fun a ↦ ENNReal.ofReal (w a)) := by
  have hr : ContinuousOn ρ (range p) := by
    intro z hz
    obtain ⟨V,K,ho,hv,hl,_⟩ := hc z hz 2 (by norm_num)
    exact (hl.continuousOn.continuousAt (ho.mem_nhds hv)).continuousWithinAt
  refine ⟨p.map' hr, rfl,?_⟩
  rw [Path.length_eq_eVariationOn]
  have h := project_length hp hc
  exact ⟨ne_top_of_le_ne_top (length_finite hp hw) h,h⟩

end BKP.PaperAssembly

namespace BKP.Tube.System.Comparison

open BKP.PaperAssembly
local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]
  (G : S.Comparison) (h : PathConnectedSpace S.Capped)

/-- 直接在实际光滑封帽面的度量下应用上式，允许路径无限次接触赤道。 -/
theorem projection_rectifiable (hs : S.Framed) {x y : S.Capped} (p : Path x y)
    (ha : ∀ t : I, p t ∉ S.poles) :
    letI := G.metric h
    ∀ hp : p.length ≠ ⊤, ∃ q : Path (S.radial x) (S.radial y),
      (q : I → M) = S.radial ∘ p ∧ q.length ≠ ⊤ ∧
      q.length ≤ weightedLength p hp (fun a ↦ ENNReal.ofReal (S.poleWeight a)) := by
  let _ := G.metric h
  intro hp
  apply projection hp
  · rintro _ ⟨t,rfl⟩
    exact (S.poleWeight_cont (ha t)).continuousWithinAt
  rintro _ ⟨t,rfl⟩
  exact G.radial_control h hs _ (ha t)

end BKP.Tube.System.Comparison

namespace BKP.PaperAssembly

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
open scoped RealInnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {x y : X} (p : Path x y)

/-- 分段 C¹ 允许每个闭小区间有自己的参数表达，折角两侧的导数不必相同。 -/
def PiecewiseC1 : Prop :=
  ∃ (t : ℕ → I) (n : ℕ), t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
    ∀ i < n, ∃ γ : ℝ → X, ContMDiffOn L₁ J 1 γ (Icc 0 1) ∧
      ∀ u : I, p.subpath (t i) (t (i+1)) u = γ u

variable [IsManifold J ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X]

set_option backward.isDefEq.respectTransparency false in
theorem c1_finite {γ : ℝ → X} (hg : ContMDiffOn L₁ J 1 γ (Icc 0 1))
    (he : ∀ u : I, p u = γ u) : p.length ≠ ⊤ := by
  let _ := continuous_tensor (M := X)
  let F (t : ℝ) := mfderivWithin L₁ J γ (Icc 0 1) t 1
  let i : ℝ → TangentBundle L₁ ℝ := fun t ↦ ⟨t,(1:ℝ)⟩
  have hi : Continuous i :=
    (tangentBundleModelSpaceHomeomorph L₁).symm.continuous.comp
      (show Continuous (fun t : ℝ ↦ (t,(1 : ℝ))) from continuous_id.prodMk continuous_const)
  have hu : UniqueMDiffOn L₁ (Icc (0:ℝ) 1) := by
    intro t ht
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc zero_lt_one t ht
  have hc : ContinuousOn (fun t ↦ (F t : TangentBundle J X)) (Icc 0 1) :=
    (hg.continuousOn_tangentMapWithin le_rfl hu).comp hi.continuousOn (fun _ ht ↦ ht)
  have hn : ContinuousOn (fun t ↦ ‖F t‖) (Icc 0 1) := by
    simp_rw [norm_eq_sqrt_real_inner]
    exact (hc.inner_bundle hc).sqrt
  have hv := path_length_le_integral hg p he
  rw [pathELength_eq_lintegral_mfderivWithin_Icc] at hv
  have hfin : IntegrableOn (fun t ↦ ‖F t‖) (Icc 0 1) := hn.integrableOn_Icc
  apply ne_top_of_le_ne_top _ hv
  apply ne_of_lt
  simpa [HasFiniteIntegral,F] using hfin.hasFiniteIntegral

theorem PiecewiseC1.finite {p : Path x y} (h : PiecewiseC1 p) : p.length ≠ ⊤ := by
  obtain ⟨t,n,h₀,h₁,hm,h⟩ := h
  have hfull : Icc (t 0) (t n) = univ := by
    rw [h₀,h₁]
    exact eq_univ_of_forall (fun x ↦ x.property)
  rw [Path.length_eq_eVariationOn,← hfull,← eVariationOn.sum' _ hm]
  apply ENNReal.sum_ne_top.mpr
  intro i hi
  obtain ⟨γ,hγ,he⟩ := h i (Finset.mem_range.mp hi)
  have h' := c1_finite _ hγ he
  rw [length_subpath _ (hm (Nat.le_succ i))] at h'
  exact h'

end BKP.PaperAssembly

namespace BKP.Tube.System.Comparison

open BKP.PaperAssembly
local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]
  (G : S.Comparison) (h : PathConnectedSpace S.Capped)

/-- 引理 16 的路径部分。分段 C¹ 的可求长性也在结论中给出。 -/
theorem projection_piecewise (hs : S.Framed) {x y : S.Capped} (p : Path x y)
    (ha : ∀ t : I, p t ∉ S.poles) :
    letI := G.metric h
    PiecewiseC1 p → ∃ hp : p.length ≠ ⊤, ∃ q : Path (S.radial x) (S.radial y),
      (q : I → M) = S.radial ∘ p ∧ q.length ≠ ⊤ ∧
      q.length ≤ weightedLength p hp (fun a ↦ ENNReal.ofReal (S.poleWeight a)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  intro hp
  exact ⟨hp.finite, G.projection_rectifiable h hs p ha hp.finite⟩

end BKP.Tube.System.Comparison
