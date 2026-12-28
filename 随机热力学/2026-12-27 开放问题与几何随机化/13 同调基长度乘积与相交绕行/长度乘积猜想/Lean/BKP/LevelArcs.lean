module

public import BKP.LineCircle
public import BKP.TraceSmooth
public import BKP.IntersectionNormal

/-!
# 正则水平的有限个可求长圆

在子浸没坐标中，水平集是直线，直线的小闭区间是紧嵌入弧。
冻结的度量给出其一维 Hausdorff 测度的有限上界。对整个水平集用有限覆盖，
对每个圆用简单曲线的长度不超过像的一维测度。
-/

@[expose] public noncomputable section
namespace BKP
open Set Filter unitInterval Function MeasureTheory Manifold Metric Bundle
open scoped Topology ENNReal NNReal Bundle ContDiff

section Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- 只要求每条局部弧的像有有限一维测度，区间参数不必是弧长。 -/
def Line.FiniteArcs (K : Set X) : Prop :=
  ∀ x : K, ∃ p : C(I,K), Injective p ∧ range p ∈ 𝓝 x ∧
    (∃ s ∈ Ioo (0:I) 1, p s = x) ∧ μH[1] (Subtype.val '' range p) < ⊤

theorem Line.FiniteArcs.finite_length {K : Set X} (h : Line.FiniteArcs K)
    [CompactSpace K] : μH[1] K < ⊤ := by
  choose p _ hn _ hf using h
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => range (p x)) (fun x _ => hn x)
  refine (measure_mono ?_).trans_lt (measure_biUnion_lt_top s.finite_toSet (fun x _ => hf x))
  intro x hx
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨x,hx⟩ : K)))
  exact mem_iUnion₂.mpr ⟨y,hy,⟨x,hx⟩,hm,rfl⟩

theorem Ball.levels_of_finite_arcs {f : X → ℝ} {t : ℝ}
    (hk : IsCompact (Coarea.level f t)) (h : Line.FiniteArcs (Coarea.level f t)) :
    Nonempty (Ball.LevelCurves f t) := by
  let K := Coarea.level f t
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hc : Line.Charts K := by
    intro y
    obtain ⟨q,hi,hn,he,_⟩ := h y
    exact ⟨q,hi,hn,he⟩
  obtain ⟨n,x,p,hi,hd,he⟩ := hc.circles
  let q (j : Fin n) := (p j).map continuous_subtypeVal
  have hq (j : Fin n) : InjOn (q j) (Iio 1) :=
    fun _ ha _ hb he' => hi j ha hb (Subtype.ext he')
  refine ⟨⟨n,fun i => (x i).val,q,?_,fun i s => (p i s).property,hq,?_,?_⟩⟩
  · intro i
    exact ((Coarea.length_le_image (q i) (hq i)).trans_lt
      ((measure_mono (by rintro _ ⟨s,rfl⟩; exact (p i s).property)).trans_lt h.finite_length)).ne
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨u,hu⟩
    exact disjoint_left.mp (hd hij) (mem_range_self s) ⟨u,Subtype.ext hu⟩
  · intro y hy
    obtain ⟨i,s,hs⟩ := he ⟨y,hy⟩
    exact ⟨i,s,congrArg Subtype.val hs⟩

end Metric

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [MeasurableSpace M] [BorelSpace M]

namespace Coarea
variable {f : M → ℝ} {t : ℝ}

/-- 竖直线上的一个紧区间。只需有限性，冻结比较因子取二。 -/
lemma Patch.vertical_chunk (C : Patch M) {z : ℝ} (hz : (t,z) ∈ C.e.source) :
    ∃ a b : ℝ, a < z ∧ z < b ∧ (∀ u ∈ Icc a b, (t,u) ∈ C.e.source) ∧
      μH[1] ((fun u => C.e (t,u)) '' Icc a b) < ⊤ := by
  have hz' : (t,z) ∈ C.tensor.V := hz
  obtain ⟨W,ho,hw,hs,hb⟩ := C.pullback.freezing (t,z) hz' 2 (by norm_num)
  have hline : Continuous (fun u : ℝ => (t,u)) := continuous_const.prodMk continuous_id
  obtain ⟨l,r,⟨hl,hr⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((ho.preimage hline).mem_nhds hw)
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb',hb''⟩ := exists_between hr
  have hi (u : ℝ) (h : u ∈ Icc a b) : (t,u) ∈ W :=
    hu ⟨ha.trans_le h.1,h.2.trans_lt hb''⟩
  refine ⟨a,b,ha',hb',fun u h => hs (hi u h),?_⟩
  let G := C.tensor.G (t,z)
  let K : ℝ≥0 := ⟨2 * Real.sqrt G.zz, by positivity⟩
  have hlip : LipschitzOnWith K (fun u => C.e (t,u)) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu' v hv
    have h := (hb _ (hi u hu') _ (hi v hv)).1
    have hG : G.positive := C.tensor.pos (t,z) hz'
    rw [← Form.frame_dist hG,Form.vertical_dist hG] at h
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    rw [Real.dist_eq,show (K:ℝ) = 2 * Real.sqrt G.zz from rfl,mul_assoc]
    exact_mod_cast h
  apply (hlip.hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)).trans_lt
  rw [hausdorffMeasure_real,Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_one ENNReal.coe_ne_top)
    ENNReal.ofReal_lt_top

end Coarea

lemma affine_interval {a b : ℝ} (hab : a < b) :
    ∃ r : I → ℝ, Continuous r ∧ Injective r ∧
      (∀ s, r s ∈ Icc a b) ∧ Ioo a b ⊆ r '' Ioo (0:I) 1 := by
  let r := fun s : I => a + s.val * (b-a)
  have hr : Continuous r := by unfold r; fun_prop
  have hm : StrictMono r := by
    intro s t h
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (show (s:ℝ) < t from h) (sub_pos.mpr hab)) _
  have h₀ : r 0 = a := by simp [r]
  have h₁ : r 1 = b := by simp [r]
  refine ⟨r,hr,hm.injective,fun s =>
    ⟨h₀.ge.trans (hm.monotone (unitInterval.nonneg s)),
      (hm.monotone (unitInterval.le_one s)).trans h₁.le⟩,?_⟩
  simpa only [h₀,h₁] using intermediate_value_Ioo (zero_le_one : (0:I) ≤ 1) hr.continuousOn

namespace Coarea

theorem finite_arcs {f : M → ℝ} (hf : ContMDiff J L₁ ∞ f) {t : ℝ}
    (hreg : ∀ x, f x = t → slope f x ≠ 0) : Line.FiniteArcs (level f t) := by
  let K := level f t
  intro x
  obtain ⟨C,hx,ha⟩ := regular_patch ((hf x.val).of_le (by simp)) (hreg x.val x.property)
  let coord := C.e.symm
  have inv (y : K) (hy : y.val ∈ C.e.target) : (t,(coord y.val).2) = coord y.val := by
    have h := ha _ (C.e.map_target hy)
    rw [C.e.right_inv hy] at h
    exact Prod.ext ((show f y.val = t from y.property).symm.trans h) rfl
  let z := (coord x.val).2
  have hz : (t,z) ∈ C.e.source := (inv x hx).symm ▸ C.e.map_target hx
  obtain ⟨a,b,hl,hr,hu,hm⟩ := C.vertical_chunk hz
  obtain ⟨r,hc,hi,hr',ho⟩ := affine_interval (hl.trans hr)
  have hs (s : I) : (t,r s) ∈ C.e.source := hu _ (hr' s)
  let p : C(I,K) := ⟨fun s => ⟨C.e (t,r s),ha _ (hs s)⟩,
    (C.e.continuousOn.comp_continuous (continuous_const.prodMk hc) hs).subtype_mk _⟩
  have he (y : K) (hy : y.val ∈ C.e.target) (hy' : (coord y.val).2 ∈ Ioo a b) :
      ∃ s ∈ Ioo (0:I) 1, p s = y := by
    obtain ⟨s,hs',hes⟩ := ho hy'
    refine ⟨s,hs',Subtype.ext ?_⟩
    change C.e (t,r s) = y.val
    rw [hes,inv y hy]
    exact C.e.right_inv hy
  refine ⟨p,?_,?_,he x hx ⟨hl,hr⟩,?_⟩
  · intro s u h
    exact hi (congrArg Prod.snd (C.e.injOn (hs s) (hs u) (congrArg Subtype.val h)))
  · have hd : ContinuousAt (fun y : K => (coord y.val).2) x :=
      ((C.e.continuousAt_symm hx).comp continuous_subtypeVal.continuousAt).snd
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (C.e.open_target.mem_nhds hx),hd.preimage_mem_nhds (Ioo_mem_nhds hl hr)] with y hy hy'
    obtain ⟨s,_,hs'⟩ := he y hy hy'
    exact ⟨s,hs'⟩
  · apply (measure_mono _).trans_lt hm
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨r s,hr' s,rfl⟩

end Coarea

variable [CompactSpace M]

theorem Ball.regular_levels : Ball.RegularLevels M := by
  intro f hf t hreg
  apply Ball.levels_of_finite_arcs _ (Coarea.finite_arcs hf hreg)
  exact (isClosed_eq hf.continuous continuous_const).isCompact

variable [SecondCountableTopology M] [Nonempty M]

/-- 引理 9。除黎曼曲面条件及单位同调收缩长度外，只要求对角线附近
距离平方为 C²。不输入切片、水平圆、相交配对或测地线的额外光滑性。 -/
theorem Ball.core_of_diagonal (h : Pair.DiagonalC2 M) (hs : UnitSystole M)
    (hq : 0 < modTwoRank M) :
    LoopBasisWithin M (modTwoRank M)
      ((32 * surfaceArea M + modTwoRank M) * L (modTwoRank M)) :=
  Ball.core_of_regular h Ball.regular_levels (Intersection.geodesic_flat h) hs hq

end BKP
