module

public import BKP.CoareaPolarAreaBase
public import BKP.CoareaSurface
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# 曲面总面积的坐标检验

在任意有限组双向 C¹ 参数片上，取使像两两不交且覆盖曲面的 Borel 参数块。
各块按两个坐标切向量的 Gram 行列式平方根对二维 Lebesgue 测度积分，
总和就是目标定理采用的 surfaceArea。逐块证明可积性，因而这里的实积分
不会触发不可积时的默认零值。紧光滑曲面上确实存在这样的有限光滑图和分块。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle BKP.Coarea
open scoped RealInnerProductSpace Bundle ContDiff ENNReal Classical Matrix

namespace BKP.Density

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {ι : Type*}

/-- 参数片可重叠，要求两两不交的是所积分的参数块在曲面上的像。 -/
structure Cells (C : ι → Patch M) (s : ι → Set Point) : Prop where
  measurable : ∀ i, MeasurableSet (s i)
  within : ∀ i, s i ⊆ (C i).e.source
  disjoint : Pairwise (Function.onFun Disjoint (fun i ↦ (C i).e '' s i))
  cover : (⋃ i, (C i).e '' s i) = univ

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

/-- 参数化的微分作用于标准坐标基。切向量的内积取自目标曲面的黎曼度量。 -/
def columns (C : Patch M) (p : Point) : Fin 2 → TangentSpace J (C.e p) :=
  ![C.field (1,0) p, C.field (0,1) p]

def jacobian (C : Patch M) (p : Point) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (columns C p)).det

/-- plane 是实直线 Lebesgue 测度与自身的乘积。 -/
def chartArea [Fintype ι] (C : ι → Patch M) (s : ι → Set Point) : ℝ :=
  ∑ i, ∫ p in s i, jacobian (C i) p ∂plane

theorem gram_det (C : Patch M) {p : Point} (hp : p ∈ C.e.source) :
    (Matrix.gram ℝ (columns C p)).det = (C.form p).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply,columns,Matrix.cons_val_zero,Matrix.cons_val_one,
    Form.det,Patch.form,C.coeff_source hp]
  rw [real_inner_comm (C.field (1,0) p) (C.field (0,1) p),pow_two]

theorem jacobian_pos (C : Patch M) {p : Point} (hp : p ∈ C.e.source) :
    0 < jacobian C p := by
  rw [jacobian,gram_det C hp]
  exact Real.sqrt_pos.mpr (Form.det_pos (C.positive hp))

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]

theorem jacobian_continuousOn (C : Patch M) :
    ContinuousOn (jacobian C) C.e.source := by
  have h : ContinuousOn (fun p ↦ Real.sqrt (C.form p).det) C.e.source :=
    (((C.coeff_cont (1,0) (1,0)).mul (C.coeff_cont (0,1) (0,1))).sub
      ((C.coeff_cont (1,0) (0,1)).pow 2)).sqrt
  exact h.congr (fun _ hp ↦ congrArg Real.sqrt (gram_det C hp))

variable [IsRiemannianManifold J M] [CompactSpace M]

section Local

variable [MeasurableSpace M] [BorelSpace M] (C : Patch M)
  {s : Set Point} (hm : MeasurableSet s) (hs : s ⊆ C.e.source)

include hm hs

theorem chart_lintegral :
    (∫⁻ p in s, ENNReal.ofReal (jacobian C p) ∂plane) = μHE[2] (C.e '' s) := by
  rw [C.area_of_chart hm hs]
  apply setLIntegral_congr_fun hm
  intro p hp
  change ENNReal.ofReal (jacobian C p) = ENNReal.ofReal (Real.sqrt (C.form p).det)
  rw [jacobian,gram_det C (hs hp)]

/-- 即使坐标域无界，单张参数片的面积仍是有限的实积分。 -/
theorem chart_integral :
    (∫ p in s, jacobian C p ∂plane) = (μHE[2] : Measure M).real (C.e '' s) := by
  have hn : 0 ≤ᵐ[plane.restrict s] jacobian C := Filter.Eventually.of_forall
    (fun _ ↦ Real.sqrt_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae hn
    (((jacobian_continuousOn C).mono hs).aestronglyMeasurable hm),
    chart_lintegral C hm hs,Measure.real]

end Local

theorem chart_integrable (C : Patch M) {s : Set Point}
    (hm : MeasurableSet s) (hs : s ⊆ C.e.source) :
    IntegrableOn (jacobian C) s plane := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := finite_surface (M := M)
  have hn : 0 ≤ᵐ[plane.restrict s] jacobian C := Filter.Eventually.of_forall
    (fun _ ↦ Real.sqrt_nonneg _)
  refine ⟨((jacobian_continuousOn C).mono hs).aestronglyMeasurable hm,
    (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  rw [chart_lintegral C hm hs]
  exact measure_lt_top _ _

/-- 任意从属可测分块的坐标面积恒等于全局曲面面积。 -/
theorem Cells.area [Fintype ι] {C : ι → Patch M} {s : ι → Set Point}
    (h : Cells C s) : chartArea C s = surfaceArea M := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := finite_surface (M := M)
  have hm (i : ι) : MeasurableSet ((C i).e '' s i) :=
    Tube.System.Comparison.chart_image_measurable _ (h.within i) (h.measurable i)
  have he := measureReal_iUnion_fintype (μ := (μHE[2] : Measure M)) h.disjoint hm
  rw [h.cover, Measure.real, total_area] at he
  rw [chartArea, he]
  exact Finset.sum_congr rfl fun i _ ↦ chart_integral _ (h.measurable i) (h.within i)

/-- 将行列式和两份一维 Lebesgue 测度都写出的全局等式。 -/
theorem surfaceArea_eq_gram [Fintype ι] {C : ι → Patch M} {s : ι → Set Point}
    (h : Cells C s) :
    surfaceArea M = ∑ i, ∫ p in s i, Real.sqrt
      (Matrix.gram ℝ (columns (C i) p)).det ∂(volume : Measure ℝ).prod volume :=
  h.area.symm

end Metric

section Partition

variable {C : ι → Patch M}

theorem Cells.cover_target {s : ι → Set Point} (h : Cells C s) :
    (⋃ i, (C i).e.target) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp
    (show x ∈ ⋃ i, (C i).e '' s i by rw [h.cover]; trivial)
  exact mem_iUnion.mpr ⟨i,(C i).e.map_source (h.within i hp)⟩

/-- 若分块原本给在曲面上，拉回后即满足参数块的条件。 -/
theorem Cells.of_target [MeasurableSpace M] [BorelSpace M] {U : ι → Set M}
    (hm : ∀ i, MeasurableSet (U i)) (hs : ∀ i, U i ⊆ (C i).e.target)
    (hd : Pairwise (Function.onFun Disjoint U)) (hc : (⋃ i, U i) = univ) :
    Cells C (fun i ↦ (C i).e.symm '' U i) := by
  have he : (fun i ↦ (C i).e '' ((C i).e.symm '' U i)) = U := by
    funext i
    rw [image_image]
    exact EqOn.image_eq (f₂ := id) (fun x hx ↦ (C i).e.right_inv (hs i hx)) |>.trans
      (image_id _)
  refine ⟨fun i ↦ Tube.System.Comparison.chart_image_measurable _ (hs i) (hm i), ?_, ?_, ?_⟩
  · exact fun i ↦ image_subset_iff.mpr fun _ hx ↦ (C i).e.map_target (hs i hx)
  · rwa [he]
  · exact (congrArg (fun v : ι → Set M ↦ ⋃ i, v i) he).trans hc

/-- 直接以曲面上的可测分块 U 为输入，积分域是各块的坐标像。 -/
theorem surfaceArea_eq_gram_of_target [Fintype ι] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
    [IsRiemannianManifold J M] {U : ι → Set M}
    (hm : ∀ i, MeasurableSet (U i)) (hs : ∀ i, U i ⊆ (C i).e.target)
    (hd : Pairwise (Function.onFun Disjoint U)) (hc : (⋃ i, U i) = univ) :
    surfaceArea M = ∑ i, ∫ p in (C i).e.symm '' U i, Real.sqrt
      (Matrix.gram ℝ (columns (C i) p)).det ∂(volume : Measure ℝ).prod volume :=
  surfaceArea_eq_gram (Cells.of_target hm hs hd hc)

/-- 先将图编号，每个点交给第一个覆盖它的参数片。允许有空块。 -/
theorem exists_cells [Fintype ι] (hc : (⋃ i, (C i).e.target) = univ) : ∃ s, Cells C s := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let r := Fintype.equivFin ι
  let U (i : ι) := (C i).e.target \ ⋃ j, ⋃ (_ : r j < r i), (C j).e.target
  have hm (i) : MeasurableSet (U i) :=
    (C i).e.open_target.measurableSet.diff
      (isOpen_iUnion (fun j ↦ isOpen_iUnion (fun _ ↦ (C j).e.open_target))).measurableSet
  have hs (i) : U i ⊆ (C i).e.target := sdiff_subset
  have hmin {x : M} {i j : ι} (hi : x ∈ U i) (hj : x ∈ (C j).e.target) : r i ≤ r j :=
    le_of_not_gt fun he ↦ hi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨he,hj⟩⟩)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (r.injective
      (le_antisymm (hmin hi (hs j hj)) (hmin hj (hs i hi))))
  have ha : (⋃ i, U i) = univ := by
    apply eq_univ_of_forall
    intro x
    let t := Finset.univ.filter (fun i ↦ x ∈ (C i).e.target)
    have ht (i) : i ∈ t ↔ x ∈ (C i).e.target := by simp [t]
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (C i).e.target by rw [hc]; trivial)
    obtain ⟨j,hj,hj'⟩ := t.exists_min_image r ⟨i,(ht i).mpr hi⟩
    refine mem_iUnion.mpr ⟨j,(ht j).mp hj,?_⟩
    intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    obtain ⟨h₁,h₂⟩ := mem_iUnion.mp hl
    exact (hj' l ((ht l).mpr h₂)).not_gt h₁
  exact ⟨_,Cells.of_target hm hs hd ha⟩

end Partition

/-- 取自原光滑结构的有限张双向光滑图，编号为 Fin n。 -/
theorem exists_smooth_cover (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] [CompactSpace M] :
    ∃ (n : ℕ) (C : Fin n → Patch M), (∀ i, Motion.Smooth (C i)) ∧
      (⋃ i, (C i).e.target) = univ := by
  choose D hx hs using (Motion.smooth_chart (M := M))
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (D i).e.target)
    (fun i ↦ (D i).e.open_target) (fun x _ ↦ mem_iUnion.mpr ⟨x,hx x⟩)
  let e := Fintype.equivFin t
  refine ⟨_,fun i ↦ D (e.symm i),fun _ ↦ hs _,eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨e ⟨i,hit⟩,by simpa only [e.symm_apply_apply] using hxi⟩

theorem exists_smooth_cells (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] [CompactSpace M] :
    ∃ (n : ℕ) (C : Fin n → Patch M) (s : Fin n → Set Point),
      (∀ i, Motion.Smooth (C i)) ∧ Cells C s := by
  obtain ⟨n,C,hs,hc⟩ := exists_smooth_cover M
  obtain ⟨s,h⟩ := exists_cells hc
  exact ⟨n,C,s,hs,h⟩

end BKP.Density
