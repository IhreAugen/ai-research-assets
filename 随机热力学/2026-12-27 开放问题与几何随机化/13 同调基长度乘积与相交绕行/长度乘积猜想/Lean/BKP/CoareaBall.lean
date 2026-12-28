module

public import BKP.CoareaUses
public import BKP.TreeProjection

/-!
# 共面积公式与球切片的实际周长

一条有限长参数曲线的像的一维 Hausdorff 测度不超过曲线长度。
对源参数除首尾端点外单射的闭路，树的投影长度估计取恒等映射后给出反向不等式。
故正则水平集分解为互不相交的简单闭路时，Ball.SectionData 中的总长度可从
水平测度导出。没有把这条几何识别作为切片数据的一部分输入。
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter unitInterval
open scoped Classical ENNReal

namespace BKP.Coarea

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- 取累计长度参数的任意原像。原路径在时钟的每个纤维上恒定，
故得到定义在时钟值域上的 1-Lipschitz 参数化。 -/
theorem image_le_length {x y : X} (p : Path x y) (hf : p.length ≠ ⊤) :
    μH[1] (Set.range p) ≤ p.length := by
  let read := fun r : ℝ ↦ if hr : r ∈ Set.range (elapsed p) then Classical.choose hr else 0
  have hread : ∀ r ∈ Set.range (elapsed p), elapsed p (read r) = r := by
    intro r hr
    rw [show read r = Classical.choose hr by simp only [read, dite_eq_left hr]]
    exact Classical.choose_spec hr
  have honto : Set.range p ⊆ (p ∘ read) '' Set.range (elapsed p) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨elapsed p t, Set.mem_range_self t, ?_⟩
    exact dist_le_zero.mp (by
      have h := Geodesic.dist_le_elapsed hf (read (elapsed p t)) t
      rwa [hread _ (Set.mem_range_self t), sub_self, abs_zero] at h)
  have hl : LipschitzOnWith 1 (p ∘ read) (Set.range (elapsed p)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro r hr s hs
    have h := Geodesic.dist_le_elapsed hf (read r) (read s)
    rw [hread _ hr, hread _ hs] at h
    simpa [Real.dist_eq, abs_sub_comm] using h
  have htime : Set.range (elapsed p) ⊆ Set.Icc 0 p.length.toReal := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(Geodesic.elapsed_zero p).symm.le.trans
      (Geodesic.elapsed_mono hf (unitInterval.nonneg t)),
      (Geodesic.elapsed_mono hf (unitInterval.le_one t)).trans (Geodesic.elapsed_one hf).le⟩
  calc
    _ ≤ μH[1] ((p ∘ read) '' Set.range (elapsed p)) := measure_mono honto
    _ ≤ μH[1] (Set.range (elapsed p)) := by
      simpa using hl.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1)
    _ ≤ μH[1] (Icc 0 p.length.toReal) := measure_mono htime
    _ = p.length := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hf]

open BKP.Tree.Paired.Boundary in
/-- 仅在源参数区间 [0,1) 上要求单射，允许首尾相接。 -/
theorem length_le_image {x y : X} (p : Path x y) (hi : Set.InjOn p (Set.Iio 1)) :
    p.length ≤ μH[1] (Set.range p) := by
  have h : ∀ z ∈ Set.range p, ControlAt (id : X → X) (fun _ ↦ 1) z := by
    intro z _ c hc
    refine ⟨Set.univ, 1, isOpen_univ, Set.mem_univ z,
      LipschitzWith.id.lipschitzOnWith, fun _ _ ↦ ?_⟩
    simpa using ENNReal.ofReal_le_ofReal hc.le
  have hh := projected_length measurable_const p.continuous hi h p rfl
  exact (show weighted (fun _ ↦ 1) = (μH[1] : Measure X) from withDensity_one) ▸ hh


theorem simple_length {x y : X} (p : Path x y) (hi : Set.InjOn p (Set.Iio 1))
    (hf : p.length ≠ ⊤) : μH[1] (Set.range p) = p.length :=
  le_antisymm (image_le_length p hf) (length_le_image p hi)

variable {γ : ClosedGeodesic X} {c : I} {f g : X → ℝ} {t : ℝ}

/-- 水平集真实分量的参数化要求。横截计数和奇偶性留在 SectionData 中。 -/
structure SimpleSection (D : Ball.SectionData γ c f t) : Prop where
  simple : ∀ i, Set.InjOn (D.p i) (Set.Iio 1)
  separate : Pairwise fun i j ↦ Disjoint (Set.range (D.p i)) (Set.range (D.p j))
  covers : ∀ x, f x = t → ∃ i, x ∈ Set.range (D.p i)

theorem SimpleSection.total {D : Ball.SectionData γ c f t} (E : SimpleSection D) :
    μH[1] (level f t) = ∑ i, (D.p i).length := by
  have hu : level f t = ⋃ i, Set.range (D.p i) := by
    ext x
    constructor
    · exact fun hx ↦ Set.mem_iUnion.mpr (E.covers x hx)
    · intro hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      exact D.level i y
  rw [hu, measure_iUnion (f := fun i ↦ Set.range (D.p i)) E.separate
    (fun i ↦ (isCompact_range (D.p i).continuous).measurableSet), tsum_fintype]
  exact Finset.sum_congr rfl (fun i _ ↦ simple_length _ (E.simple i) (D.rect i))

theorem SimpleSection.length {D : Ball.SectionData γ c f t} (E : SimpleSection D) :
    D.len = (μH[1] : Measure X).real (level f t) := by
  rw [measureReal_def, E.total, ENNReal.toReal_sum (fun i _ ↦ D.rect i)]
  rfl

variable {μ : Measure X} [IsFiniteMeasure μ] [SecondCountableTopology X]

/-- 由局部面积和弧长度量、距离近似条件及普通水平圈的拓扑数据，
直接得到小球估计需要的全部积分输入。 -/
def toSlices (D : Atlas μ (μH[1]) f g) {ε : ℝ}
    (happrox : ∀ y, |f y - dist (γ.path c) y| < ε)
    (hg : ∀ᵐ x ∂μ, g x ≤ 1 + ε)
    (hsec : ∀ᵐ t : ℝ, f (γ.path c) < t →
      (∀ a, circleGap c a = 1 / 2 → t < f (γ.path a)) →
      ∃ E : Ball.SectionData γ c f t, SimpleSection E) :
    Ball.Slices μ γ c ε where
  f := f
  approx := happrox
  perimeter t := (μH[1] : Measure X).real (level f t)
  integrable _ _ := (D.level_integrable hg).2.intervalIntegrable
  coarea _ _ h := D.band_bound hg h
  regular := by
    filter_upwards [hsec] with t ht
    intro h₁ h₂
    obtain ⟨E, hE⟩ := ht h₁ h₂
    exact ⟨E, hE.length⟩

theorem ball_from_local
    (hs : UnitSystole X) (hn : Singular.loopClass F₂ γ.path ≠ 0)
    (hγ : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (hdata : ∀ ε : ℝ, 0 < ε → ∃ f g : X → ℝ, Atlas μ (μH[1]) f g ∧
      (∀ y, |f y - dist (γ.path c) y| < ε) ∧ (∀ᵐ x ∂μ, g x ≤ 1 + ε) ∧
      ∀ᵐ t : ℝ, f (γ.path c) < t →
        (∀ a, circleGap c a = 1 / 2 → t < f (γ.path a)) →
        ∃ E : Ball.SectionData γ c f t, SimpleSection E)
    {R : ℝ} (hp : 0 < R) (hR : R ≤ 1 / 4) :
    2 * R ^ 2 ≤ μ.real (Metric.ball (γ.path c) R) := by
  refine Ball.area_lower hs hn hγ ?_ hp hR
  intro ε he
  obtain ⟨_, _, A, h₁, h₂, h₃⟩ := hdata ε he
  exact ⟨toSlices A h₁ h₂ h₃⟩

end BKP.Coarea
