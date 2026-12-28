module

public import BKP.Coarea
public import BKP.Tree
public import BKP.Ball

/-!
# 带权树和小球切片采用同一个二维标量共面积公式

树给弧长测度乘以面积权 w。小球使用 w=1，再将子集取为开区间的原像。
临界水平按零测例外处理，端点不产生额外边界项。
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical

namespace BKP.Coarea

variable {m : ℕ}

section Tree

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X] {μ σ : Measure X}

/-- 与树中全轴输入的精确接口。权重只要求可测、面积可积且几乎处处非负。 -/
theorem tree_coarea (D : BKP.Tree.AreaData μ m) (hw : Measurable D.w)
    (A : ∀ i, Atlas μ σ (D.f i) (D.g i)) :
    BKP.Tree.Coarea D (σ.withDensity (fun x ↦ ENNReal.ofReal (D.w x))) := by
  have hg : ∀ i, ∀ᵐ x ∂μ, D.g i x ≤ 3 / 2 :=
    fun i ↦ D.grad_le.mono (fun _ hx ↦ (hx i).2)
  exact ⟨fun i _ hE ↦ ((A i).bounded hw D.w_nonneg D.w_int (hg i) hE).2.1,
    fun i _ hE ↦ ((A i).bounded hw D.w_nonneg D.w_int (hg i) hE).2.2⟩

end Tree

section Approximation

open BKP.Tree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X] {μ σ : Measure X} {p : Fin m → X}
  {w : X → ℝ} {R : ℝ} {J : ℕ}

/-- 原始距离近似所需的上游条件，省去任何切片积分或周长平均的假设。 -/
structure LocalApproximation (μ σ : Measure X) (p : Fin m → X) (w : X → ℝ)
    (R : ℝ) (J : ℕ) where
  f : Fin m → X → ℝ
  g : Fin m → X → ℝ
  cont : ∀ i, Continuous (f i)
  accuracy : ∀ i x, |f i x - dist (p i) x| < radius R J / 100
  atlas : ∀ i, Atlas μ σ (f i) (g i)
  bound : ∀ᵐ x ∂μ, ∀ i, g i x ≤ 3 / 2
  critical : CriticalValues (σ.withDensity (fun x ↦ ENNReal.ofReal (w x))) f
  arcMotion : ∀ s : Fin m → ℝ, (∀ i, s i ∈ Set.Icc (1 : ℝ) 2) →
    ∀ t ∈ Set.Icc (1 : ℝ) 2, critical.Generic R (radius R J / 50) s t →
    ∀ (π : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ), j ≤ J →
    ∀ i, Nonempty (MovingArcs (fun δ ↦
      (σ.withDensity (fun x ↦ ENNReal.ofReal (w x))).real (frontier
        (region (moved f (radius R J / 50) s) π R t a j i δ))))

def LocalApproximation.toApproximation (D : LocalApproximation μ σ p w R J)
    (hm : Measurable w) (hw : Integrable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    Approximation μ (σ.withDensity (fun x ↦ ENNReal.ofReal (w x))) p w R J where
  f := D.f
  g := D.g
  cont := D.cont
  accuracy := D.accuracy
  g_meas i := (D.atlas i).g_meas
  grad_le := D.bound.mono (fun x h i ↦ ⟨(D.atlas i).nonneg x, h i⟩)
  fibre_int i _ hE :=
    ((D.atlas i).bounded hm hn hw (D.bound.mono (fun _ h ↦ h i)) hE).2.1
  coarea i _ hE :=
    ((D.atlas i).bounded hm hn hw (D.bound.mono (fun _ h ↦ h i)) hE).2.2
  critical := D.critical
  arcMotion := D.arcMotion

/-- 给定局部分析输入即构造同一棵树。未要求弧长测度本身为 σ 有限。 -/
theorem tree_from_local [CompactSpace X] [SFinite μ] [NullSingletonClass σ]
    (hm : 0 < m) (p : Fin m → X) (hp : Function.Injective p) (F : Finset X)
    (hwm : Measurable w) (hw : Integrable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwpos : 0 < ∫ x, w x ∂μ)
    (hlocal : ∀ (R : ℝ) (J : ℕ), 0 < R → Nonempty (LocalApproximation μ σ p w R J)) :
    ∃ T : Terminals X m, T.p = p ∧
      Nonempty (Construction T (σ.withDensity (fun x ↦ ENNReal.ofReal (w x))) (∫ x, w x ∂μ) F) :=
  tree_from_surface_data hm p hp F hw hn hwpos fun R J hR ↦
    (hlocal R J hR).map (fun A ↦ A.toApproximation hwm hw hn)

end Approximation


section Levels

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X] {μ σ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℝ} {K : ℝ} (D : Atlas μ σ f g)

include D

/-- 取 w=1 得到弧长本身的积分，不引入新的切片测度。 -/
theorem Atlas.unweighted (hg : ∀ᵐ x ∂μ, g x ≤ K) {E : Set X} (hE : MeasurableSet E) :
    (∀ᵐ a : ℝ, σ {x | f x = a ∧ x ∈ E} < ⊤) ∧
    Integrable (fun a : ℝ ↦ σ.real {x | f x = a ∧ x ∈ E}) volume ∧
    (∫ a : ℝ, σ.real {x | f x = a ∧ x ∈ E}) = ∫ x, E.indicator g x ∂μ := by
  have h := D.bounded (w := fun _ ↦ (1 : ℝ)) measurable_const
    (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) hg hE
  have hν : σ.withDensity (fun _ ↦ ENNReal.ofReal 1) = σ := by
    simp only [ENNReal.ofReal_one]
    exact withDensity_one
  simpa only [hν, one_mul] using h

theorem Atlas.level_integrable (hg : ∀ᵐ x ∂μ, g x ≤ K) :
    (∀ᵐ a : ℝ, σ (level f a) < ⊤) ∧
    Integrable (fun a : ℝ ↦ σ.real (level f a)) volume := by
  obtain ⟨ha, hb, _⟩ := D.unweighted hg MeasurableSet.univ
  simpa [level] using And.intro ha hb

/-- 开区间原像上的精确公式。外层实数积分加入右端点不改变其值。 -/
theorem Atlas.interval (hg : ∀ᵐ x ∂μ, g x ≤ K) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, σ.real (level f t)) = ∫ x in f ⁻¹' Ioo a b, g x ∂μ := by
  have hE : MeasurableSet (f ⁻¹' Ioo a b) := D.f_meas measurableSet_Ioo
  have h (t : ℝ) : (Ioo a b).indicator (fun s ↦ σ.real (level f s)) t =
      σ.real {x | f x = t ∧ x ∈ f ⁻¹' Ioo a b} := by
    by_cases ht : t ∈ Ioo a b
    · rw [Set.indicator_of_mem ht]
      congr 1
      ext x
      exact ⟨fun hx ↦ ⟨hx, show f x ∈ Ioo a b from (show f x = t from hx).symm ▸ ht⟩,
        fun hx ↦ hx.1⟩
    · have hnone : {x | f x = t ∧ x ∈ f ⁻¹' Ioo a b} = ∅ := by
        ext x
        exact iff_of_false (fun hx ↦ ht (hx.1 ▸ (show f x ∈ Ioo a b from hx.2)))
          (Set.notMem_empty _)
      rw [Set.indicator_of_notMem ht, hnone, measureReal_empty]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, funext h, (D.unweighted hg hE).2.2,
    integral_indicator hE]

/-- 应用于球估计的一侧界。 -/
theorem Atlas.band_bound (hg : ∀ᵐ x ∂μ, g x ≤ K) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, σ.real (level f t)) ≤ K * μ.real (f ⁻¹' Ioo a b) := by
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ K := by
    filter_upwards [hg] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (D.nonneg x)]
  have hgi : Integrable g μ := by
    simpa using (integrable_const (μ := μ) (1 : ℝ)).mul_bdd D.g_meas.aestronglyMeasurable hb
  rw [D.interval hg hab]
  apply (integral_mono_ae hgi.integrableOn (integrable_const K) (ae_restrict_of_ae hg)).trans
  rw [setIntegral_const, smul_eq_mul, mul_comm]

end Levels

end BKP.Coarea
