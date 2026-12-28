module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# 二维曲面上标量函数的共面积公式

在逐点给出的子浸没坐标 (a,z) 中使用两个**不加权**的局部测度表示。
第一个表示面积，第二个表示固定 a 的单弧弧长。由正定二次型和梯度的定义
得到雅可比恒等式，Tonelli 定理给出每张图上的任意非负可测权公式。
在可数子覆盖上逐次去掉重复部分，最后分别处理临界点和临界值。
全过程不要求整张曲面上的弧长测度 σ 有限或 σ 有限分解。
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical

namespace BKP.Coarea

/-! ## 度量矩阵的局部计算 -/

/-- (a,z) 坐标下的度量矩阵的三个系数。 -/
structure Form where
  aa : ℝ
  az : ℝ
  zz : ℝ

namespace Form

def square (G : Form) (u v : ℝ) : ℝ := G.aa * u ^ 2 + 2 * G.az * u * v + G.zz * v ^ 2

def det (G : Form) : ℝ := G.aa * G.zz - G.az ^ 2

def positive (G : Form) : Prop := ∀ u v, u ≠ 0 ∨ v ≠ 0 → 0 < G.square u v

/-- 坐标向量 (u,v) 表示 ∇a，前两式分别和两个坐标基向量配对。
最后一式指定非负数 g 是这个向量的度量长度。 -/
def grad (G : Form) (g : ℝ) : Prop :=
  0 ≤ g ∧ ∃ u v, G.aa * u + G.az * v = 1 ∧ G.az * u + G.zz * v = 0 ∧
    g ^ 2 = G.square u v

theorem zz_pos {G : Form} (h : G.positive) : 0 < G.zz := by
  simpa [square] using h 0 1 (Or.inr one_ne_zero)

theorem det_pos {G : Form} (h : G.positive) : 0 < G.det := by
  have hzz := zz_pos h
  have hv := h G.zz (-G.az) (Or.inl hzz.ne')
  rw [show G.square G.zz (-G.az) = G.zz * G.det by unfold square det; ring] at hv
  exact pos_of_mul_pos_right hv hzz.le

theorem norm_det {G : Form} {g : ℝ} (h : G.grad g) : g ^ 2 * G.det = G.zz := by
  obtain ⟨_, u, v, h₁, h₂, hn⟩ := h
  have hu : g ^ 2 = u := by
    rw [hn, show G.square u v =
        u * (G.aa * u + G.az * v) + v * (G.az * u + G.zz * v) by unfold square; ring,
      h₁, h₂, mul_one, mul_zero, add_zero]
  rw [hu, show u * G.det =
    G.zz * (G.aa * u + G.az * v) - G.az * (G.az * u + G.zz * v) by unfold det; ring,
    h₁, h₂, mul_one, mul_zero, sub_zero]

theorem grad_pos {G : Form} {g : ℝ} (h : G.positive) (hg : G.grad g) : 0 < g := by
  refine lt_of_le_of_ne hg.1 ?_
  intro he
  have hn := norm_det hg
  rw [← he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hn
  exact (zz_pos h).ne hn

theorem jacobian {G : Form} {g : ℝ} (hg : G.grad g) :
    Real.sqrt G.det * g = Real.sqrt G.zz := by
  rw [← norm_det hg, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.1, mul_comm]

end Form

/-! ## 一张子浸没坐标图 -/

abbrev Point := ℝ × ℝ

def plane : Measure Point := (volume : Measure ℝ).prod volume

/-- 面积与弧长均在坐标域外延拓为零。系数在域外可任意可测地延拓。 -/
structure Tensor where
  V : Set Point
  domain : MeasurableSet V
  G : Point → Form
  det_meas : Measurable (fun p ↦ (G p).det)
  zz_meas : Measurable (fun p ↦ (G p).zz)
  pos : ∀ p ∈ V, (G p).positive

namespace Tensor

def area (T : Tensor) : Point → ℝ≥0∞ :=
  T.V.indicator fun p ↦ ENNReal.ofReal (Real.sqrt (T.G p).det)

def speed (T : Tensor) : Point → ℝ≥0∞ :=
  T.V.indicator fun p ↦ ENNReal.ofReal (Real.sqrt (T.G p).zz)

theorem area_meas (T : Tensor) : Measurable T.area :=
  (T.det_meas.sqrt.ennreal_ofReal).indicator T.domain

theorem speed_meas (T : Tensor) : Measurable T.speed :=
  (T.zz_meas.sqrt.ennreal_ofReal).indicator T.domain

end Tensor

variable {X : Type*} [MeasurableSpace X] {μ σ : Measure X} {f g : X → ℝ}

def level (f : X → ℝ) (a : ℝ) : Set X := {x | f x = a}

theorem measurable_level (hf : Measurable f) (a : ℝ) : MeasurableSet (level f a) :=
  hf (measurableSet_singleton a)

/-- 两个局部测度的坐标表示。参数化 ψ 的第一坐标就是 f。
计算只在 T.V 中使用梯度。面积和弧长的表示不含待证的切片积分等式。 -/
structure Chart (μ σ : Measure X) (f g : X → ℝ) (U : Set X) where
  T : Tensor
  ψ : Point → X
  measurable : Measurable ψ
  image : ψ '' T.V = U
  adapted : ∀ p ∈ T.V, f (ψ p) = p.1
  gradient : ∀ p ∈ T.V, (T.G p).grad (g (ψ p))
  area : μ.restrict U = Measure.map ψ (plane.withDensity T.area)
  arc : ∀ a, σ.restrict (U ∩ level f a) =
    Measure.map (fun z : ℝ ↦ ψ (a,z)) (volume.withDensity (fun z ↦ T.speed (a,z)))


namespace Chart

variable {U : Set X} (A : Chart μ σ f g U)

include A in
theorem positive (x : X) (hx : x ∈ U) : 0 < g x := by
  rw [← A.image] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact Form.grad_pos (A.T.pos p hp) (A.gradient p hp)

/-- 两个局部密度由梯度长度相连，坐标域外两边同为零。 -/
theorem density (p : Point) :
    A.T.area p * ENNReal.ofReal (g (A.ψ p)) = A.T.speed p := by
  by_cases h : p ∈ A.T.V
  · rw [Tensor.area, Tensor.speed, Set.indicator_of_mem h, Set.indicator_of_mem h,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Form.jacobian (A.gradient p h)]
  · simp [Tensor.area, Tensor.speed, h]

variable {h : X → ℝ≥0∞}

/-- 局部 Tonelli 被积函数。 -/
def integrand (A : Chart μ σ f g U) (h : X → ℝ≥0∞) (p : Point) : ℝ≥0∞ :=
  A.T.speed p * h (A.ψ p)

theorem integrand_meas (hh : Measurable h) : Measurable (A.integrand h) :=
  A.T.speed_meas.mul (hh.comp A.measurable)

theorem arc_integral (hh : Measurable h) (a : ℝ) :
    (∫⁻ x in U ∩ level f a, h x ∂σ) = ∫⁻ z : ℝ, A.integrand h (a,z) := by
  have hp : Measurable (fun z : ℝ ↦ (a,z)) := measurable_const.prodMk measurable_id
  erw [A.arc, lintegral_map hh (A.measurable.comp hp),
    lintegral_withDensity_eq_lintegral_mul volume (A.T.speed_meas.comp hp)
      (hh.comp (A.measurable.comp hp))]
  rfl

theorem area_integral (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x in U, h x * ENNReal.ofReal (g x) ∂μ) = ∫⁻ p, A.integrand h p ∂plane := by
  have hm := hh.mul hg.ennreal_ofReal
  erw [A.area, lintegral_map hm A.measurable,
    lintegral_withDensity_eq_lintegral_mul plane A.T.area_meas (hm.comp A.measurable)]
  apply lintegral_congr
  intro p
  change A.T.area p * (h (A.ψ p) * ENNReal.ofReal (g (A.ψ p))) =
    A.T.speed p * h (A.ψ p)
  rw [← A.density, mul_comm (h _), mul_assoc]

include A in
/-- 在任意可测片 s ⊆ U 上给出切片可测性与公式。此处 σ 不必为 σ 有限。 -/
theorem on_piece (hg : Measurable g) (hh : Measurable h)
    {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ U) :
    Measurable (fun a : ℝ ↦ ∫⁻ x in s ∩ level f a, h x ∂σ) ∧
    (∫⁻ a : ℝ, ∫⁻ x in s ∩ level f a, h x ∂σ) =
      ∫⁻ x in s, h x * ENNReal.ofReal (g x) ∂μ := by
  have hm := hh.indicator hs
  have h₁ (a : ℝ) :
      (∫⁻ x in s ∩ level f a, h x ∂σ) = ∫⁻ z : ℝ, A.integrand (s.indicator h) (a,z) := by
    rw [← A.arc_integral hm, lintegral_indicator hs,
      Measure.restrict_restrict hs, ← Set.inter_assoc, Set.inter_eq_self_of_subset_left hsub]
  have h₂ : (∫⁻ x in s, h x * ENNReal.ofReal (g x) ∂μ) =
      ∫⁻ p, A.integrand (s.indicator h) p ∂plane := by
    rw [← A.area_integral hg hm]
    have he : (fun x ↦ s.indicator h x * ENNReal.ofReal (g x)) =
        s.indicator (fun x ↦ h x * ENNReal.ofReal (g x)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he, lintegral_indicator hs, Measure.restrict_restrict hs,
      Set.inter_eq_self_of_subset_left hsub]
  rw [funext h₁, h₂]
  exact ⟨Measurable.lintegral_prod_right (A.integrand_meas hm),
    (lintegral_prod _ (A.integrand_meas hm).aemeasurable).symm⟩

end Chart


/-! ## 正则部分的可数分片 -/

def regular (g : X → ℝ) : Set X := {x | g x ≠ 0}

variable [TopologicalSpace X]

/-- 临界值零测，正则点上逐点给出子浸没坐标。允许常值函数和空正则集。 -/
structure Atlas (μ σ : Measure X) (f g : X → ℝ) : Prop where
  f_meas : Measurable f
  g_meas : Measurable g
  sard : volume (f '' {x | g x = 0}) = 0
  chart : ∀ x ∈ regular g, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (Chart μ σ f g U)

namespace Atlas

variable (D : Atlas μ σ f g)

include D

theorem nonneg (x : X) : 0 ≤ g x := by
  by_cases hx : g x = 0
  · exact hx.ge
  obtain ⟨_, _, hu, ⟨A⟩⟩ := D.chart x hx
  exact (A.positive _ hu).le

theorem regular_ae : ∀ᵐ a : ℝ, regular g ∩ level f a = level f a := by
  have h : ∀ᵐ a : ℝ, a ∉ f '' {x | g x = 0} := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h ↦ not_not.mp h) D.sard
  filter_upwards [h] with a ha
  exact inter_eq_self_of_subset_right (fun x hx hzero ↦ ha ⟨x, hzero, hx⟩)

variable [SecondCountableTopology X]

/-- 只在正则集非空时枚举坐标图，避免对空图集强添一个坐标图。 -/
theorem countable_charts (hr : (regular g).Nonempty) :
    ∃ U : ℕ → Set X, (⋃ n, U n) = regular g ∧
      (∀ n, IsOpen (U n)) ∧ ∀ n, Nonempty (Chart μ σ f g (U n)) := by
  let ι := {U : Set X // IsOpen U ∧ Nonempty (Chart μ σ f g U)}
  let V := fun i : ι ↦ i.val
  have hV : (⋃ i, V i) = regular g := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ((Classical.choice i.property.2).positive x hi).ne'
    · intro hx
      obtain ⟨U, hU, hmem, hC⟩ := D.chart _ hx
      exact Set.mem_iUnion.mpr ⟨⟨U, hU, hC⟩, hmem⟩
  obtain ⟨s, hcnt, hs⟩ := eq_open_union_countable V (fun i ↦ i.property.1)
  rw [hV] at hs
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hs
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty] at hs
    exact hr.ne_empty hs.symm
  obtain ⟨i, hi⟩ := hcnt.exists_eq_range hne
  rw [hi, Set.biUnion_range] at hs
  exact ⟨V ∘ i, hs, fun n ↦ (i n).property.1, fun n ↦ (i n).property.2⟩

variable [OpensMeasurableSpace X] {h : X → ℝ≥0∞}

/-- 局部公式的可数拼接。每个正则点只放在第一张包含它的图上。 -/
theorem regular_lintegral (hh : Measurable h) :
    Measurable (fun a : ℝ ↦ ∫⁻ x in regular g ∩ level f a, h x ∂σ) ∧
    (∫⁻ a : ℝ, ∫⁻ x in regular g ∩ level f a, h x ∂σ) =
      ∫⁻ x in regular g, h x * ENNReal.ofReal (g x) ∂μ := by
  by_cases hr : (regular g).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hr]
    simp
  obtain ⟨U, hU, ho, hc⟩ := D.countable_charts hr
  let s := disjointed U
  have hs : ∀ n, MeasurableSet (s n) :=
    MeasurableSet.disjointed (fun i ↦ (ho i).measurableSet)
  have hdis : Pairwise (Function.onFun Disjoint s) := disjoint_disjointed U
  have hall : (⋃ n, s n) = regular g := iUnion_disjointed.trans hU
  let F := fun n (a : ℝ) ↦ ∫⁻ x in s n ∩ level f a, h x ∂σ
  have hp (n : ℕ) : Measurable (F n) ∧
      (∫⁻ a : ℝ, F n a) = ∫⁻ x in s n, h x * ENNReal.ofReal (g x) ∂μ :=
    (Classical.choice (hc n)).on_piece D.g_meas hh (hs n) (disjointed_subset U n)
  have hslices : (fun a : ℝ ↦ ∫⁻ x in regular g ∩ level f a, h x ∂σ) =
      fun a ↦ ∑' n, F n a := by
    funext a
    rw [← hall, Set.iUnion_inter]
    exact lintegral_iUnion (fun n ↦ (hs n).inter (measurable_level D.f_meas a))
      (fun _ _ hne ↦ (hdis hne).mono Set.inter_subset_left Set.inter_subset_left) _
  rw [hslices, lintegral_tsum (fun n ↦ (hp n).1.aemeasurable)]
  refine ⟨Measurable.tsum (fun n ↦ (hp n).1), ?_⟩
  rw [← hall, lintegral_iUnion hs hdis]
  exact tsum_congr (fun n ↦ (hp n).2)


/-- 非负可测权的全局共面积公式。临界点上的梯度给出因子零，临界值上的
水平积分可以任意重定。两边允许同时为无穷大。 -/
theorem coarea (hh : Measurable h) :
    AEMeasurable (fun a : ℝ ↦ ∫⁻ x in level f a, h x ∂σ) volume ∧
    (∫⁻ a : ℝ, ∫⁻ x in level f a, h x ∂σ) =
      ∫⁻ x, h x * ENNReal.ofReal (g x) ∂μ := by
  obtain ⟨hm, hi⟩ := D.regular_lintegral hh
  have hlate : (fun a : ℝ ↦ ∫⁻ x in regular g ∩ level f a, h x ∂σ) =ᵐ[volume]
      fun a ↦ ∫⁻ x in level f a, h x ∂σ := by
    filter_upwards [D.regular_ae] with a ha
    rw [ha]
  refine ⟨hm.aemeasurable.congr hlate, ?_⟩
  rw [← lintegral_congr_ae hlate, hi]
  have hmreg : MeasurableSet (regular g) :=
    (D.g_meas (measurableSet_singleton 0)).compl
  rw [← lintegral_indicator hmreg]
  apply lintegral_congr
  intro x
  by_cases hx : g x = 0 <;> simp [regular, hx]

variable {w : X → ℝ} {E : Set X}

/-- 对任意可测 E 取权为 w·1_E，直接计算带权弧长测度的切片。 -/
theorem weighted_lintegral (hw : Measurable w) (hE : MeasurableSet E) :
    let ν := σ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    AEMeasurable (fun a : ℝ ↦ ν {x | f x = a ∧ x ∈ E}) volume ∧
    (∫⁻ a : ℝ, ν {x | f x = a ∧ x ∈ E}) =
      ∫⁻ x, ENNReal.ofReal (E.indicator (fun z ↦ w z * g z) x) ∂μ := by
  let W : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
  have hW : Measurable W := hw.ennreal_ofReal
  have he (a : ℝ) : (σ.withDensity W) {x | f x = a ∧ x ∈ E} =
      ∫⁻ x in level f a, E.indicator W x ∂σ := by
    change (σ.withDensity W) (level f a ∩ E) = _
    rw [withDensity_apply W ((measurable_level D.f_meas a).inter hE),
      lintegral_indicator hE, Measure.restrict_restrict hE, Set.inter_comm]
  dsimp only
  rw [funext he]
  obtain ⟨hm, hi⟩ := D.coarea (hW.indicator hE)
  refine ⟨hm, hi.trans ?_⟩
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.ofReal_mul' (D.nonneg x)]
  · simp [hx]


/-- 从扩展非负积分转为树和小球估计中使用的实数积分。
先得到水平质量几乎处处有限，再取 toReal，避免把无穷大误当作零。 -/
theorem weighted (hw : Measurable w) (h₀ : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hint : Integrable (fun x ↦ w x * g x) μ) (hE : MeasurableSet E) :
    let ν := σ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    (∀ᵐ a : ℝ, ν {x | f x = a ∧ x ∈ E} < ⊤) ∧
    Integrable (fun a : ℝ ↦ ν.real {x | f x = a ∧ x ∈ E}) volume ∧
    (∫ a : ℝ, ν.real {x | f x = a ∧ x ∈ E}) =
      ∫ x, E.indicator (fun z ↦ w z * g z) x ∂μ := by
  let H := E.indicator (fun z ↦ w z * g z)
  have hnn : 0 ≤ᵐ[μ] H := by
    filter_upwards [h₀] with x hx
    change 0 ≤ E.indicator _ x
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      exact mul_nonneg hx (D.nonneg x)
    · rw [Set.indicator_of_notMem h]
  have hH : Integrable H μ := hint.indicator hE
  have he := ofReal_integral_eq_lintegral_ofReal hH hnn
  obtain ⟨hm, hi⟩ := D.weighted_lintegral hw hE
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hi.trans he.symm).le
  have hae := ae_lt_top' hm hfin
  refine ⟨hae, integrable_toReal_of_lintegral_ne_top hm hfin, ?_⟩
  exact (integral_toReal hm hae).trans ((congrArg ENNReal.toReal hi).trans
    (integral_eq_lintegral_of_nonneg_ae hnn hH.aestronglyMeasurable).symm)

/-- 梯度有界时只需权重面积可积。 -/
theorem bounded {K : ℝ} (hw : Measurable w) (h₀ : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hint : Integrable w μ) (hg : ∀ᵐ x ∂μ, g x ≤ K) (hE : MeasurableSet E) :
    let ν := σ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    (∀ᵐ a : ℝ, ν {x | f x = a ∧ x ∈ E} < ⊤) ∧
    Integrable (fun a : ℝ ↦ ν.real {x | f x = a ∧ x ∈ E}) volume ∧
    (∫ a : ℝ, ν.real {x | f x = a ∧ x ∈ E}) =
      ∫ x, E.indicator (fun z ↦ w z * g z) x ∂μ := by
  apply D.weighted hw h₀ _ hE
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ K := by
    filter_upwards [hg] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (D.nonneg x)]
  simpa only [mul_comm] using hint.bdd_mul D.g_meas.aestronglyMeasurable hb

end Atlas

end BKP.Coarea
