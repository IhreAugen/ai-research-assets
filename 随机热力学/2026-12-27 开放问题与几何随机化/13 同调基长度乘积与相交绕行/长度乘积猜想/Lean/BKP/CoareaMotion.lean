module

public import BKP.Tree
public import BKP.Coarea

/-!
# 移动边界的弧长密度

每张图用同一条实直线作切片参数。将从属单位分解的系数
及单元的截取指示函数直接乘进各片的弧长密度，再把密度逐点相加。
各片共用同一积分变量，不必人为平移参数区间。把所有指示函数计入密度后，
传给树模块的额外测试列表为空，几乎处处收敛在各片上分别验证。
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace BKP.Coarea.Motion

/-- P 是真实的非负扩展弧长，先分片证明有限与极限，再转为实数积分。 -/
structure Arcs (P : ℝ → ℝ≥0∞) where
  jac : ℝ → ℝ → ℝ
  nonneg : ∀ δ z, 0 ≤ jac δ z
  measurable : ∀ δ, Measurable (jac δ)
  major : ℝ → ℝ
  integrable : Integrable major volume
  bound : ∀ δ z, jac δ z ≤ major z
  limit : ∀ᵐ z ∂volume, Tendsto (fun δ ↦ jac δ z) (𝓝[>] 0) (𝓝 (jac 0 z))
  formula : ∀ᶠ δ in 𝓝 0, P δ = ∫⁻ z, ENNReal.ofReal (jac δ z)

namespace Arcs

variable {P Q : ℝ → ℝ≥0∞} (A : Arcs P) (B : Arcs Q)

def zero : Arcs (fun _ ↦ 0) where
  jac _ _ := 0
  nonneg _ _ := le_rfl
  measurable _ := measurable_const
  major _ := 0
  integrable := integrable_zero _ _ _
  bound _ _ := le_rfl
  limit := Eventually.of_forall (fun _ ↦ tendsto_const_nhds)
  formula := Eventually.of_forall (fun _ ↦ by simp)

def add : Arcs (fun δ ↦ P δ + Q δ) where
  jac δ z := A.jac δ z + B.jac δ z
  nonneg δ z := add_nonneg (A.nonneg δ z) (B.nonneg δ z)
  measurable δ := (A.measurable δ).add (B.measurable δ)
  major z := A.major z + B.major z
  integrable := A.integrable.add B.integrable
  bound δ z := add_le_add (A.bound δ z) (B.bound δ z)
  limit := by
    filter_upwards [A.limit, B.limit] with z ha hb
    exact ha.add hb
  formula := by
    filter_upwards [A.formula, B.formula] with δ ha hb
    simp_rw [ENNReal.ofReal_add (A.nonneg δ _) (B.nonneg δ _)]
    rw [lintegral_add_left (A.measurable δ).ennreal_ofReal, ha, hb]

def congr (h : Q =ᶠ[𝓝 0] P) : Arcs Q where
  jac := A.jac
  nonneg := A.nonneg
  measurable := A.measurable
  major := A.major
  integrable := A.integrable
  bound := A.bound
  limit := A.limit
  formula := by
    filter_upwards [h,A.formula] with δ hδ he
    exact hδ.trans he

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ≥0∞}
    (h : ∀ i, Nonempty (Arcs (F i))) : Nonempty (Arcs (fun δ ↦ ∑ i, F i δ)) := by
  classical
  suffices hs : ∀ S : Finset ι, Nonempty (Arcs (fun δ ↦ ∑ i ∈ S, F i δ)) from hs _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Nonempty.intro zero
  | @insert i s hi ih =>
    obtain ⟨A⟩ := h i
    obtain ⟨B⟩ := ih
    simpa only [Finset.sum_insert hi] using Nonempty.intro (A.add B)

theorem jac_integrable (δ : ℝ) : Integrable (A.jac δ) volume := by
  apply A.integrable.mono' (A.measurable δ).aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (A.nonneg δ z)]
    exact A.bound δ z

/-- 树接口直接积分实弧长密度。这里没有再把总周长作为被积函数。 -/
def moving : Tree.MovingArcs (fun δ ↦ (P δ).toReal) where
  n := 0
  jac := A.jac
  test i := Fin.elim0 i
  majorant := A.major
  int_majorant := A.integrable
  jac_meas := Eventually.of_forall A.measurable
  test_meas := Eventually.of_forall (fun _ i ↦ Fin.elim0 i)
  jac_bound := Eventually.of_forall fun δ ↦ Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (A.nonneg δ z)]
    exact A.bound δ z
  jac_lim := A.limit
  test_lim := Eventually.of_forall (fun _ i ↦ Fin.elim0 i)
  crossings i := Fin.elim0 i
  formula := by
    filter_upwards [A.formula] with δ he
    rw [he, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (A.nonneg δ)) (A.measurable δ).aestronglyMeasurable]
    simp

end Arcs

/-- 对一条移动水平线上被选中的部分 E 建模。
只要在初始水平除可数个交点外，沿着移动水平线的指示函数局部恒定。
这比要求在整个曲面上指示函数连续要弱。 -/
structure Clip {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (f : M → ℝ) (a : ℝ → ℝ) (E : ℝ → Set M) : Prop where
  value : ContinuousAt a 0
  measurable : ∀ δ, MeasurableSet (E δ)
  onLevel : ∀ δ, E δ ⊆ level f (a δ)
  stable : ∃ N : Set M, N.Countable ∧
    ∀ x ∈ level f (a 0), x ∉ N →
      ∀ᶠ p : ℝ × M in 𝓝 (0,x), f p.2 = a p.1 → (p.2 ∈ E p.1 ↔ x ∈ E 0)

end BKP.Coarea.Motion
