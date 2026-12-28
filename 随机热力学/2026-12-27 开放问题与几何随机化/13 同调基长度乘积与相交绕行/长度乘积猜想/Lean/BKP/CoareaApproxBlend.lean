module

public import BKP.CoareaApproxLocal
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# 有限光滑单位分解与误差

在每个点 x，先把每张图上的近似函数减去同一个常数 u(x)，
再取邻点 y 和 x 的差。因各权重之和恒为一，最终函数的差不变。
图内近似函数的变化给出主项，权重变化只乘以逼近误差。
这一过程没有对原本可能不可微的 u 求导。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Smoothing

variable {M : Type*} [MetricSpace M]

/-- 固定每个基点后，在一个可依赖基点的邻域中控制差商。 -/
def LocalBound (f : M → ℝ) (K : ℝ) : Prop :=
  ∀ x : M, ∀ᶠ y in 𝓝 x, |f y - f x| ≤ K * dist y x

theorem LocalBound.add_const {f : M → ℝ} {K : ℝ} (h : LocalBound f K) (c : ℝ) :
    LocalBound (fun x ↦ f x + c) K := by
  intro x
  filter_upwards [h x] with y hy
  simpa using hy

theorem LocalBound.mono {f : M → ℝ} {K L : ℝ} (h : LocalBound f K) (hle : K ≤ L) :
    LocalBound f L := by
  intro x
  filter_upwards [h x] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

section Blend

variable {ι : Type*} [Fintype ι] {K : ℝ≥0} {δ : ℝ}
  {u : M → ℝ} {w g : ι → M → ℝ} {U : ι → Set M} {L : ι → ℝ≥0}

def blend (w g : ι → M → ℝ) (x : M) : ℝ := ∑ i, w i x * g i x

omit [MetricSpace M] in
theorem center (hw : ∀ x, ∑ i, w i x = 1) (g : ι → M → ℝ) (x : M) (c : ℝ) :
    blend w g x - c = ∑ i, w i x * (g i x - c) := by
  simp only [blend, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

theorem approx_value (hw : ∀ x, ∑ i, w i x = 1) (hn : ∀ i x, 0 ≤ w i x)
    (hs : ∀ i, tsupport (w i) ⊆ U i)
    (ha : ∀ i, ∀ x ∈ U i, |g i x - u x| ≤ δ) (x : M) :
    |blend w g x - u x| ≤ δ := by
  rw [center hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i x * δ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : w i x = 0
      · simp [hi]
      rw [abs_mul, abs_of_nonneg (hn i x)]
      exact mul_le_mul_of_nonneg_left (ha i _ (hs i (subset_closure hi))) (hn i x)
    _ = δ := by rw [← Finset.sum_mul, hw, one_mul]

omit [Fintype ι] in
theorem term_bound (hδ : 0 ≤ δ) (hn : ∀ i x, 0 ≤ w i x)
    (ho : ∀ i, IsOpen (U i)) (hs : ∀ i, tsupport (w i) ⊆ U i)
    (hl : ∀ i, LipschitzWith (L i) (w i))
    (hk : ∀ i, LipschitzOnWith K (g i) (U i))
    (ha : ∀ i, ∀ x ∈ U i, |g i x - u x| ≤ δ)
    (x : M) (i : ι) : ∀ᶠ y in 𝓝 x,
      |w i y * (g i y - u x) - w i x * (g i x - u x)| ≤
      (w i y * (K : ℝ) + (L i : ℝ) * δ) * dist y x := by
  by_cases hx : x ∈ tsupport (w i)
  · have hx' := hs i hx
    filter_upwards [(ho i).mem_nhds hx'] with y hy
    have hv := (hk i).dist_le_mul y hy x hx'
    have hd := (hl i).dist_le_mul y x
    rw [Real.dist_eq] at hv hd
    rw [show w i y * (g i y - u x) - w i x * (g i x - u x) =
      w i y * (g i y - g i x) + (w i y - w i x) * (g i x - u x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hn i y)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hv (hn i y))
      (mul_le_mul hd (ha i x hx') (abs_nonneg _) (by positivity)))
    exact le_of_eq (by ring)
  · have htx : w i x = 0 := not_not.mp (fun h ↦ hx (subset_closure h))
    filter_upwards [(isClosed_tsupport (w i)).isOpen_compl.mem_nhds hx] with y hy
    have hty : w i y = 0 := not_not.mp (fun h ↦ hy (subset_closure h))
    simp only [htx, hty, zero_mul, sub_zero, abs_zero, zero_add]
    positivity

/-- 上界中只有第二项依赖 D，δ 可在单位分解固定以后再选择。 -/
theorem approx_bound (hδ : 0 ≤ δ) (hw : ∀ x, ∑ i, w i x = 1)
    (hn : ∀ i x, 0 ≤ w i x)
    (ho : ∀ i, IsOpen (U i)) (hs : ∀ i, tsupport (w i) ⊆ U i)
    (hl : ∀ i, LipschitzWith (L i) (w i))
    (hk : ∀ i, LipschitzOnWith K (g i) (U i))
    (ha : ∀ i, ∀ x ∈ U i, |g i x - u x| ≤ δ) :
    LocalBound (blend w g) ((K : ℝ) + (∑ i, (L i : ℝ)) * δ) := by
  intro x
  filter_upwards [eventually_all.mpr (term_bound hδ hn ho hs hl hk ha x)] with y hy
  rw [show blend w g y - blend w g x =
    (blend w g y - u x) - (blend w g x - u x) by ring,
    center hw, center hw g x, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ hy i)).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hw, one_mul]

end Blend

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M]

/-- 固定有限张图和从属单位分解。误差预算之外只付出可任意减小的增量。 -/
theorem glue {ι : Type*} [Fintype ι] {U : ι → Set M} {K : ℝ≥0} {u : M → ℝ}
    (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i)
    (ha : ∀ i, CanApproximate u K (U i)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ g : M → ℝ, ContMDiff J L₁ ∞ g ∧ (∀ x, |g x - u x| ≤ ε) ∧
      LocalBound g ((K : ℝ) + η) := by
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ U ho hc
  let w := fun i : ι ↦ ⇑(χ i)
  have hw : ∀ x, ∑ i, w i x = 1 := by
    intro x
    simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
  choose L hL using fun i ↦ finite_lipschitz (χ i).contMDiff
  let D := ∑ i, (L i : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  let δ := min ε (η/(D+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hDδ : D*δ ≤ η := by
    have he : (D+1) * δ ≤ η :=
      (le_div_iff₀' (by positivity : 0 < D+1)).mp (min_le_right _ _)
    linarith
  choose g hg hk hv using fun i ↦ ha i δ hδ
  have hs : ContMDiff J L₁ ∞ (blend w g) := by
    have hh := hχ.contMDiff_finsum_smul ho hg
    simp only [finsum_eq_sum_of_fintype, smul_eq_mul] at hh
    exact hh
  exact ⟨_,hs,fun x ↦ (approx_value (w := w) hw χ.nonneg hχ hv x).trans (min_le_left _ _),
    (approx_bound (w := w) hδ.le hw χ.nonneg ho hχ hL hk hv).mono (by
      exact add_le_add le_rfl hDδ)⟩

theorem smooth_local_bound {u : M → ℝ} (hu : LipschitzWith 1 u)
    {r : ℝ≥0} (hr : 1 < r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ g : M → ℝ, ContMDiff J L₁ ∞ g ∧ (∀ x, |g x - u x| ≤ ε) ∧
      LocalBound g ((r : ℝ)^2 + η) := by
  choose U ho hx ha using local_smooth hu hr
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have hc : univ ⊆ ⋃ i : s, U i := by simpa only [Set.iUnion_subtype] using hs
  simpa only [NNReal.coe_mul, pow_two] using glue (fun i : s ↦ ho i) hc
    (fun i ↦ ha i) hε hη

end BKP.Coarea.Smoothing
