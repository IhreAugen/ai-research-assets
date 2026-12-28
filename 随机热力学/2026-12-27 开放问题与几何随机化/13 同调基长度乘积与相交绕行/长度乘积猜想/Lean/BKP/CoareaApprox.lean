module

public import BKP.CoareaApproxSlope
public import BKP.Tree

/-!
# 原稿引理 5。紧黎曼曲面上从上方光滑逼近

函数误差在 ε/4 与 3ε/4 之间，因此两侧均有正的一致余量。
微分范数上界逐点成立，且同一个常数适用于曲面距离的全局 Lipschitz 估计。
结尾分别给出树构造的全部中心和小球估计的单个中心所需的数据。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology NNReal
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Smoothing

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

/-- 两个误差参数独立。保留具体统一余量，便于之后实施水平值扰动。 -/
structure Above (u f : M → ℝ) (ε η : ℝ) : Prop where
  smooth : ContMDiff J L₁ ∞ f
  margin : ∀ x, u x + ε/4 ≤ f x ∧ f x ≤ u x + 3*ε/4
  grad : ∀ x, slope f x ≤ 1 + η
  lip : LipschitzWith (1 + η).toNNReal f

namespace Above

variable {u f : M → ℝ} {ε η : ℝ} (h : Above u f ε η)

include h

theorem strict (hε : 0 < ε) (x : M) : u x < f x ∧ f x < u x + ε := by
  obtain ⟨hl,hu⟩ := h.margin x
  constructor <;> linarith

theorem near (hε : 0 < ε) (x : M) : |f x - u x| < ε := by
  obtain ⟨hl,hu⟩ := h.strict hε x
  rw [abs_of_pos (sub_pos.mpr hl)]
  linarith

theorem grad_ae [MeasurableSpace M] (μ : Measure M) : ∀ᵐ x ∂μ, slope f x ≤ 1 + η :=
  Eventually.of_forall h.grad

end Above

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M]

/-- 引理 5 对任意 1-Lipschitz 函数成立。 -/
theorem smooth_above {u : M → ℝ} (hu : LipschitzWith 1 u)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ f : M → ℝ, Above u f ε η := by
  let r : ℝ≥0 := ⟨Real.sqrt (1 + η/4), Real.sqrt_nonneg _⟩
  have hr : 1 < r := by
    have ht : (1 : ℝ) < (r : ℝ) := by
      rw [show (r : ℝ) = Real.sqrt (1 + η/4) from rfl, Real.lt_sqrt (by norm_num)]
      linarith
    exact_mod_cast ht
  have he : (r : ℝ)^2 = 1 + η/4 := Real.sq_sqrt (by positivity)
  obtain ⟨g,hg,hv,hb⟩ := smooth_local_bound hu hr
    (by positivity : 0 < ε/4) (by positivity : 0 < η/4)
  let f := fun x ↦ g x + ε/2
  have hf : ContMDiff J L₁ ∞ f := hg.add contMDiff_const
  have hs : ContMDiff J L₁ 1 f := hf.of_le (by simp)
  have hL : LocalBound f (1 + η) := (hb.add_const (ε/2)).mono (by linarith)
  have hk : ∀ x, slope f x ≤ 1 + η := slope_bound hs hL (by positivity)
  refine ⟨f,hf,?_,hk,global_lipschitz hs (Real.toNNReal_pos.mpr (by positivity)) ?_⟩
  · intro x
    have ⟨h₁,h₂⟩ := abs_le.mp (hv x)
    unfold f
    constructor <;> linarith
  · intro x
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hk x

theorem smooth_distance (p : M) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ f : M → ℝ, Above (dist p) f ε η :=
  smooth_above (LipschitzWith.dist_right p) hε hη

/-- 小球用同一个 ε 兼顾数值偏差与梯度开销，中心可以是闭路上的任意点。 -/
theorem ball_distance [MeasurableSpace M] (μ : Measure M) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → ℝ, ContMDiff J L₁ ∞ f ∧ (∀ y, |f y - dist p y| < ε) ∧
      (∀ᵐ x ∂μ, slope f x ≤ 1 + ε) ∧ Above (dist p) f ε ε := by
  obtain ⟨f,hf⟩ := smooth_distance p hε hε
  exact ⟨f,hf.smooth,hf.near hε,hf.grad_ae μ,hf⟩

/-- 树用最细一级半径的百分之一作误差预算，梯度为 3/2。
同一批函数适用于所有排列、所有层及其共有的平移参数。 -/
theorem tree_distances [MeasurableSpace M] (μ : Measure M) {m : ℕ} (p : Fin m → M)
    {R : ℝ} (j : ℕ) (hR : 0 < R) :
    ∃ f : Fin m → M → ℝ, (∀ i, ContMDiff J L₁ ∞ (f i)) ∧
      (∀ i x, |f i x - dist (p i) x| < Tree.radius R j / 100) ∧
      (∀ᵐ x ∂μ, ∀ i, slope (f i) x ≤ 3 / 2) ∧
      ∀ i, Above (dist (p i)) (f i) (Tree.radius R j / 100) (1 / 2) := by
  have hε : 0 < Tree.radius R j / 100 := div_pos (Tree.radius_pos hR j) (by norm_num)
  choose f hf using fun i ↦ smooth_distance (p i) hε (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨f,fun i ↦ (hf i).smooth,fun i ↦ (hf i).near hε,?_,hf⟩
  apply Eventually.of_forall
  intro x i
  exact ((hf i).grad x).trans_eq (by norm_num)

end BKP.Coarea.Smoothing
