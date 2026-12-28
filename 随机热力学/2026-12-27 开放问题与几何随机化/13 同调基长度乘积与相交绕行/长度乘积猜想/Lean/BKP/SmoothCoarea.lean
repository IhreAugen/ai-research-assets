module

public import BKP.CoareaSmooth
public import BKP.SardTree
public import BKP.RegularBall
public import BKP.IntersectionFlat

/-!
# 光滑黎曼曲面上的标量共面积公式

面积固定为主定理中的 areaMeasure。对任意光滑实函数从微分范数得到梯度
模长，Sard 定理消去临界值条件。单函数的公式随后同时用于球与分区树。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter Manifold Bundle unitInterval
open scoped ENNReal Topology NNReal ContDiff Bundle

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]

namespace Coarea
variable {f : M → ℝ}

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
theorem Atlas.smooth (hf : ContMDiff J L₁ ∞ f) :
    Atlas (areaMeasure M) μH[1] f (slope f) := by
  rw [areaMeasure, ← area_measure]
  refine Atlas.of_C1_sard (hf.of_le (by simp)) (Sard.scalar_zero hf ?_)
  intro x hx
  unfold slope at hx
  exact (mfderiv J L₁ f x).opNorm_zero_iff.mp hx

theorem smooth_weighted (hf : ContMDiff J L₁ ∞ f) {w : M → ℝ} (hw : Measurable w)
    (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hi : Integrable (fun x => w x * slope f x) (areaMeasure M))
    {U : Set M} (hu : MeasurableSet U) :
    let ν := (μH[1] : Measure M).withDensity (fun x => ENNReal.ofReal (w x))
    (∀ᵐ a : ℝ, ν {x | f x = a ∧ x ∈ U} < ⊤) ∧
    Integrable (fun a : ℝ => ν.real {x | f x = a ∧ x ∈ U}) volume ∧
    (∫ a : ℝ, ν.real {x | f x = a ∧ x ∈ U}) =
      ∫ x, U.indicator (fun z => w z * slope f z) x ∂areaMeasure M :=
  (Atlas.smooth hf).weighted hw hn hi hu

end Coarea
namespace Coarea
variable {m : ℕ} {f : Fin m → M → ℝ}
theorem weighted_levels (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    {w : M → ℝ} (hw : Measurable w) (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hi : Integrable w (areaMeasure M)) {K : ℝ}
    (hb : ∀ᵐ x ∂areaMeasure M, ∀ i, slope (f i) x ≤ K) (i : Fin m) :
    ∀ᵐ t : ℝ, (μH[1] : Measure M).withDensity (fun x => ENNReal.ofReal (w x))
      {x | f i x = t} < ⊤ := by
  have h := ((Atlas.smooth (hf i)).bounded hw hn hi (hb.mono fun _ hx => hx i)
    MeasurableSet.univ).1
  simpa using h

/-- 固定有限禁点集 F，所有标号、所有尺度共用这一个零测例外集族。 -/
def smooth_critical [CompactSpace M] (F : Finset M) (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    {w : M → ℝ} (hw : Measurable w) (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hi : Integrable w (areaMeasure M)) {K : ℝ}
    (hb : ∀ᵐ x ∂areaMeasure M, ∀ i, slope (f i) x ≤ K) :
    Tree.CriticalValues ((μH[1] : Measure M).withDensity (fun x => ENNReal.ofReal (w x))) f :=
  Sard.tree_exclusions F _ hf (weighted_levels hf hw hn hi hb)

end Coarea

namespace Ball
variable [CompactSpace M]
variable {γ : ClosedGeodesic M} {c : I} {ε : ℝ} {f : M → ℝ}

/-- 黎曼曲面上的切片。输入没有临界值、面积等式、交点或周长估计。 -/
def slices_of_smooth (hloc : Intersection.LocallyFlat (range γ.path))
    (hh : ∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t)
    (hf : ContMDiff J L₁ ∞ f)
    (hd : ∀ u ∈ Icc (0:ℝ) 2, DifferentiableAt ℝ (trace γ f) u)
    (ha : ∀ y, |f y - dist (γ.path c) y| < ε)
    (hg : ∀ᵐ x ∂areaMeasure M, Coarea.slope f x ≤ 1 + ε)
    (hc : ∀ t, (∀ x, f x = t → Coarea.slope f x ≠ 0) → Nonempty (LevelCurves f t)) :
    let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
    Slices (areaMeasure M) γ c ε := by
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  let A : Approximation γ c ε :=
    ⟨f,Coarea.slope f,hf.continuous,hd,Coarea.Atlas.smooth hf,ha,hg,hc⟩
  exact A.slices (hloc.sides (isCompact_range γ.path.continuous).isClosed)
    (Intersection.simple_of_halves γ hh)

end Ball

namespace Coarea
open BKP.Tree

variable {m : ℕ} {f : Fin m → M → ℝ}

/-- 把一般位置写成移动边界证明能直接使用的形式。 -/
structure InPosition (F : Finset M) (f : Fin m → M → ℝ)
    (R c : ℝ) (s : Fin m → ℝ) (t : ℝ) : Prop where
  single : ∀ i j x, moved f c s i x = t * radius R j →
      mfderiv J L₁ (f i) x ≠ 0 ∧ x ∉ F
  pair : ∀ (e : Fin 2 ↪ Fin m) (j : Fin 2 → ℕ) x,
    (∀ i, moved f c s (e i) x = t * radius R (j i)) → Sard.PairAt (Sard.joint f e) x
  triple : ∀ (e : Fin 3 ↪ Fin m) (j : Fin 3 → ℕ) x,
    ¬ ∀ i, moved f c s (e i) x = t * radius R (j i)

variable [CompactSpace M]

theorem smooth_in_position (F : Finset M) (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    {w : M → ℝ} (hw : Measurable w) (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hi : Integrable w (areaMeasure M)) {K : ℝ}
    (hb : ∀ᵐ x ∂areaMeasure M, ∀ i, slope (f i) x ≤ K)
    {R c t : ℝ} {s : Fin m → ℝ} (hg : (smooth_critical F hf hw hn hi hb).Generic R c s t) :
    InPosition F f R c s t := by
  let ν := (μH[1] : Measure M).withDensity (fun x => ENNReal.ofReal (w x))
  constructor
  · intro i j x hx
    have hh := Sard.one_good F ν (f := f) (i := i) (y := t * radius R j - c * s i)
      (hg 1 (oneLabel i) (fun _ => j))
    have he : f i x = t * radius R j - c * s i := eq_sub_iff_add_eq.mpr hx
    exact ⟨hh.1 x he, fun h => hh.2.1 x h he⟩
  · intro e j x hx
    exact Sard.pair_good F ν (f := f) e _ (hg 2 e j) x
      (funext fun i => eq_sub_iff_add_eq.mpr (hx i))
  · intro e j x hx
    exact Sard.triple_good F ν (f := f) e _ (hg 3 e j) x
      (funext fun i => eq_sub_iff_add_eq.mpr (hx i))

/-- 接到原分区树。此处的几何输入只要求在真正的横截位置给出移动弧公式。 -/
def local_of_smooth (F : Finset M) {p : Fin m → M} {w : M → ℝ} {R : ℝ} {N : ℕ}
    (hw : Measurable w) (hn : ∀ᵐ x ∂areaMeasure M, 0 ≤ w x)
    (hi : Integrable w (areaMeasure M)) (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (ha : ∀ i x, |f i x - dist (p i) x| < radius R N / 100)
    (hb : ∀ᵐ x ∂areaMeasure M, ∀ i, slope (f i) x ≤ 3 / 2)
    (hm : ∀ s : Fin m → ℝ, (∀ i, s i ∈ Icc (1 : ℝ) 2) →
      ∀ t ∈ Icc (1 : ℝ) 2, InPosition F f R (radius R N / 50) s t →
      ∀ (perm : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ), j ≤ N →
      ∀ i, Nonempty (MovingArcs (fun δ =>
        ((μH[1] : Measure M).withDensity (fun x => ENNReal.ofReal (w x))).real (frontier
          (region (moved f (radius R N / 50) s) perm R t a j i δ))))) :
    LocalApproximation (areaMeasure M) μH[1] p w R N where
  f := f
  g := fun i => slope (f i)
  cont i := (hf i).continuous
  accuracy := ha
  atlas i := Atlas.smooth (hf i)
  bound := hb
  critical := smooth_critical F hf hw hn hi hb
  arcMotion s hs t ht h := hm s hs t ht (smooth_in_position F hf hw hn hi hb h)

end Coarea

end BKP
