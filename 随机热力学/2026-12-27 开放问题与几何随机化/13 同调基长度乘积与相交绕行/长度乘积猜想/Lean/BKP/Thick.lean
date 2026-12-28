module

public import BKP.Ball
public import BKP.AreaPositive
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# 无短缝的情形

面积为 b 且同调收缩长度至少为一时，正文引理 9 已经足够。
本文件把它的输出直接改写为主目标所需的同一组闭测地线及其长度乘积。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter unitInterval Singular Module Manifold Bundle
open scoped ENNReal Topology Bundle ContDiff NNReal
variable {X : Type*} [MetricSpace X]

/-- 与 Target.surfaceArea 相同的规范，定义为一个测度，因而可以用于球与切片。 -/
def areaMeasure (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measure X := ENNReal.ofReal (Real.pi / 4) • (μH[2] : Measure X)

section Area

variable [m : MeasurableSpace X] [BorelSpace X]

theorem areaMeasure_real (E : Set X) :
    (areaMeasure X).real E = (Real.pi/4) * (μH[2] E).toReal := by
  rw [measureReal_def, areaMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem areaMeasure_univ : (areaMeasure X).real univ = surfaceArea X := by
  rw [areaMeasure_real]
  have hm : m = borel X := BorelSpace.measurable_eq
  subst m
  rfl

variable [CompactSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
    (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

theorem areaMeasure_finite : IsFiniteMeasure (areaMeasure X) := by
  constructor
  rw [areaMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top finite_area

end Area

section Sum

/-- 本文引理 9 的长度和结论给出一组同调类极小代表，并保留长度和。 -/
theorem LoopBasisWithin.geodesics [CompactSpace X] [ChartedSpace Plane X]
    (hi : Intrinsic X) {q : ℕ} {T : ℝ} (hT : 0 ≤ T) (h : LoopBasisWithin X q T) :
    ∃ (B : Basis (Fin q) F₂ (H1 F₂ X)) (γ : Fin q → ClosedGeodesic X),
      (∀ i, B i = loopClass F₂ (γ i).path) ∧ (∑ i, (γ i).len) ≤ T := by
  obtain ⟨x,p,B,hB,hp⟩ := h
  have hlen (i : Fin q) : (p i).length ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun j => (p j).length)
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans hp)
  obtain ⟨γ,hγ,_,hs⟩ := shorten_basis hi (local_null_length F₂) p hlen B hB
  refine ⟨B, γ, hγ, (Finset.sum_le_sum (fun i _ => hs i)).trans ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rwa [ENNReal.toReal_ofReal hT, ENNReal.toReal_sum (fun i _ => hlen i)] at hreal

theorem bound_from_sum {q : ℕ} (hq : 0 < q) {C : ℝ} (g : Fin q → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hsum : ∑ i, g i ≤ C * q) :
    (∏ i, g i) ^ ((q : ℝ)⁻¹) ≤ C := by
  have hq' : 0 < (q:ℝ) := by positivity
  have count : ∑ _i : Fin q, (1 : ℝ) = q := by simp
  apply le_trans _ ((div_le_iff₀ hq').mpr hsum)
  simpa only [Real.rpow_one, one_mul, count] using
    (Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) g (fun _ _ => zero_le_one)
      (by rw [count]; exact hq') (fun i _ => hg i))
end Sum

section Thick
variable [CompactSpace X] [ChartedSpace Plane X]
variable [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- 无短缝时，归一化的厚核总长界使主命题中的 64 可以换成 33。 -/
theorem thick_from_slices [IsFiniteMeasure (areaMeasure X)]
    (hi : Intrinsic X) (hs : UnitSystole X) (hq : 0 < modTwoRank X)
    (ha : surfaceArea X = (modTwoRank X : ℝ))
    (slice : ∀ γ : ClosedGeodesic X, loopClass F₂ γ.path ≠ 0 →
      (∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) →
      ∀ c : I, Ball.Sliceable (areaMeasure X) γ c) :
    HasShortBasis F₂ X (modTwoRank X) (33 * L (modTwoRank X)) := by
  have h := Ball.core_from_slices hi hs hq slice
  rw [areaMeasure_univ, ha] at h
  have hl := L_pos hq
  have hq' : (modTwoRank X : ℝ) ≠ 0 := by positivity
  obtain ⟨B, γ, hγ, hlen⟩ := h.geodesics hi (by positivity)
  refine ⟨γ, ⟨B,hγ⟩, ?_⟩
  rw [ha, div_self hq', Real.sqrt_one, mul_one]
  apply bound_from_sum hq (fun i => (γ i).len) (fun i => (γ i).len_pos.le)
  exact hlen.trans_eq (by ring)

end Thick

section BallBound

variable [CompactSpace X] [ChartedSpace Plane X] [Nonempty X]
variable [MeasurableSpace X] [BorelSpace X]

/-- 允许任意小球面积下界 1/d。给测度乘 d/32 后，原稿的打包、选边和圈基
步骤原样适用。度量、闭路和同调类始终未变。 -/
theorem thick_from_balls (μ : Measure X) [IsFiniteMeasure μ]
    (hi : Intrinsic X) (hs : UnitSystole X) (hq : 0 < modTwoRank X)
    {d : ℝ} (hd : 0 < d)
    (hball : ∀ x : X, 1/d ≤ μ.real (ball x (1/8))) :
    LoopBasisWithin X (modTwoRank X)
      ((d * μ.real univ + modTwoRank X) * L (modTwoRank X)) := by
  let ν : Measure X := ENNReal.ofReal (d/32) • μ
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have he (E : Set X) : ν.real E = d/32 * μ.real E := by
    unfold ν
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  obtain ⟨B,γ,hγ,_,_⟩ := shortest_sum_basis hi (local_null_ball F₂)
  have hb (x : X) : 1/32 ≤ ν.real (ball x (1/8)) := by
    rw [he]
    have h := (div_le_iff₀ hd).mp (hball x)
    linarith
  have h := core_from_balls ν hi hs hq (fun i => (γ i).base) (fun i => (γ i).path)
    (fun i => (γ i).rectifiable) B (fun i => (hγ i).symm) (fun _ _ => hb _)
  rwa [he, show 32 * (d / 32 * μ.real univ) = d * μ.real univ by ring] at h

end BallBound

end BKP
