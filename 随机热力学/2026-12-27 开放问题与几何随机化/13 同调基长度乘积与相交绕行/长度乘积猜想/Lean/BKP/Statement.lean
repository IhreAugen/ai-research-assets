module
public import BKP.DensitySurface
public import BKP.SingleSignSurface
public import BKP.SimplexMathlib

/-!
# 在原曲面上按 Mathlib 奇异同调、黎曼距离及坐标积分表述的主命题

入口 `product` 和 `pair` 均不预设距离、面积、坐标分块或几何中间对象。
`H` 是 Mathlib 奇异同调函子的值，`loop` 是由相应的一条路径给出的奇异单形类。
`area_formula` 同时给出一次实际分块和所有分块的积分公式。
-/

@[expose] public noncomputable section
namespace BKP.Statement
open Manifold Bundle Set MeasureTheory unitInterval Coarea Density CanonicalSurface
open Simplex.MathlibHomology
open scoped ContDiff Bundle ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000
local notation "J" => 𝓘(ℝ, Plane)

/-- 面积为正，存在光滑分块。任意有限可测分块上，密度可积且积分和相同。 -/
def AreaFormula (M : Type) [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)] (A : ℝ) : Prop :=
  0 < A ∧
  (∃ (n : ℕ) (C : Fin n → Patch M) (s : Fin n → Set Point),
    (∀ i, Motion.Smooth (C i)) ∧ Cells C s) ∧
  ∀ (m : ℕ) (C : Fin m → Patch M) (s : Fin m → Set Point), Cells C s →
    (∀ i, IntegrableOn (jacobian (C i)) (s i) plane) ∧
    A = ∑ i, ∫ p in s i, Real.sqrt (Matrix.gram ℝ (columns (C i) p)).det ∂plane

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

theorem area_formula :
    letI := metric M
    AreaFormula M (area M) := by
  let _ := metric M
  let _ := metric_is M
  obtain ⟨n,C,s,hC,hs⟩ := exists_smooth_cells M
  refine ⟨surfaceArea_pos,⟨n,C,s,hC,hs⟩,?_⟩
  intro m D t ht
  exact ⟨fun i => chart_integrable (D i) (ht.measurable i) (ht.within i), ht.area.symm⟩

/-- 定理 1，含 b = 1 的修正式以及 b ≥ 2 的 BKP 原式。
正长度、有限性、跨参数接缝的最短弧条件、光滑浸入、两种同调基与两个界
全部指向同一族闭路。采用数学库的非约化奇异同调。 -/
theorem product {b : ℕ} (hr : betti M = b) (hb : 0 < b) :
    letI := metric M
    ∃ (A : ℝ) (x : Fin b → M) (p : ∀ i, Path (x i) (x i)), AreaFormula M A ∧
      (∀ i, 0 < partitionLength M (p i) ∧ partitionLength M (p i) < ⊤ ∧
        (∀ t, Rounding.ImmersedAt (Rounding.run (p i)) t) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, circleGap s t < δ →
          (riemannianEDist J (p i s) (p i t)).toReal =
            (partitionLength M (p i)).toReal * circleGap s t) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) M),
        ∀ i, B i = loop (ZMod 2) (p i)) ∧
      (Orientable M → ∃ B : Module.Basis (Fin b) ℤ (H ℤ M), ∀ i, B i = loop ℤ (p i)) ∧
      (∏ i, (partitionLength M (p i)).toReal) ≤
        (64 * (Real.log (2 * (b:ℝ)) / Real.log 2))^b * (A / b)^((b:ℝ)/2) ∧
      (2 ≤ b → (∏ i, (partitionLength M (p i)).toReal) ≤
        (185 * Real.log b)^b * (A / b)^((b:ℝ)/2)) := by
  let _ := metric M
  let _ := metric_is M
  obtain ⟨γ,hF,hZ,hℓ⟩ := length_product M ((betti_eq M).symm.trans hr) hb
  refine ⟨area M,fun i => (γ i).base,fun i => (γ i).path,area_formula M,
    ?_,move_basis hF,fun ho => move_basis (hZ ho),?_,?_⟩
  · intro i
    rw [← length_check]
    exact ⟨(γ i).positive,lt_top_iff_ne_top.mpr (γ i).rectifiable,
      Intersection.geodesic_periodic (γ i),(γ i).localMin⟩
  · simp only [← length_check]
    exact hℓ
  · intro hb'
    simp only [← length_check]
    apply hℓ.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg
      (div_nonneg (surfaceArea_pos (M := M)).le (by positivity)) _)
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (L_pos hb).le) (log_conversion hb').le _

/-- 推论 2 与猜想 3.9。给定任意定向，取有序的两条曲线。
面积、唯一交点、切空间横截、整数交数 +1 及两个上界在一起。 -/
theorem pair (ho : Orientable M) {g : ℕ} (hg : 0 < g) (hr : betti M = 2*g) :
    letI := metric M
    letI := metric_is M
    Nonempty (Intersection.SignedVolume M) ∧
    ∀ V : Intersection.SignedVolume M,
    ∃ (A : ℝ) (c d : ClosedGeodesic M) (x : M) (s t : I) (v w : TangentSpace J x),
      AreaFormula M A ∧ Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧ c.path s = x ∧ d.path t = x ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0 ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run d t 1) w 0 ∧
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ LinearIndependent ℝ ![v,w] ∧
      intersection V (loop ℤ c.path) (loop ℤ d.path) = 1 ∧
      c.len * d.len ≤ 64^2 * L (2*g)^2 * (A / (2*(g:ℝ))) ∧
      c.len * d.len ≤ (131 * Real.log (2*(g:ℝ)))^2 * (A / g) := by
  let _ := metric M
  let _ := metric_is M
  refine ⟨⟨Intersection.SignedVolume.choose ((orientable_iff M).mp ho)⟩,?_⟩
  intro V
  obtain ⟨c,d,x,s,t,v,w,hc,hd,hx,hs,ht,hv,hw,nv,nw,hi,_,hz,hℓ,hl⟩ :=
    bkp_unit_pair V hg ((betti_eq M).symm.trans hr)
  exact ⟨area M,c,d,x,s,t,v,w,area_formula M,hc,hd,hx,hs,ht,hv,hw,nv,nw,hi,
    (intersection_loops V c.path d.path).trans hz,hℓ,hl⟩

end BKP.Statement
