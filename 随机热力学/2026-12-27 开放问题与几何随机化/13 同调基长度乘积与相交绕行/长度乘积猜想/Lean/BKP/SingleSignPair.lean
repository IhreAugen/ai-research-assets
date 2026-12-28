module

public import BKP.SurfaceBounds
public import BKP.SingleSignBound

/-!
# 有向整数交数恰为正一的单交点闭测地线对

先用模二行公式判定整数读数非零，再用唯一交点将整数读数限制为 ±1。
若为负，只交换两条闭测地线的次序，因反对称性即得正一。单交性、横截性和两个长度界同时保留。
-/

@[expose] public noncomputable section

namespace BKP

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)


variable {M : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 对任意给定定向，存在两条简单闭测地线，其唯一公共点为横截点，
整系数交数为 +1。单位速度切向量按模一参数延拓定义，覆盖首尾重合情形。
同一对曲线既满足正文中的界，也满足猜想 3.9 所用的自然对数界。 -/
theorem bkp_unit_pair (V : SignedVolume M) {g : ℕ} (hg : 0 < g)
    (hr : modTwoRank M = 2*g) :
    ∃ (c d : ClosedGeodesic M) (x : M) (s t : I) (v w : TangentSpace J x),
      Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧ c.path s = x ∧ d.path t = x ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0 ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run d t 1) w 0 ∧
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ LinearIndependent ℝ ![v,w] ∧
      surfaceForm M (loopClass F₂ c.path) (loopClass F₂ d.path) = 1 ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) = 1 ∧
      c.len * d.len ≤ 64^2 * L (2*g)^2 * (surfaceArea M / (2*(g:ℝ))) ∧
      c.len * d.len ≤ (131 * Real.log (2*(g:ℝ)))^2 * (surfaceArea M / g) := by
  obtain ⟨c,d,x,s,t,v,w,hc,hd,hJ,hx,hs,ht,hv,hw,nv,nw,hi,hℓ,_⟩ :=
    surface_pair V.orientable hg hr
  change surfaceForm M (loopClass F₂ c.path) (loopClass F₂ d.path) = 1 at hJ
  have hn : V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 := by
    have he := V.form_reduce (loopClass ℤ c.path) (loopClass ℤ d.path)
    rw [fromInt_loop,fromInt_loop,hJ] at he
    intro h
    rw [h,Int.cast_zero] at he
    exact zero_ne_one he
  have hlog : c.len * d.len ≤ (131 * Real.log (2*(g:ℝ)))^2 * (surfaceArea M / g) := by
    apply hℓ.trans
    have he := log_conversion (show 2 ≤ 2*g by omega)
    push_cast at he
    have hp : 0 ≤ surfaceArea M / g := div_nonneg surfaceArea_pos.le (by positivity)
    calc
      _ = (64 * L (2*g))^2 / 2 * (surfaceArea M / g) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hp
        have hk := pow_le_pow_left₀
          (mul_nonneg (by norm_num) (L_pos (show 0 < 2*g by omega)).le) he.le 2
        nlinarith [sq_nonneg (Real.log (2*(g:ℝ)))]
  rcases SingleSign.unit_of_ne V hc hd hx hn with h|h
  · exact ⟨c,d,x,s,t,v,w,hc,hd,hx,hs,ht,hv,hw,nv,nw,hi,hJ,h,hℓ,hlog⟩
  · refine ⟨d,c,x,t,s,w,v,hd,hc,?_,ht,hs,hw,hv,nw,nv,?_,?_,?_,?_,?_⟩
    · rw [inter_comm]
      exact hx
    · exact LinearIndependent.pair_symm_iff.mpr hi
    · rw [surfaceForm_symmetric]
      exact hJ
    · rw [V.skew,h,neg_neg]
    · rw [mul_comm]
      exact hℓ
    · rw [mul_comm]
      exact hlog

end BKP
