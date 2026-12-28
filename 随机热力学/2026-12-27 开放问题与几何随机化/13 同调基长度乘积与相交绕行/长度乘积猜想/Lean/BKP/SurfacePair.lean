module
public import BKP.SurfaceProduct

/-!
# 只用模二结论得到单交点对

用模二第一 Betti 数等于 2g 刻画可定向闭曲面的亏格 g。
交形式从曲面构造，距离平方的正则性从光滑度量推出。
-/
@[expose] public noncomputable section
namespace BKP
open Singular Manifold Bundle
open scoped ContDiff Bundle

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

theorem surface_pair (ho : SurfaceOrientable X) {g : ℕ}
    (hg : 0 < g) (hr : modTwoRank X = 2*g) :
    Pair.HasOrientedPair (Intersection.orientedPairing ho)
      (64^2 * L (2*g)^2 * (surfaceArea X / (2*(g : ℝ)))) :=
  Pair.surface_pair_of_claim surface_mod_two (Or.inl (Diagonal.diagonal_C2 X))
    (Intersection.orientedPairing ho) hg hr

theorem Pair.HasOrientedPair.mono {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℝ, Plane) 1 X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
    {J : Pair.Intersection X} {u v : ℝ}
    (h : Pair.HasOrientedPair J u) (hu : u ≤ v) : Pair.HasOrientedPair J v := by
  obtain ⟨c,d,x,s,t,a,b,hc,hd,hj,hx,hs,ht,ha,hb,na,nb,hi,hl,hp⟩ := h
  exact ⟨c,d,x,s,t,a,b,hc,hd,hj,hx,hs,ht,ha,hb,na,nb,hi,hl.trans hu,hp⟩

/-- BKP 猜想 3.9 的自然对数形式，常数 131。两条简单闭测地线横截恰交一次。 -/
theorem bkp_pair (ho : SurfaceOrientable X) {g : ℕ}
    (hg : 0 < g) (hr : modTwoRank X = 2*g) :
    Pair.HasOrientedPair (Intersection.orientedPairing ho)
      ((131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g)) := by
  apply (surface_pair ho hg hr).mono
  have h := log_conversion (show 2 ≤ 2*g by omega)
  have hn := mul_nonneg (show (0:ℝ) ≤ 64 by norm_num) (L_pos (show 0 < 2*g by omega)).le
  push_cast at h
  have hp : 0 ≤ surfaceArea X / g :=
    div_nonneg surfaceArea_pos.le (by positivity)
  calc
    _ = (64 * L (2*g))^2 / 2 * (surfaceArea X / g) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp
      have hs := pow_le_pow_left₀ hn h.le 2
      nlinarith [sq_nonneg (Real.log (2*(g:ℝ)))]

end BKP
