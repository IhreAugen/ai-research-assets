module

public import BKP.IntersectionCrossingPotential

/-!
# 穿缝法向短弧的有向读数

用任意避开原缝的路径闭合后，正侧到负侧记 +1，反向记 −1，其余缝读零。
这些读数是同调整群上的线性泛函，不需要先为整个曲面选定定向。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical


local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  {u : ℝ} (i : ↥A) (hi : (S.band i).sign = 1) (hu : u ∈ Ioo 0 S.width)
  (R : Type*) [CommRing R]

/-- 依照所选正侧，正向法线段的整数势增量恰为 1。 -/
theorem normalArc_integral :
    (S.seamPotential i R hi).integral (S.normalArc i hi hu).toContinuousMap = 1 := by
  let T := S.seamPotential i R hi
  let p := S.normalArc i hi hu
  change T.inc p.toContinuousMap 0 1 = 1
  rw [T.inc_chart _ isPreconnected_univ (i := true)
    (fun t _ => S.normalArc_zone i hi hu (mem_range_self t)) (mem_univ _) (mem_univ _)]
  change T.value true (p 1) - T.value true (p 0) = 1
  rw [p.target,p.source,S.rim_front,S.rim_back]
  have h₁ : (S.band i).U (0,u) ∈ S.plusRegion i := ⟨(0,u),hu,rfl⟩
  have h₂ : (S.band i).U (0,-u) ∉ S.plusRegion i := by
    rw [S.plus_iff i hi 0 (-u) (by rw [abs_neg,abs_of_pos hu.1]; exact hu.2)]
    exact not_lt.mpr (neg_nonpos.mpr hu.1.le)
  simp [T,seamPotential,h₁,h₂]

/-- 法向短弧自身已有精确的有向边积分。 -/
theorem normalArc_edge (j : ↥A) (hj : (S.band j).sign = 1) :
    (S.seamPotential j R hj).onChains (edge R (S.normalArc i hi hu).toContinuousMap) =
      if i = j then 1 else 0 := by
  rw [Potential.eval_edge]
  split
  · next h => subst j; exact S.normalArc_integral i hi hu R
  next h =>
    apply S.potential_away
    exact fun t ht => h (S.unique (S.normalArc_zone i hi hu (mem_range_self t)) (S.center j ht))

theorem normalArc_signed
    (q : Path (S.rim (S.back i hi) (0,u)) (S.rim (S.front i) (0,u)))
    (hq : Set.range q ⊆ Seam.space A) (j : ↥A) (hj : (S.band j).sign = 1) :
    S.seamRead j R hj (loopClass R ((S.normalArc i hi hu).trans q)) =
      if i = j then 1 else 0 := by
  rw [seamRead,Potential.eval_loop,Potential.integral_trans,
    S.potential_away j hj R q (fun t h => hq (mem_range_self t)
      (mem_iUnion₂.mpr ⟨j.val,j.property,h⟩)),add_zero,← Potential.eval_edge]
  exact S.normalArc_edge i hi hu R j hj

theorem normalArc_signed_reverse
    (q : Path (S.rim (S.front i) (0,u)) (S.rim (S.back i hi) (0,u)))
    (hq : Set.range q ⊆ Seam.space A) (j : ↥A) (hj : (S.band j).sign = 1) :
    S.seamRead j R hj (loopClass R ((S.normalArc i hi hu).symm.trans q)) =
      if i = j then -1 else 0 := by
  rw [seamRead,Potential.eval_loop,Potential.integral_trans,
    S.potential_away j hj R q (fun t h => hq (mem_range_self t)
      (mem_iUnion₂.mpr ⟨j.val,j.property,h⟩)),add_zero,← Potential.eval_edge,
    Singular.reverse,map_neg,S.normalArc_edge]
  split <;> simp

theorem normalArc_cast_signed {x y : M}
    (hx : x = S.rim (S.front i) (0,u)) (hy : y = S.rim (S.back i hi) (0,u))
    (r : Path y x) (hr : Set.range r ⊆ Seam.space A) (j : ↥A) (hj : (S.band j).sign = 1) :
    S.seamRead j R hj (loopClass R (((S.normalArc i hi hu).cast hx hy).trans r)) =
      if i = j then 1 else 0 := by
  subst x y
  exact S.normalArc_signed i hi hu R r hr j hj

end BKP.Tube.System
