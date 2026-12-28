module

public import BKP.IntersectionThinGraph
public import BKP.SurfaceThick

/-!
# 厚核的整系数基与交矩阵

从实际闭曲面的小球面积下界得到短嵌入图，删去一链关系，再用标记边的横截对偶。
唯一的外部几何输入是对独立边图给出每条边的整数交数读数。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments Graph CoreIntegral Manifold Bundle
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical


universe u
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type u} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M]

theorem from_dual_classes {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (ho : SurfaceOrientable M)
    (D : Drawing M V E) (w : H1 ℤ M →ₗ[ℤ] H1 ℤ M →ₗ[ℤ] ℤ)
    (hq : 0 < modTwoRank M)
    (hon : Function.Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hd : ∀ i, ∃ δ : H1 ℤ M, D.Crosses w i δ)
    {T : ℝ} (hT : 0 ≤ T) (hb : ∑ e, (D.path e).length ≤ ENNReal.ofReal (T / 2)) :
    Nonempty (D.IntegralResult w (modTwoRank M) (T * L (modTwoRank M))) := by
  have hc (i : E) : ∃ x : M, ∃ p : Path x x, D.Crosses w i (loopClass ℤ p) := by
    obtain ⟨δ,hδ⟩ := hd i
    let x := Classical.arbitrary M
    obtain ⟨p,_,he⟩ := loop_of_class_int riemannian_intrinsic (local_null_ball ℤ) x δ
    exact ⟨x,p,he.symm ▸ hδ⟩
  have hn := ENNReal.sum_ne_top.mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hf (e : E) := hn e (Finset.mem_univ _)
  let d := fun i => (D.path i).length.toReal
  have hsum : ∑ i, d i ≤ T / 2 := by
    unfold d
    rw [← ENNReal.toReal_sum hn]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  obtain ⟨H⟩ := Drawing.integral_of_duals rfl hq (surface_integral_basis ho)
    hon hc d (fun i => ENNReal.toReal_pos (D.length_pos i).ne' (hf i))
      (fun i => (ENNReal.ofReal_toReal (hf i)).symm.le)
  refine ⟨H.weaken ?_⟩
  change 2 * L (modTwoRank M) * ∑ e, d e ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hsum (L_pos hq).le]


/-- 已知单位收缩长度与有向交数的局部穿越定理时，实际厚核给出两种系数同时成基的短闭路。 -/
theorem integral_short_core (ho : SurfaceOrientable M)
    (hs : UnitSystole M) (hq : 0 < modTwoRank M)
    (w : H1 ℤ M →ₗ[ℤ] H1 ℤ M →ₗ[ℤ] ℤ)
    (hd : ∀ {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (D : Drawing M V E), Geometric.Regular D → (∀ i, Minimizing (D.path i)) →
      Function.Injective (D.graph.pathMap F₂ D.pos D.path) →
      ∀ i, ∃ δ : H1 ℤ M, D.Crosses w i δ) :
    ∃ (Q : ShortCore M (ENNReal.ofReal ((32 * surfaceArea M + modTwoRank M) / 2)))
      (s : Finset ↥Q.edges),
      Nonempty ((Q.drawing.shrink s).IntegralResult w (modTwoRank M)
        ((32 * surfaceArea M + modTwoRank M) * L (modTwoRank M))) := by
  classical
  obtain ⟨Q⟩ := surface_short_graph hs hq
  obtain ⟨s,hi,hon⟩ := Q.drawing.prune Q.onto
  have hδ := hd (Q.drawing.shrink s) (Q.drawing.regular_shrink s Q.regular)
    (Q.drawing.minimizing_shrink s Q.shortest) hi
  have hT : 0 ≤ 32 * surfaceArea M + modTwoRank M := by
    have hA : 0 < surfaceArea M := surfaceArea_pos
    positivity
  exact ⟨Q,s,from_dual_classes ho _ w hq hon hδ hT
    ((Q.drawing.length_shrink s).trans Q.budget)⟩

end BKP.Intersection
