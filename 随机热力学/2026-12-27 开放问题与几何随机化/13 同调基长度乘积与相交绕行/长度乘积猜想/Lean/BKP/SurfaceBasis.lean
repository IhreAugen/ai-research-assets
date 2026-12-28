module
public import BKP.CapCrossings
public import BKP.AreaPositive

/-!
# 闭连通黎曼曲面上模二第一同调基的长度乘积
-/

@[expose] public noncomputable section
open BKP.Singular Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Intersection
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped) (hs : S.Framed)

include G h hs in
theorem assemble_surface (ha : Seam.MaxSystem A) (hb : 0 < modTwoRank M)
    (harea : surfaceArea M = (modTwoRank M : ℝ)) :
    HasShortBasis F₂ M (modTwoRank M) (64 * BKP.L (modTwoRank M)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := borel S.Capped
  let _ : BorelSpace S.Capped := ⟨rfl⟩
  have hr := G.reduced_rank h hs ha.1
  have hh : 2 * (evens A).card + (odds A).card ≤ modTwoRank M := by omega
  have hH := G.area_core h harea ha.1 hh
  obtain ⟨C⟩ := G.lifted_basis h hs ha hb
  have hf : CoreFacts (surfaceForm M) C.original S.labelling.zeta S.labelling.alpha :=
    C.facts (G.common h) ha.1.tested
  have hx : ∀ i, (C.original i).2.length ≠ ⊤ := C.rect
  have hz : ∀ i, (S.labelling.zeta i).2.length ≤ 1 :=
    (ha.1.sub (show odds A ⊆ A from Finset.filter_subset _ _)).length
  have hc : ∑ i, (C.original i).2.length.toReal ≤ Seam.total M S.Capped := C.budget
  rcases Nat.eq_zero_or_pos (evens A).card with hk | hk
  · exact normalized_without_pairs hk hf riemannian_intrinsic (local_null_length F₂)
      hb hr rfl harea hH hx hc hz
  obtain ⟨T,ht,Z,_,D,⟨E⟩⟩ := G.paired_tree h S.labelling hk
  have hread := G.reads_modTwo h hs S.labelling ht
  have hL : ∀ i, 0 < toll S.labelling i := Seam.sizes_pos (evens A)
  have hsmall : ∀ i, toll S.labelling i ≤ 1 :=
    (ha.1.sub (show evens A ⊆ A from Finset.filter_subset _ _)).sizes_le
  have hα : ∀ i, (S.labelling.alpha i).2.length = ENNReal.ofReal (toll S.labelling i) :=
    Seam.sizes_eq (evens A)
  exact normalized_from_reads D E hf riemannian_intrinsic (local_null_length F₂)
    hb hr rfl harea hH hx hc hz hL hsmall hα (G.treeWeight_nonneg h)
    (G.treeWeight_bound h harea ha.1 hh) (f := fun x => ENNReal.ofReal (S.poleWeight x))
    rfl S.poleWeight_meas.ennreal_ofReal (G.radial_control h hs) hread

end Comparison
end BKP.Tube.System

namespace BKP

/-- 归一化面积下先选择最大允许缝组，再构造领圈和同一个光滑封帽面。 -/
theorem normalized_mod_two (M : Type*) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) M]
    (hb : 0 < modTwoRank M) (ha : surfaceArea M = (modTwoRank M : ℝ)) :
    HasShortBasis F₂ M (modTwoRank M) (64 * L (modTwoRank M)) := by
  obtain ⟨A,hA⟩ := Seam.surface_largest (M := M)
  obtain ⟨S,hS⟩ := Tube.system_exists hA.1
  exact (S.metricData hS).assemble_surface (S.capped_path hA.1.complement) hS hA hb ha

/-- 英文稿定理 1 的模二部分。常数 64，二进对数 log₂(2b)，包括 b = 1。 -/
theorem surface_mod_two : SurfaceClaim := by
  apply surfaceClaim_iff_normalized.mpr
  intro M _ _ _ _ _ _ _ _ hb ha
  obtain ⟨γ,B,hγ⟩ := normalized_mod_two M hb ha
  have hpos : 0 < (modTwoRank M : ℝ) := by exact_mod_cast hb
  rw [ha,div_self hpos.ne',Real.sqrt_one,mul_one] at hγ
  exact ⟨γ,B,hγ⟩

/-- b ≥ 2 时的自然对数形式。 -/
theorem bkp_mod_two : BKPClaim := claim_implies_bkp surface_mod_two

end BKP
