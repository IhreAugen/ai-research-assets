module
public import BKP.EdgeTransverse
public import BKP.SignedEdge
public import BKP.IntersectionIntegralCore

/-!
# 指定边的整数横截对偶

删去边关系后，每条边都能单独被一个实线丛截面的零圆穿过。
用有向交形式选取读数为正一的方向，即可应用整数图基定理。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Singular BKP.Intersection BKP.CoreIntegral BKP.Segments BKP.Graph
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.EdgeDual

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

/-- 需要的是过标点的一个正则零圆，无需指定其余分支的参数化。 -/
def Components (M : Type*) [MetricSpace M] [ChartedSpace Plane M] : Prop :=
  ∀ (A : Potential M M F₂) (r : A.Signed), (∀ x, r.Good (blank M) x) →
    ∀ x ∈ r.zeros, ∃ c : Seam.Loop M, Seam.carrier c ⊆ r.zeros ∧
      ∀ᶠ y in 𝓝 x, y ∈ r.zeros → y ∈ Seam.carrier c

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M]

theorem one_edge (V : SignedVolume M) (h : Components M)
    {U E : Type*} [Fintype E] [DecidableEq U]
    (D : Drawing M U E) (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hi : Injective (D.graph.pathMap F₂ D.pos D.path))
    (e : E) : ∃ δ : H1 ℤ M, D.Crosses V.form e δ := by
  obtain ⟨s,hs⟩ := exists_between (show (0:I) < 1 from zero_lt_one)
  obtain ⟨f,hf,hz,ha⟩ := D.edge_regular hr hd e s hs
  obtain ⟨A,r,hg,hnear,hdist⟩ := marked_zero D e s hr hs hi hf hz ha
  obtain ⟨c,hc,hlocal⟩ := h A r hg _ (hnear.self_of_nhds.mpr hz)
  refine D.crosses_of_seam V e s hs c f (hf.mono fun _ hw => hw.1.continuousAt) ha ?_ ?_ ?_
  · filter_upwards [hnear,hlocal] with y hy hl
    exact (show y ∈ Seam.carrier c ↔ y ∈ r.zeros from ⟨@hc _,hl⟩).trans hy
  · intro t ht
    by_contra hne
    exact hdist _ (mem_iUnion.mpr ⟨e,mem_range_self t⟩) (fun h' => hne (hr.inj e h')) (hc ht)
  intro i he t ht
  exact hdist _ (mem_iUnion.mpr ⟨i,mem_range_self t⟩)
    (fun h' => he (mark_unique D e s hr hs h').1) (hc ht)

theorem small_graph (V : SignedVolume M) (h : Components M)
    (hs : UnitSystole M) (hq : 0 < modTwoRank M) :
    ∃ (Q : ShortCore M (ENNReal.ofReal ((32 * surfaceArea M + modTwoRank M) / 2)))
      (s : Finset ↥Q.edges),
      Nonempty ((Q.drawing.shrink s).IntegralResult V.form (modTwoRank M)
        ((32 * surfaceArea M + modTwoRank M) * L (modTwoRank M))) :=
  integral_short_core V.orientable hs hq V.form fun D => one_edge V h D

end BKP.EdgeDual
