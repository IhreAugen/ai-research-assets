module

public import BKP.CoareaPolarBudget
public import BKP.CoareaPolarWind
public import BKP.CoareaBoundaryTree

/-!
# 实际封帽极点与投影树

用实际的封帽面、极点、径向投影和带权长度构造原文中的树。
任何与双侧缝前后两帽匹配的终端编号都能使用。无需为各条树边额外指定剖分、
试探圈、边界分量、投影读数或可积性。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

open BKP.Coarea.Contour BKP.Coarea.Motion

variable [CompactSpace M] [Nonempty M]

namespace Comparison

variable {k l : ℕ} (G : S.Comparison) (h : PathConnectedSpace S.Capped)

theorem traces (a : S.Side) :
    letI := G.metric h
    Polar.Traces S.radial (S.pole a) (S.rimLoop a) := by
  let _ := G.metric h
  rw [← S.pole_attach]
  exact Polar.traces_of_unit (G.inside h a) (fun _ hr t ↦ S.radial_pol a hr.1 hr.2 t)

def probe (L : Labelling S k l) (i : Poles k l) :
    letI := G.metric h
    Probe (points L.plusPole L.minusPole L.singlePole) i S.radial (images L.rimImages i) := by
  let _ := G.metric h
  have ht : Polar.Traces S.radial (points L.plusPole L.minusPole L.singlePole i)
      (images L.rimImages i) := by
    rw [L.rim_eq,L.poles_eq]
    exact G.traces h _
  exact (ht.probe L.poles_injective).some

variable [MeasurableSpace S.Capped] [BorelSpace S.Capped]

def treeMeasure : Measure S.Capped :=
  letI := G.metric h
  weighted (fun y : S.Capped ↦ ENNReal.ofReal (S.poleWeight y))

def treeWeight : ℝ :=
  letI := G.metric h
  ∫ y, S.poleWeight y ∂areaMeasure S.Capped

theorem treeWeight_nonneg : 0 ≤ G.treeWeight h := by
  let _ := G.metric h
  exact integral_nonneg S.poleWeight_nonneg

theorem treeWeight_bound {b : ℕ} (hb : surfaceArea M = b) (ha : Seam.Admissible A)
    (hr : 2 * (evens A).card + (odds A).card ≤ b) :
    G.treeWeight h ≤ 21/10 * (b:ℝ) := G.weight_tree h hb ha hr

/-- 树边的同一组实际参数圆同时给出边界填充和投影长度读数。 -/
theorem projected (L : Labelling S k l) (p n : Fin k → Fin (2*k)) :
    letI := G.metric h
    ∀ {T : Terminals S.Capped (2*k)}, T.p ∘ p = L.plusPole →
      T.p ∘ n = L.minusPole →
      ∀ {Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles}, Geometry Z →
        ∃ D : Projected Z p n L.rimImages L.singlePole (.id M), Nonempty (Sources D S.radial) := by
  let _ := G.bundle
  let _ := G.metric h
  intro T hp hn Z E
  have ht : range (points (T.p ∘ p) (T.p ∘ n) L.singlePole) = (S.poles : Set S.Capped) := by
    rw [hp,hn,L.poles_range]
  have hP : Nonempty (∀ i, Probe (points (T.p ∘ p) (T.p ∘ n) L.singlePole) i
      S.radial (images L.rimImages i)) := by
    rw [hp,hn]
    exact ⟨G.probe h L⟩
  let fam := hP.some
  exact ⟨E.from_probes L.rimImages p n L.singlePole S.radial_cont ht fam,
    ⟨E.sources_of_probes L.rimImages p n L.singlePole S.radial_cont ht fam⟩⟩

/-- 从指定的终端编号构造整棵树。保留实际球面上的几何证书。 -/
theorem tree (L : Labelling S k l) (hk : 0 < k)
    (code : Fin (2*k) ↪ S.Side) (p n : Fin k → Fin (2*k))
    (hp : ∀ i, code (p i) = L.plus i) (hn : ∀ i, code (n i) = L.minus i) :
    letI := G.metric h
    ∃ T : Terminals S.Capped (2*k), T.p = S.pole ∘ code ∧
      ∃ Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles,
        Nonempty (Geometry Z) ∧
        ∃ D : Projected Z p n L.rimImages L.singlePole (.id M), Nonempty (Sources D S.radial) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  have hc : ContinuousOn S.poleWeight (S.poles : Set S.Capped)ᶜ :=
    fun _ hx ↦ (S.poleWeight_cont hx).continuousWithinAt
  obtain ⟨T,ht,Z,⟨E⟩⟩ := weighted_tree (by omega : 0 < 2*k) (S.pole ∘ code)
    (S.pole_injective.comp code.injective) S.poles hc
    (fun _ hx ↦ zero_lt_one.trans_le (S.poleWeight_ge_one hx)) (G.integrable h)
  refine ⟨T,ht,Z,⟨E⟩,G.projected h L p n ?_ ?_ E⟩
  · rw [ht]
    exact funext fun i ↦ congrArg S.pole (hp i)
  rw [ht]
  exact funext fun i ↦ congrArg S.pole (hn i)

end Comparison

/-- 默认双侧缝编号。先排所有正侧，再排全部负侧。 -/
def pairOrder (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2*k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

def firstSide {k : ℕ} (i : Fin k) : Fin (2*k) := pairOrder k (.inl i)
def secondSide {k : ℕ} (i : Fin k) : Fin (2*k) := pairOrder k (.inr i)

namespace Labelling

variable {k l : ℕ} (L : Labelling S k l)

def code : Fin (2*k) ↪ S.Side where
  toFun i := L.sides (Sum.map id Sum.inl ((pairOrder k).symm i))
  inj' := L.sides.injective.comp ((Sum.map_injective.mpr ⟨injective_id,Sum.inl_injective⟩).comp
    (pairOrder k).symm.injective)

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M] in
@[simp] theorem code_first (i : Fin k) : L.code (firstSide i) = L.plus i := by
  change L.sides (Sum.map id Sum.inl ((pairOrder k).symm (pairOrder k (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M] in
@[simp] theorem code_second (i : Fin k) : L.code (secondSide i) = L.minus i := by
  change L.sides (Sum.map id Sum.inl ((pairOrder k).symm (pairOrder k (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Labelling

namespace Comparison

variable {k l : ℕ} (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  [MeasurableSpace S.Capped] [BorelSpace S.Capped]

theorem paired_tree (L : Labelling S k l) (hk : 0 < k) :
    letI := G.metric h
    ∃ T : Terminals S.Capped (2*k), T.p = S.pole ∘ L.code ∧
      ∃ Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles,
        Nonempty (Geometry Z) ∧
        ∃ D : Projected Z firstSide secondSide L.rimImages L.singlePole (.id M),
          Nonempty (Sources D S.radial) :=
  G.tree h L hk L.code firstSide secondSide L.code_first L.code_second

end Comparison
end BKP.Tube.System
