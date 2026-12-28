module

public import BKP.PaperSurfaceMinimum
public import BKP.SurfaceThick

/-!
# 引理 9 的两个有限图

绘制每个无序近点对的最短段，仅取一个方向并去掉自环。先在此图上证明满射，再选独立边，给出严格总长上界。
-/

@[expose] public noncomputable section

namespace BKP.PaperSurface

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped NNReal Real
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


open Graph Module Segments Metric
universe u
variable {X : Type u} [MetricSpace X] [CompactSpace X] (s : Finset X)

/-- 边标签取距离严格小于 1/2 的无序点对。编号只用来选择一次方向。 -/
abbrev ShortPair := {e : ↥s × ↥s // Fintype.equivFin ↥s e.1 < Fintype.equivFin ↥s e.2 ∧
  dist (e.1.val) (e.2.val) < 1/2}

def allPairs : Multi (↥s) (ShortPair s) := ⟨fun e => e.val.1,fun e => e.val.2⟩
def selected {E : Type*} (a : E → ShortPair s) : Multi (↥s) E :=
  ⟨fun e => (a e).val.1,fun e => (a e).val.2⟩

variable (hi : Intrinsic X)
def shortestEdge (e : ShortPair s) : Path e.val.1.val e.val.2.val :=
  (exists_minimizing hi e.val.1.val e.val.2.val).choose

theorem shortest_min (e : ShortPair s) : Minimizing (shortestEdge s hi e) :=
  (exists_minimizing hi e.val.1.val e.val.2.val).choose_spec

theorem shortest_lt (e : ShortPair s) :
    (shortestEdge s hi e).length < ENNReal.ofReal (1/2) := by
  rw [(shortest_min s hi e).length,edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr e.property.2

def edgeLabel (e : ShortPair s) : ChainsMod F₂ X := edge F₂ (shortestEdge s hi e).toContinuousMap

/-- 在模二维边界的一链空间中，与采用全部有向短边的网格生成同一空间。 -/
theorem span_all (hs : UnitSystole X) :
    netSpan hi (fun x : ↥s => x.val) = Submodule.span F₂ (range (edgeLabel s hi)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨v,w⟩,h⟩,rfl⟩
    let e : Near (fun x : ↥s => x.val) := ⟨(v,w),h⟩
    change edge F₂ (netArc hi e).toContinuousMap ∈ _
    rcases lt_trichotomy (Fintype.equivFin ↥s v) (Fintype.equivFin ↥s w) with hl|he|hr
    · let a : ShortPair s := ⟨(v,w),hl,h⟩
      rw [short_halves hs (netArc_lt hi e) (shortest_lt s hi a)]
      exact Submodule.subset_span ⟨a,rfl⟩
    · have hv := (Fintype.equivFin ↥s).injective he
      subst w
      rw [short_halves hs (netArc_lt hi e)
        (show (Path.refl v.val).length < ENNReal.ofReal (1/2) by simp)]
      exact (constant_edge F₂ v.val).symm ▸ Submodule.zero_mem _
    let a : ShortPair s := ⟨(w,v),hr,show dist w.val v.val < 1/2 by rw [dist_comm];exact h⟩
    have hlt : (shortestEdge s hi a).symm.length < ENNReal.ofReal (1/2) := by
      rw [Path.length_symm]
      exact shortest_lt s hi a
    rw [short_halves hs (netArc_lt hi e) hlt,Singular.reverse]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact short_in_netSpan hi hs (v := a.val.1) (w := a.val.2)
    (shortestEdge s hi a) (shortest_lt s hi a)

theorem allPairs_onto (hs : UnitSystole X)
    (hn : cyclesMod F₂ X ≤ netSpan hi (fun x : ↥s => x.val)) :
    Surjective ((allPairs s).toHomology Subtype.val (shortestEdge s hi) Subtype.val_injective) := by
  rw [span_all s hi hs] at hn
  intro v
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp (hn v.property)
  have h : (allPairs s).pathMap F₂ Subtype.val (shortestEdge s hi) f = v.val := hf
  have hfc := ((allPairs s).in_cyclesMod_iff Subtype.val (shortestEdge s hi)
    Subtype.val_injective f).mp (h.symm ▸ v.property)
  exact ⟨⟨f,hfc⟩,Subtype.ext h⟩

/-- 紧接着在 G₀ 里选出 G₁，保留相同的顶点、方向和最短段。 -/
def HasSelection (B : ℝ) : Prop :=
  Surjective ((allPairs s).toHomology Subtype.val (shortestEdge s hi) Subtype.val_injective) ∧
  ∃ (E : Type u) (_ : Fintype E) (a : E → ShortPair s),
    let G := selected s a
    let p := fun e => shortestEdge s hi (a e)
    Injective a ∧ (∀ e, Minimizing (p e)) ∧
      LinearIndependent F₂ (fun e => edge F₂ (p e).toContinuousMap) ∧
      Submodule.span F₂ (range (fun e => edge F₂ (p e).toContinuousMap)) =
        Submodule.span F₂ (range (edgeLabel s hi)) ∧
      Bijective (G.toHomology Subtype.val p Subtype.val_injective) ∧
      G.rank = modTwoRank X ∧ Fintype.card E ≤ s.card + modTwoRank X ∧
      (∑ e, (p e).length) < ENNReal.ofReal ((32 * B + modTwoRank X) / 2)

theorem choose_edges (hs : UnitSystole X) (hq : 0 < modTwoRank X)
    (hn : cyclesMod F₂ X ≤ netSpan hi (fun x : ↥s => x.val))
    {B : ℝ} (hc : (s.card:ℝ) ≤ 32 * B) :
    HasSelection s hi B ∧ LoopBasisWithin X (modTwoRank X)
      ((32 * B + modTwoRank X) * L (modTwoRank X)) := by
  have hon := allPairs_onto s hi hs hn
  rw [span_all s hi hs] at hn
  obtain ⟨E,a,ha,hspan,hind⟩ := exists_linearIndependent' F₂ (edgeLabel s hi)
  let _ : Fintype E := Fintype.ofInjective a ha
  let G := selected s a
  let p := fun e => shortestEdge s hi (a e)
  have hp : cyclesMod F₂ X ≤ Submodule.span F₂ (range (edgeLabel s hi ∘ a)) := by
    rw [hspan]
    exact hn
  obtain ⟨hr,hcount⟩ := G.core_card Subtype.val p Subtype.val_injective hind hp
  rw [Fintype.card_coe] at hcount
  refine ⟨⟨hon,E,inferInstance,a,ha,fun e => shortest_min s hi (a e),hind,hspan,
    G.homology_bijective Subtype.val p Subtype.val_injective hind hp,hr,hcount,?_⟩,
    realize_core G Subtype.val p Subtype.val_injective hind hp
      (fun e => shortest_lt s hi (a e)) hq rfl (by simpa using hc)⟩
  let d := fun e => dist (G.src e).val (G.dst e).val
  have hd (e) : (p e).length = ENNReal.ofReal (d e) := by
    rw [(shortest_min s hi (a e)).length,edist_dist]
    rfl
  have hq' : (0:ℝ) < modTwoRank X := by exact_mod_cast hq
  have hb := (Nat.cast_nonneg (α := ℝ) s.card).trans hc
  change (∑ e, (p e).length) < ENNReal.ofReal ((32 * B + modTwoRank X) / 2)
  simp_rw [hd]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => show 0 ≤ d e from dist_nonneg),
    ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  rcases isEmpty_or_nonempty E with h|h
  · rw [Finset.sum_of_isEmpty]
    linarith
  have hc' : (Fintype.card E:ℝ) ≤ (s.card:ℝ) + modTwoRank X := by exact_mod_cast hcount
  have hlt : (∑ e, d e) < ∑ _ : E, (1/2:ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun e _ => (a e).property.2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hlt
  linarith

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M]

/-- 引理 9 的原始图、筛选图和长度上限，三者用同一个短边族。 -/
theorem surface_graph (hs : UnitSystole M) (hq : 0 < modTwoRank M) :
    ∃ s : Finset M, NetSeparated s ∧ (s.card:ℝ) ≤ 32 * surfaceArea M ∧
      HasSelection s riemannian_intrinsic (surfaceArea M) ∧
      LoopBasisWithin M (modTwoRank M)
        ((32 * surfaceArea M + modTwoRank M) * L (modTwoRank M)) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : IsFiniteMeasure (areaMeasure M) := areaMeasure_finite
  have hin : Intrinsic M := riemannian_intrinsic
  obtain ⟨B,γ,hγ,_,hopt⟩ := shortest_sum_basis hin (local_null_ball F₂)
  have hd := Pair.sum_basis_halves hin B γ hγ hopt
  have hball (i) (t) : 1/32 ≤ (areaMeasure M).real (Metric.ball ((γ i).path t) (1/8)) := by
    have hn : loopClass F₂ (γ i).path ≠ 0 := by rw [hγ]; exact B.ne_zero i
    have hc := Ball.area_of_diagonal (Diagonal.diagonal_C2 M) hs (γ i) hn (hd i) t (R := 1/8)
      (by norm_num) (by norm_num)
    norm_num at hc
    exact hc
  obtain ⟨s,hsep,hn,hsp⟩ := packing_onto (areaMeasure M) hin hs hq
    (fun i => (γ i).base) (fun i => (γ i).path)
    (fun i => (γ i).rectifiable) B (fun i => (hγ i).symm) hball
  rw [areaMeasure_univ] at hn
  exact ⟨s,hsep,hn,choose_edges s hin hs hq hsp hn⟩

end BKP.PaperSurface
