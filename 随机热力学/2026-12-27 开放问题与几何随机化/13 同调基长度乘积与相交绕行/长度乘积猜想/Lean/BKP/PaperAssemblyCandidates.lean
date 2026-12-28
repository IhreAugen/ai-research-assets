module

public import BKP.CoareaPolarActual
public import BKP.PaperAssemblyBlocks
public import BKP.IntersectionCoefficients

/-!
# 引理 21 候选清单

每条边给出完整的有限闭路清单，记录几何来源、实际长度、整数坐标和模二总类。
极点方向 d 统一取值，个别投影圈允许反转。不同清单中的源圈不相交。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Singular
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour BKP.Coarea.Oriented
open BKP.Lattice BKP.Tube.Volume
open scoped Topology Classical ContDiff Bundle ENNReal

namespace BKP.Coarea.Motion.Geometry

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {m k : ℕ} {X S : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace Plane X] [IsManifold J ∞ X] [CompactSpace X]
  [SecondCountableTopology X] [Nonempty X] [PreconnectedSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X]
  [MetricSpace S] [ChartedSpace Plane S]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X m}
  {Z : Construction T ν W F} (G : Geometry Z) {w : X → ℝ≥0∞} {ρ : X → S}
  {p n : Fin k → Fin m} {l : Fin k → ℝ} {vol : TopForm X} {o : X}
  {α : Fin k → RingLoop S} {d : Fin k → Bool}

/-- 记录每个候选的原始几何来源和整数坐标。源圈参数与缝编号互斥。 -/
structure Candidates (hr : ContinuousOn ρ (F : Set X)ᶜ) (o : X) (p n : Fin k → Fin m)
    (α : Fin k → RingLoop S) (d : Fin k → Bool) (l : Fin k → ℝ) (e : Edge Z.a T.J k) where
  Idx : Type
  enum : Fintype Idx
  D : Idx → Set X
  β : Idx → RingLoop S
  src : Idx → Option G.CircleIndex
  origin : ∀ i, (∃ j, src i = none ∧ D i = {T.p (p j)} ∧ β i = turn (d j) (α j)) ∨
    ∃ a b, src i = some a ∧ e = .inl a.1 ∧ edgeCost Z l e < 1 ∧
      ¬ IsConnected (G.traceOf a)ᶜ ∧ D i = G.inside o a ∧ β i = turn b (G.image hr a.1 a.2)
  fresh : ∀ i j a, src i = some a → src j = some a → i = j
  cost : ∀ i, (β i).2.length ≤ ENNReal.ofReal (edgeCost Z l e)
  row : ∀ i, clsZ (β i) = ∑ j, (bit (D i) (T.p (p j)) - bit (D i) (T.p (n j))) •
    (sign (d j) • clsZ (α j))
  code : ∑ i, seamCode (D i) (T.p ∘ p) (T.p ∘ n) = dualRow p n e

attribute [instance] Candidates.enum

namespace Candidates

variable {G} {hr : ContinuousOn ρ (F : Set X)ᶜ} {e e' : Edge Z.a T.J k}
  (R : G.Candidates hr o p n α d l e)

omit [IsManifold J ∞ X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
  [Nonempty X] [PreconnectedSpace X] [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X] [ChartedSpace Plane S]

theorem integral (i : R.Idx) :
    clsZ (R.β i) ∈ Submodule.span ℤ (range (clsZ ∘ α)) := by
  rw [R.row]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := clsZ ∘ α) j)))

theorem mod_two (i : R.Idx) :
    cls (R.β i) = ∑ j, seamCode (R.D i) (T.p ∘ p) (T.p ∘ n) j • cls (α j) := by
  change loopClass 𝔽 (R.β i).2 = _
  rw [← fromInt_loop, ← show clsZ (R.β i) = loopClass ℤ (R.β i).2 from rfl, R.row, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,map_smul]
  change _ • (_ • fromInt 𝔽 (loopClass ℤ (α j).2)) = _
  rw [fromInt_loop]
  change _ • (_ • cls (α j)) = _
  rw [← Int.cast_smul_eq_zsmul 𝔽, ← Int.cast_smul_eq_zsmul 𝔽 (sign _)]
  cases d j <;> simp [sign, ZMod.neg_eq_self_mod_two, seamCode]

include R in
theorem total {Y : Type*} [TopologicalSpace Y] {r : ℕ} {ζ : Fin r → RingLoop S}
    {H : PoleImages α ζ} {w' : Fin r → X} {π₀ : C(Y,S)} (A : Projected Z p n H w' π₀) :
    ∑ i, cls (R.β i) = A.whole e := by
  rw [A.eq_row, ← R.code]
  simp_rw [R.mod_two]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_apply, Finset.sum_smul]

theorem edge_of_src {i : R.Idx} {a : G.CircleIndex} (hi : R.src i = some a) :
    e = .inl a.1 := by
  rcases R.origin i with ⟨_,he,_⟩ | ⟨a',_,he,h,_⟩
  · rw [he] at hi
    contradiction
  exact (Option.some.inj (he.symm.trans hi)) ▸ h

theorem separated (R' : G.Candidates hr o p n α d l e') (he : e ≠ e')
    {i : R.Idx} {j : R'.Idx} {a b : G.CircleIndex} (hi : R.src i = some a)
    (hj : R'.src j = some b) : Disjoint (G.traceOf a) (G.traceOf b) := by
  apply G.separate
  rintro rfl
  exact he ((R.edge_of_src hi).trans (R'.edge_of_src hj).symm)

theorem within {i j : R.Idx} (hne : i ≠ j) {a b : G.CircleIndex} (hi : R.src i = some a)
    (hj : R.src j = some b) : Disjoint (G.traceOf a) (G.traceOf b) := by
  apply G.separate
  rintro rfl
  exact hne (R.fresh _ _ _ hi hj)

end Candidates

omit [ChartedSpace Plane S] in
/-- 全部三种情形，费用恰等于 1 归到列举缝的一侧。 -/
theorem candidates (hv : Orientation vol) (ho : o ∈ F)
    (hν : ν = weighted w) (hw : Measurable w) (h₁ : ∀ x ∉ F, 1 ≤ w x)
    (hc : ∀ x ∉ F, ControlAt ρ w x) (hY : UnitSystole X)
    (ht : range (Sum.elim (T.p ∘ p) (T.p ∘ n)) = (F : Set X))
    (hi : Injective (Sum.elim (T.p ∘ p) (T.p ∘ n)))
    {h : ContinuousOn ρ (range (Sum.elim (T.p ∘ p) (T.p ∘ n)))ᶜ}
    (hd : Differences vol (T.p ∘ p) (T.p ∘ n) ρ h α d)
    (hl : ∀ i, l i ≤ 1) (hα : ∀ i, (α i).2.length = ENNReal.ofReal (l i))
    (e : Edge Z.a T.J k) :
    Nonempty (G.Candidates (continuous_off hc) o p n α d l e) := by
  have hp : Injective (T.p ∘ p) := fun _ _ he ↦ Sum.inl.inj (hi he)
  have hn (j i) : T.p (n j) ≠ T.p (p i) :=
    fun he ↦ Sum.inr_ne_inl (hi (a₁ := .inr j) (a₂ := .inl i) he)
  have seams (u : Edge Z.a T.J k) (ι : Type) [Fintype ι] (idx : ι → Fin k)
      (hcost : ∀ i, l (idx i) ≤ edgeCost Z l u)
      (hcode : ∑ i, seamCode {T.p (p (idx i))} (T.p ∘ p) (T.p ∘ n) = dualRow p n u) :
      Nonempty (G.Candidates (continuous_off hc) o p n α d l u) := by
    refine ⟨⟨ι, inferInstance, fun i ↦ {T.p (p (idx i))}, fun i ↦ turn (d (idx i)) (α (idx i)),
      fun _ ↦ none, fun i ↦ Or.inl ⟨idx i,rfl,rfl,rfl⟩, by simp, ?_, ?_, hcode⟩⟩
    · intro i
      rw [turn_length, hα]
      exact ENNReal.ofReal_le_ofReal (hcost i)
    · exact fun i ↦ singleton_sum (v := T.p ∘ n) hp hn d (idx i)
  cases e with
  | inr j =>
    apply seams (.inr j) Unit (fun _ ↦ j) (fun _ ↦ le_rfl)
    rw [Fintype.sum_unique]
    exact funext (singleton_code (m := T.p ∘ n) hp hn j)
  | inl e =>
    by_cases hb : edgeCost Z l (.inl e) < 1
    · have hs (i) := G.source_separates hν hw h₁ hY ⟨e,i⟩ hb
      choose b hrow using fun i ↦ G.signed_image hv ho ht hd (continuous_off hc) ⟨e,i⟩ (hs i)
      refine ⟨⟨Fin (G.circles e).count, inferInstance, fun i ↦ G.inside o ⟨e,i⟩,
        fun i ↦ turn (b i) (G.image (continuous_off hc) e i), fun i ↦ some ⟨e,i⟩,
        fun i ↦ Or.inr ⟨⟨e,i⟩,b i,rfl,rfl,hb,hs i,rfl,rfl⟩, ?_, ?_,
        hrow, G.inside_rows ho p n e hs⟩⟩
      · intro i j a hi hj
        exact Sigma.mk.inj_iff.mp (Option.some.inj (hi.trans hj.symm)) |>.2 |> eq_of_heq
      · intro i
        rw [turn_length]
        exact G.image_budget hν hw hc l ⟨e,i⟩
    · let U := Z.domain (depth e) (below e)
      let A := Finset.univ.filter fun i ↦ splitBy U (T.p (p i)) (T.p (n i))
      apply seams (.inl e) ↥A Subtype.val (fun i ↦ (hl i.val).trans (le_of_not_gt hb))
      rw [dualRow_domain Z]
      exact (Finset.sum_attach A (fun i ↦ seamCode {T.p (p i)} (T.p ∘ p) (T.p ∘ n))).trans
        (split_list_sum hp (m := T.p ∘ n) hn U)

end BKP.Coarea.Motion.Geometry

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

open BKP.Singular BKP.Intersection BKP.Coarea.Oriented BKP.Coarea.Motion

variable [Nonempty M] [CompactSpace M] {k l : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  [MeasurableSpace S.Capped] [BorelSpace S.Capped]

/-- 实际封帽面、实际树上的全部清单同时存在，极点的方向只选一次。 -/
theorem paper_candidates (hs : S.Framed) (ha : Seam.MaxSystem A) (ho : SurfaceOrientable M)
    (L : Labelling S k l) :
    letI := G.metric h
    ∀ {T : Terminals S.Capped (2*k)}, T.p = S.pole ∘ L.code →
      ∀ {Z : Construction T (G.treeMeasure h) (G.treeWeight h) S.poles} (E : Geometry Z),
        ∃ d : Fin k → Bool, ∀ o ∈ S.poles, ∀ e : Edge Z.a T.J k,
          Nonempty (E.Candidates S.radial_cont o firstSide secondSide L.alpha d (toll L) e) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  intro T ht Z E
  obtain ⟨vol,hne,hcont⟩ := G.orientable h ho
  have hv : Oriented.Orientation vol := ⟨hne,hcont⟩
  have hY : UnitSystole S.Capped :=
    (G.common h).unit ha riemannian_intrinsic (G.lift_all h hs F₂)
  have hp : T.p ∘ firstSide = L.plusPole := by
    rw [ht]
    exact funext fun i ↦ congrArg S.pole (L.code_first i)
  have hn : T.p ∘ secondSide = L.minusPole := by
    rw [ht]
    exact funext fun i ↦ congrArg S.pole (L.code_second i)
  have hr : range (Sum.elim (T.p ∘ firstSide) (T.p ∘ secondSide)) =
      (S.poles : Set S.Capped) := by rw [hp,hn,L.double_range ho]
  have hi : Injective (Sum.elim (T.p ∘ firstSide) (T.p ∘ secondSide)) := by
    rw [hp,hn]
    exact L.double_injective
  have hc := G.radial_control h hs
  have hρ : ContinuousOn S.radial (range (Sum.elim (T.p ∘ firstSide) (T.p ∘ secondSide)))ᶜ := by
    rw [hr]
    exact Geometry.continuous_off hc
  have ht₁ (i) : Polar.Traces S.radial ((T.p ∘ firstSide) i) (S.rimLoop (L.plus i)) := by
    rw [hp]
    exact G.traces h _
  have ht₂ (i) : Polar.Traces S.radial ((T.p ∘ secondSide) i) (S.rimLoop (L.minus i)) := by
    rw [hn]
    exact G.traces h _
  obtain ⟨d,hd⟩ := differences hv hi hρ (L.independent_integer ho ha.1)
    ht₁ ht₂ L.winds_plus L.winds_minus
  have hw (x) (hx : x ∉ S.poles) : 1 ≤ ENNReal.ofReal (S.poleWeight x) :=
    ENNReal.one_le_ofReal.mpr (S.poleWeight_ge_one hx)
  have hα (i) : (L.alpha i).2.length = ENNReal.ofReal (toll L i) :=
    (ENNReal.ofReal_toReal (L.dbl i).val.finite).symm
  have hsmall (i) : toll L i ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (ha.1.short _ (L.dbl i).property).le).trans_eq ENNReal.toReal_one
  exact ⟨d, fun _ hom e ↦ E.candidates hv hom rfl S.poleWeight_meas.ennreal_ofReal hw hc
    hY hr hi hd hsmall hα e⟩

end Comparison
end BKP.Tube.System
