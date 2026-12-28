module

public import BKP.CoareaPolarRows

/-!
# 所选层状域的整数投影

将极点差公式用于单个所围域。有限费用下的积分长度估计
直接来自同一树边的全部参数圆，不以同调代表的最短长度代替。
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

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X] [ChartedSpace Plane S] in
theorem signed_image (hv : Orientation vol) (ho : o ∈ F)
    (ht : range (Sum.elim (T.p ∘ p) (T.p ∘ n)) = (F : Set X))
    {h : ContinuousOn ρ (range (Sum.elim (T.p ∘ p) (T.p ∘ n)))ᶜ}
    (hd : Differences vol (T.p ∘ p) (T.p ∘ n) ρ h α d)
    (hr : ContinuousOn ρ (F : Set X)ᶜ)
    (i : G.CircleIndex) (hn : ¬ IsConnected (G.traceOf i)ᶜ) :
    ∃ b : Bool, clsZ (turn b (G.image hr i.1 i.2)) =
      ∑ j, (bit (G.inside o i) (T.p (p j)) - bit (G.inside o i) (T.p (n j))) •
        (sign (d j) • clsZ (α j)) := by
  have H := G.good_inside hv ho i hn
  let A := G.oneBoundary ho i hn
  have he : frontier (G.inside o i) ⊆ (range (Sum.elim (T.p ∘ p) (T.p ∘ n)))ᶜ := by
    rw [ht,(G.domain_inside ho i hn).2.1]
    exact G.avoids i.1 i.2
  have ha := hd _ H A he
  refine ⟨H.spin A (),?_⟩
  rw [clsZ_turn]
  refine Eq.trans ?_ ha
  change _ = ∑ j : Unit, sign (H.spin A j) • loopClass ℤ (A.mapped (h.mono he) j).2
  rw [Fintype.sum_unique]
  rfl

omit [IsManifold J ∞ X] [CompactSpace X] [SecondCountableTopology X]
  [Nonempty X] [PreconnectedSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X] [ChartedSpace Plane S] in
theorem image_budget (hν : ν = weighted w) (hw : Measurable w) (hc : ∀ x ∉ F, ControlAt ρ w x)
    (l : Fin k → ℝ) (i : G.CircleIndex) :
    (G.image (continuous_off hc) i.1 i.2).2.length ≤
      ENNReal.ofReal (edgeCost Z l (.inl i.1)) := by
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  have hh := G.image_length hw hc i.1
  rw [← hν] at hh
  exact ((Finset.single_le_sum (f := fun j ↦ (G.image (continuous_off hc) i.1 j).2.length)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i.2)).trans hh).trans
      (ENNReal.ofReal_toReal (Z.perimeter_finite (below_mem i.1))).symm.le

omit [ChartedSpace Plane S] in
include G in
theorem integral_selection (hv : Orientation vol) (ho : o ∈ F)
    (hν : ν = weighted w) (hw : Measurable w) (h₁ : ∀ x ∉ F, 1 ≤ w x)
    (hc : ∀ x ∉ F, ControlAt ρ w x) (hY : UnitSystole X)
    (ht : range (Sum.elim (T.p ∘ p) (T.p ∘ n)) = (F : Set X))
    (hi : Injective (Sum.elim (T.p ∘ p) (T.p ∘ n)))
    {h : ContinuousOn ρ (range (Sum.elim (T.p ∘ p) (T.p ∘ n)))ᶜ}
    (hd : Differences vol (T.p ∘ p) (T.p ∘ n) ρ h α d)
    (hl : ∀ i, l i ≤ 1) (hα : ∀ i, (α i).2.length = ENNReal.ofReal (l i)) (P : Output Z p n l) :
    ∃ β, Nonempty (IntegralRows α β (edgeCost Z l ∘ P.mark)) := by
  have hp : Injective (T.p ∘ p) := fun _ _ he ↦ Sum.inl.inj (hi he)
  have hn (j i) : T.p (n j) ≠ T.p (p i) :=
    fun he ↦ Sum.inr_ne_inl (hi (a₁ := .inr j) (a₂ := .inl i) he)
  obtain ⟨D,H,_,hu⟩ := G.select_laminar ho hp hn hl hν hw h₁ hY P
  have hrow (i) : ∃ q : RingLoop S,
      clsZ q = ∑ j, (bit (D i) (T.p (p j)) - bit (D i) (T.p (n j))) •
        (sign (d j) • clsZ (α j)) ∧ q.2.length ≤ ENNReal.ofReal (edgeCost Z l (P.mark i)) := by
    rcases H i with ⟨j,hj,he⟩|⟨a,ha,he,hb⟩
    · rw [hj]
      exact ⟨turn (d j) (α j),singleton_sum (v := T.p ∘ n) hp hn d j,
        by rw [turn_length,hα]; exact ENNReal.ofReal_le_ofReal he⟩
    rw [ha,he]
    rw [he] at hb
    have hsep := G.source_separates hν hw h₁ hY a hb
    obtain ⟨b,hb'⟩ := G.signed_image hv ho ht hd (continuous_off hc) a hsep
    exact ⟨_,hb',by rw [turn_length]; exact G.image_budget hν hw hc l a⟩
  choose β hr hb using hrow
  exact ⟨β,⟨IntegralRows.of_signed hu d hr hb⟩⟩

end BKP.Coarea.Motion.Geometry
