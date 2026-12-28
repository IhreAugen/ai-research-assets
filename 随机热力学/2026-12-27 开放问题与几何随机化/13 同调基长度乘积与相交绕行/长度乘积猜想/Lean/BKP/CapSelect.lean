module

public import BKP.CapRead

/-!
# 把实际穿缝读数代入四块基的选择

没有双侧缝时，直接在空的穿缝指标上应用同一分块行列式。
有双侧缝时，使用有预算的实际连接路径，无需在粘合后的原曲面上
对重合点作单值推移。
-/

@[expose] public noncomputable section

open MeasureTheory BKP.Singular BKP.Graph BKP.Lattice Matrix
open scoped Classical ENNReal

namespace BKP.Tree.Paired.Boundary

variable {k l q b : ℕ} {S : Type*} [MetricSpace S]

section EndToEnd

variable [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y]
  {T : Terminals X (2 * k)} {ν : Measure X} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {ξ : Fin q → RingLoop S} {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)} {ρ : X → S}
  {L : Fin k → ℝ} {ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}
  {f : X → ℝ≥0∞} {H : ℝ}

theorem normalized_from_reads
    (A : Projected Z p n D w π) (G : Sources A ρ)
    (hform : CoreFacts ω ξ ζ α)
    (hi : Intrinsic S)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : S) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass 𝔽 u = 0)
    (hb : 0 < b) (hr : q + l + 2 * k = b) (hrank : modTwoRank S = b)
    (ha : surfaceArea S = b)
    (hH : 32 * H ≤ 40 * (b : ℝ) + 17 * l)
    (hx : ∀ i, (ξ i).2.length ≠ ⊤)
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * H + q) * BKP.L b + b * BKP.L b)
    (hside : ∀ i, (ζ i).2.length ≤ 1)
    (hl : ∀ i, 0 < L i) (hs : ∀ i, L i ≤ 1)
    (hα : ∀ j, (α j).2.length = ENNReal.ofReal (L j))
    (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hν : ν = weighted f) (hf : Measurable f)
    (hc : ∀ x ∉ F, ControlAt ρ f x)
    (hread : Reads T p n L (readSeams ω (cls ∘ α)) (fun _ => 1)) :
    HasShortBasis 𝔽 S b (64 * BKP.L b) := by
  obtain ⟨P⟩ := certificate Z p n hl
  obtain ⟨Γ, hlen, hinc, hpay⟩ := A.read_pairing P ω hread hb
    (by omega) hw hw' hl hs (ε := 1) zero_lt_one
  have hcand := G.component_bound hν hf hc hl hα
  obtain ⟨a, basis, hB, hcost⟩ := A.select P hform hb hr hrank Γ hinc
    (fun i j ↦ (hcand (P.mark i) j).2)
  let β := fun i ↦ A.component (P.mark i) (a i)
  have hfinite : ∀ i, (β i).2.length ≠ ⊤ := fun i ↦ (hcand _ _).1
  have hg : ∀ i, (Γ i).2.length ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlen i)
  have hz : ∀ i, (ζ i).2.length ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hside i)
  have hreal : ∀ i, (ζ i).2.length.toReal ≤ 1 :=
    fun i ↦ (ENNReal.toReal_mono ENNReal.one_ne_top (hside i)).trans ENNReal.toReal_one.le
  exact normalized_from_selected ξ ζ β Γ basis hB hi hloc hb hr ha hx hz hfinite hg
    hH hcore hreal (hpay (fun i ↦ (β i).2.length.toReal) hcost)

omit [MeasurableSpace S] [BorelSpace S] in
theorem normalized_without_pairs (hk : k = 0)
    (hform : CoreFacts ω ξ ζ α)
    (hi : Intrinsic S)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : S) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass 𝔽 u = 0)
    (hb : 0 < b) (hr : q + l + 2 * k = b) (hrank : modTwoRank S = b)
    (ha : surfaceArea S = b)
    (hH : 32 * H ≤ 40 * (b : ℝ) + 17 * l)
    (hx : ∀ i, (ξ i).2.length ≠ ⊤)
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * H + q) * BKP.L b + b * BKP.L b)
    (hside : ∀ i, (ζ i).2.length ≤ 1) :
    HasShortBasis 𝔽 S b (64 * BKP.L b) := by
  subst k
  have : Module.Finite 𝔽 (H1 𝔽 S) := Module.finite_of_finrank_pos
    (show 0 < modTwoRank S from hrank.symm ▸ hb)
  have hcard : Module.finrank 𝔽 (H1 𝔽 S) = Fintype.card (Index (Fin q ⊕ Fin l) (Fin 0)) :=
    hrank.trans ((card_blocks hr).symm.trans (Fintype.card_congr (fourOrder q l 0)).symm)
  let β := fun i (_ : Unit) => cls (α i)
  let d := fun i => ∑ a, β i a
  have hd : ∀ i, ∃ v : Fin 0 → 𝔽, d i = ∑ j, v j • cls (α j) := fun i => i.elim0
  obtain ⟨_,B,hu,hv,hw,_⟩ := choose_seam_classes hcard ω (first ξ ζ) β (cls ∘ α)
    (hform.glued_form d _ hd) hform.nonsingular (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ => 0) (fun _ => 0) (fun i => i.elim0)
  have hz : ∀ i, (ζ i).2.length ≠ ⊤ :=
    fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hside i)
  have hreal : ∀ i, (ζ i).2.length.toReal ≤ 1 :=
    fun i => (ENNReal.toReal_mono ENNReal.one_ne_top (hside i)).trans ENNReal.toReal_one.le
  refine normalized_from_selected ξ ζ α α (B.reindex (fourOrder q l 0))
    (four_to_blocks B _ _ _ _ hu hv hw) hi hloc hb hr ha hx hz (fun i => i.elim0)
    (fun i => i.elim0) hH hcore hreal ?_
  rw [Fintype.sum_empty]
  positivity

end EndToEnd

end BKP.Tree.Paired.Boundary
