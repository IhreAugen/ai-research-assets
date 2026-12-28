module

public import BKP.TreeProjection
public import BKP.Geodesic

/-!
# 固定的树、帽和投影三角片产生同一组模二闭测地线

此处使用 §4 的厚核闭路及其交数、剪开缝的局部交数、§3 产生的带权开域、
封帽和投影的局部数据。不给定拼接后的同调基、总交数矩阵或任何乘积界。
先用图消元证书选定并实现所有穿越圈，再在投影边界的同调和中选择分量，
最后逐条缩为同调类中的闭测地线。下游定理只针对归一化面积。
-/

@[expose] public noncomputable section

open MeasureTheory BKP.Singular BKP.Graph BKP.Lattice Matrix
open scoped Classical ENNReal

namespace BKP.Tree.Paired.Boundary

variable {k l q b : ℕ} {S : Type*} [MetricSpace S]

/-- 仅涉及厚核和原始缝的交数条件。厚核不要求有指定的辛基。 -/
structure CoreFacts (ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽)
    (ξ : Fin q → RingLoop S) (ζ : Fin l → RingLoop S) (α : Fin k → RingLoop S) : Prop where
  symmetric : ∀ u v, ω u v = ω v u
  nonsingular : (intersections ω (cls ∘ ξ)).det ≠ 0
  coreSide : ∀ i j, ω (cls (ξ i)) (cls (ζ j)) = 0
  sideSide : ∀ i j, ω (cls (ζ i)) (cls (ζ j)) = if i = j then 1 else 0
  coreSeam : ∀ i j, ω (cls (ξ i)) (cls (α j)) = 0
  sideSeam : ∀ i j, ω (cls (ζ i)) (cls (α j)) = 0
  seamSeam : ∀ i j, ω (cls (α i)) (cls (α j)) = 0

def first (ξ : Fin q → RingLoop S) (ζ : Fin l → RingLoop S) :
    Fin q ⊕ Fin l → H1 𝔽 S := Sum.elim (cls ∘ ξ) (cls ∘ ζ)

def rect {ι κ : Type*} (ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽)
    (u : ι → H1 𝔽 S) (v : κ → H1 𝔽 S) : Matrix ι κ 𝔽 :=
  Matrix.of fun i j ↦ ω (u i) (v j)

section Algebra

variable {ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}
  {ξ : Fin q → RingLoop S} {ζ : Fin l → RingLoop S} {α : Fin k → RingLoop S}
  (h : CoreFacts ω ξ ζ α)

include h

theorem CoreFacts.base_block :
    intersections ω (first ξ ζ) =
      Matrix.fromBlocks (intersections ω (cls ∘ ξ)) 0 0 (1 : Matrix (Fin l) (Fin l) 𝔽) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · exact h.coreSide i j
  · exact (h.symmetric _ _).trans (h.coreSide j i)
  · exact (h.sideSide i j).trans Matrix.one_apply.symm

theorem CoreFacts.glued_form (d g : Fin k → H1 𝔽 S)
    (hd : ∀ i, ∃ v : Fin k → 𝔽, d i = ∑ j, v j • cls (α j)) :
    intersections ω (Sum.elim (Sum.elim (first ξ ζ) d) g) =
      pairing (Matrix.fromBlocks (intersections ω (cls ∘ ξ)) 0 0
        (1 : Matrix (Fin l) (Fin l) 𝔽)) (rect ω (first ξ ζ) g) (rect ω (first ξ ζ) g)ᵀ
        (rect ω d g) (rect ω d g)ᵀ (intersections ω g) := by
  have orth (u : H1 𝔽 S) (hu : ∀ j, ω u (cls (α j)) = 0) (i : Fin k) :
      ω u (d i) = 0 := by
    obtain ⟨v, hv⟩ := hd i
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hu, smul_zero]
  have hbase (i : Fin q ⊕ Fin l) : ∀ j, ω (first ξ ζ i) (cls (α j)) = 0 := by
    rcases i with i | i
    · exact h.coreSeam i
    · exact h.sideSeam i
  have hd₀ (i : Fin k) : ∀ j, ω (d i) (cls (α j)) = 0 :=
    fun j ↦ (h.symmetric _ _).trans (orth _ (h.seamSeam j) i)
  rw [← h.base_block]
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  · rfl
  · exact orth _ (hbase i) j
  · rfl
  · exact (h.symmetric _ _).trans (orth _ (hbase j) i)
  · exact orth _ (hd₀ i) j
  · rfl
  · exact h.symmetric _ _
  · exact h.symmetric _ _
  · rfl

end Algebra


section Selection

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {T : Terminals X (2 * k)} {ν : Measure X} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {ξ : Fin q → RingLoop S} {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)}
  {L : Fin k → ℝ} {ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}
  (A : Projected Z p n D w π) (P : Output Z p n L)

/-- 每个标记只有一条实际代表被选择。这个选择同时给出同调基和逐项费用界。 -/
theorem Projected.select (hcore : CoreFacts ω ξ ζ α)
    (hb : 0 < b) (hr : q + l + 2 * k = b) (hrank : modTwoRank S = b)
    (Γ : Fin k → RingLoop S)
    (hinc : ∀ i e, ω (cls (Γ i)) (A.whole e) = if P.cycle i e = 0 then 0 else 1)
    (hcost : ∀ i a, (A.component (P.mark i) a).2.length.toReal ≤ edgeCost Z L (P.mark i)) :
    ∃ (f : ∀ i, Fin (A.number (P.mark i))) (B : Module.Basis (Blocks q l k) 𝔽 (H1 𝔽 S)),
      (∀ j, B j = Sum.elim (cls ∘ ξ) (Sum.elim (cls ∘ ζ)
        (Sum.elim (fun i ↦ cls (A.component (P.mark i) (f i))) (cls ∘ Γ))) j) ∧
      ∀ i, (A.component (P.mark i) (f i)).2.length.toReal ≤ edgeCost Z L (P.mark i) := by
  have : Module.Finite 𝔽 (H1 𝔽 S) := Module.finite_of_finrank_pos
    (show 0 < modTwoRank S from hrank.symm ▸ hb)
  have hcard : Module.finrank 𝔽 (H1 𝔽 S) = Fintype.card (Index (Fin q ⊕ Fin l) (Fin k)) :=
    hrank.trans ((card_blocks hr).symm.trans (Fintype.card_congr (fourOrder q l k)).symm)
  let β := fun i a ↦ cls (A.component (P.mark i) a)
  let d := fun i ↦ ∑ a, β i a
  have hd : ∀ i, ∃ v : Fin k → 𝔽, d i = ∑ j, v j • cls (α j) :=
    fun i ↦ ⟨dualRow p n (P.mark i), A.marked_row _⟩
  have hpair (i j : Fin k) : rect ω d (cls ∘ Γ) i j =
      if P.cycle j (P.mark i) = 0 then 0 else 1 := by
    have hi : d i = A.whole (P.mark i) := A.sum_components _
    change ω (d i) (cls (Γ j)) = _
    rw [hi, hcore.symmetric, hinc]
  have ht : (rect ω d (cls ∘ Γ))ᵀ.IsUpperTriangular := by
    intro i j hji
    rw [Matrix.transpose_apply, hpair, ite_eq_left (P.triangular j i hji)]
  have hdg : ∀ i, rect ω d (cls ∘ Γ) i i = 1 := by
    intro i
    rw [hpair, P.diag, ite_eq_right one_ne_zero]
  obtain ⟨f, B, hx, hy, hg, hc⟩ := choose_seam_classes hcard ω (first ξ ζ) β (cls ∘ Γ)
    (hcore.glued_form d _ hd) hcore.nonsingular ht hdg
    (fun i a ↦ (A.component (P.mark i) a).2.length.toReal)
    (fun i ↦ edgeCost Z L (P.mark i)) hcost
  exact ⟨f, B.reindex (fourOrder q l k), four_to_blocks B _ _ _ _ hx hy hg, hc⟩

end Selection


section Normalized

variable [CompactSpace S]

/-- 将已选闭路按完全相同的指标拼接，在面积 b 的度量上一起缩短。 -/
theorem normalized_from_selected
    (ξ : Fin q → RingLoop S) (ζ : Fin l → RingLoop S)
    (β Γ : Fin k → RingLoop S)
    (B : Module.Basis (Blocks q l k) 𝔽 (H1 𝔽 S))
    (hB : ∀ j, B j = Sum.elim (cls ∘ ξ) (Sum.elim (cls ∘ ζ)
      (Sum.elim (cls ∘ β) (cls ∘ Γ))) j)
    (hi : Intrinsic S)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ (y : S) (u : Path y y),
      u.length < ENNReal.ofReal r → loopClass 𝔽 u = 0)
    (hb : 0 < b) (hr : q + l + 2 * k = b) (ha : surfaceArea S = b)
    (hx : ∀ i, (ξ i).2.length ≠ ⊤) (hz : ∀ i, (ζ i).2.length ≠ ⊤)
    (hy : ∀ i, (β i).2.length ≠ ⊤) (hg : ∀ i, (Γ i).2.length ≠ ⊤)
    {H : ℝ} (hH : 32 * H ≤ 40 * (b : ℝ) + 17 * l)
    (hcore : ∑ i, (ξ i).2.length.toReal ≤ (32 * H + q) * BKP.L b + b * BKP.L b)
    (hside : ∀ i, (ζ i).2.length.toReal ≤ 1)
    (hpay : ∑ i, (β i).2.length.toReal * (Γ i).2.length.toReal ≤
      128 * (b : ℝ) * BKP.L b ^ 2) :
    HasShortBasis 𝔽 S b (64 * BKP.L b) := by
  let u : Blocks q l k → RingLoop S := Sum.elim ξ (Sum.elim ζ (Sum.elim β Γ))
  have hfin : ∀ i, (u i).2.length ≠ ⊤ := by
    rintro (i | i | i | i)
    · exact hx i
    · exact hz i
    · exact hy i
    · exact hg i
  have hclass : ∀ i, B i = loopClass 𝔽 (u i).2 := by
    intro i
    rw [hB]
    rcases i with i | i | i | i <;> rfl
  refine BKP.hasShortBasis_of_block_loops hi hloc hb hr (base := fun i ↦ (u i).1)
    (fun i ↦ (u i).2) hfin B hclass
    (Y := fun i ↦ (ξ i).2.length.toReal) (Z := fun i ↦ (ζ i).2.length.toReal)
    (D := fun i ↦ (β i).2.length.toReal) (G := fun i ↦ (Γ i).2.length.toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    hH hcore hside hpay ?_
  intro i
  rw [ha, div_self (by positivity : (b : ℝ) ≠ 0), Real.sqrt_one, one_mul]
  rcases i with i | i | i | i <;> exact le_rfl

end Normalized


section EndToEnd

variable [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  {X Y C V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MetricSpace V]
  {T : Terminals X (2 * k)} {ν : Measure X} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {ξ : Fin q → RingLoop S} {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)} {ρ : X → S}
  {L : Fin k → ℝ} {ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽}
  {f : X → ℝ≥0∞} {safe : Set S} {H : ℝ}

/-- 归一化度量上的条件式拼接。A 包含真实的穿孔三角片及投影边界，
G 给出边界的简单源圆，B 给出两度量间单帽比较。所需的局部数据独立于
图消元输出，故此定理内部直接产生证书和穿越圈，无须对最后所选的代表
再作几何假设。这里未由一般光滑曲面的公理构造这些上游数据。 -/
theorem normalized_from_local
    (A : Projected Z p n D w π) (G : Sources A ρ) (B : Caps T C V)
    (hform : CoreFacts ω ξ ζ α)
    (hi : Intrinsic S) (hX : Intrinsic X) (hV : Intrinsic V)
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
    (hp : ∀ j, B.circ (B.code (p j)) = L j)
    (hn : ∀ j, B.circ (B.code (n j)) = L j)
    (hd : B.DenseContacts)
    (hzero : ∀ u : S, ∀ r : Path u u, Set.range r ⊆ safe →
      ∀ j, ω (loopClass 𝔽 r) (cls (α j)) = 0)
    (hpush : ∀ η : ℝ, 0 < η → ∃ N : B.Nudge p n safe η,
      Caps.LocalReads N (readSeams ω (cls ∘ α)) (fun _ ↦ 1)) :
    HasShortBasis 𝔽 S b (64 * BKP.L b) := by
  obtain ⟨P⟩ := certificate Z p n hl
  obtain ⟨Γ, hlen, hinc, hpay⟩ := A.pairing B P ω hX hd hV hzero hpush hp hn hb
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

end EndToEnd

end BKP.Tree.Paired.Boundary
