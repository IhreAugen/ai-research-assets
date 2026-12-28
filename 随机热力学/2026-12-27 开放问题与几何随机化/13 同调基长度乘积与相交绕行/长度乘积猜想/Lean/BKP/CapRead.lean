module
public import BKP.CapConnect

/-!
# 由闭底面的实际连接路径读取整张图

把连接路径与横弧组成 Corridors。只需验证避缝闭路读数为零，和任一
横弧沿避缝路径返回后读出相应单位向量。几何构造不必依赖消元顺序。
-/
@[expose] public noncomputable section

open BKP.Singular BKP.Graph MeasureTheory
open scoped Classical ENNReal
namespace BKP.Tree.Paired
variable {m k b : ℕ} {X M C : Type*} [MetricSpace X] [MetricSpace M]
  {T : Terminals X m} {p n : Fin k → Fin m} {l : Fin k → ℝ}
  {B : Caps T C M} {U : Set M} {F : C(↥B.base,↥U)} {δ : ℝ}

def Caps.Links.corridors (h : B.Links F δ) (hd : 0 < δ)
    (hp : ∀ j, B.circ (B.code (p j)) = l j) (hn : ∀ j, B.circ (B.code (n j)) = l j)
    (cross : ∀ i, Path (F (B.gate (p i))).val (F (B.gate (n i))).val)
    (hs : ∀ i, (cross i).length ≤ ENNReal.ofReal δ) :
    Corridors T p n l M δ where
  small := hd
  half := B.half
  nonneg := B.half_nonneg
  plus := fun i => by rw [Caps.half,hp]
  minus := fun i => by rw [Caps.half,hn]
  pos := fun i => (F (B.gate i)).val
  safe := U
  connector := h
  cross := cross
  short := hs

def Reads {R : Type} [CommRing R] (T : Terminals X m) (p n : Fin k → Fin m) (l : Fin k → ℝ)
    (ω : H1 R M →ₗ[R] (Fin k → R)) (sgn : Fin k → R) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : Corridors T p n l M δ,
    (∀ x : M, ∀ q : Path x x, Set.range q ⊆ A.safe → ω (loopClass R q) = 0) ∧
    ∀ j i, ω (loopClass R (A.single j)) i = if j = i then sgn i else 0




variable {S : Type*} [MeasurableSpace X]
  [MetricSpace S] {ν : Measure X} {T : Terminals X (2 * k)}
  {W : ℝ} {F : Finset X} {Z : Construction T ν W F}
  {p n : Fin k → Fin (2 * k)} {l : Fin k → ℝ}
  (P : Output Z p n l)

theorem read_from_corridors {R : Type} [CommRing R] (ω : H1 R S →ₗ[R] (Fin k → R))
    (sgn : Fin k → R) (hA : Reads T p n l ω sgn)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Γ : Fin k → RingLoop S,
      (∀ i, (Γ i).2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z l) (P.cycle i) + ε)) ∧
      (∀ i j, ω (loopClass R (Γ i).2) j = coefficient R (P.cycle i) j * sgn j) ∧
      ∀ D : Fin k → ℝ, (∀ i, D i ≤ edgeCost Z l (P.mark i)) →
        ∑ i, D i * (Γ i).2.length.toReal ≤ 128 * (b : ℝ) * L b ^ 2 := by
  obtain ⟨δ₀, hδ₀, hbudget⟩ := choose_tolerance P hb hl
  let δ := min δ₀ (ε / (2 * (k : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : 2 * (k : ℝ) * δ ≤ ε := by
    have h : δ * (2 * (k : ℝ) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith
  have hpay : 2 * (k : ℝ) * δ * (∑ i, edgeCost Z l (P.mark i)) ≤
      16 * (b : ℝ) * L b ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ edgeCost_nonneg Z hl _)).trans hbudget
  obtain ⟨A,hzero,hone⟩ := hA δ hδ
  obtain ⟨Q, hQ⟩ := realize_paid P A hb hr hw hw' hl hs hpay
  refine ⟨fun i ↦ ⟨(Q i).start, (Q i).path⟩, fun i ↦ ?_, fun i j ↦ ?_, hQ⟩
  · exact (Q i).length.trans (ENNReal.ofReal_le_ofReal (add_le_add_right he' _))
  · exact (Q i).read R ω sgn (vanishing A.safe R ω hzero) hone j

namespace Boundary

open MeasureTheory

variable {S X Y : Type*} [MetricSpace S] [TopologicalSpace Y]
    [MeasurableSpace X] [MetricSpace X]
  {k l b : ℕ} {ν : Measure X} {T : Terminals X (2 * k)} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)}
  {L : Fin k → ℝ} (A : Projected Z p n D w π) (P : Output Z p n L)

theorem Projected.read_pairing (ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽)
    (hA : Reads T p n L (readSeams ω (cls ∘ α)) (fun _ => 1))
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < L i) (hs : ∀ i, L i ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Γ : Fin k → RingLoop S,
      (∀ i, (Γ i).2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z L) (P.cycle i) + ε)) ∧
      (∀ i e, ω (cls (Γ i)) (A.whole e) = if P.cycle i e = 0 then 0 else 1) ∧
      ∀ d : Fin k → ℝ, (∀ i, d i ≤ edgeCost Z L (P.mark i)) →
        ∑ i, d i * (Γ i).2.length.toReal ≤ 128 * (b : ℝ) * BKP.L b ^ 2 := by
  obtain ⟨Γ, hlen, hread, hcost⟩ := read_from_corridors P (readSeams ω (cls ∘ α))
    (fun _ => 1) hA hb hr hw hw' hl hs he
  refine ⟨Γ, hlen, fun i e ↦ ?_, hcost⟩
  rw [A.eq_row, map_sum, ← edge_incidence (P.circuit i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  exact congrArg (fun z ↦ z * dualRow p n e j) ((hread i j).trans (mul_one _))

end Boundary

end BKP.Tree.Paired
