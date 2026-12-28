module
public import BKP.SignedDual
public import BKP.CapCrossings
public import BKP.CoareaPolarRows

/-!
# 实际短横弧的整数读数

给定体积形式，实际正侧到负侧的参考横弧在第 j 条缝上的读数为
管带坐标定向的符号。所有弦复用同一组符号。反向穿越时由链的负号计数。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
open BKP.Intersection BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open BKP.Coarea.Oriented
namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace M] [Nonempty M]

variable {A : Finset (Seam.Loop M)} {S : System A} {k l : ℕ}

namespace Labelling

variable (L : Labelling S k l) (V : SignedVolume M)

def direction (i : Fin k) := S.factorAt V (L.dbl i)

omit [CompactSpace M] [Nonempty M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] in
theorem direction_unit (i : Fin k) : L.direction V i = 1 ∨ L.direction V i = -1 :=
  S.factorAt_unit V _

theorem safe_integer {x : M} (q : Path x x) (hq : range q ⊆ Seam.space A) (i : Fin k) :
    V.form (loopClass ℤ q) (L.alphaZ i) = 0 := by
  change V.form (loopClass ℤ q) (loopClass ℤ (L.dbl i).val.path) = _
  rw [V.form_seam S (L.dbl i) (L.two i),S.seamRead_away _ _ ℤ q hq,mul_zero]

theorem single_integer {u : ℝ} (hu : u ∈ Ioo 0 S.width) (i : Fin k)
    (q : Path (S.rim (L.minus i) (0,u)) (S.rim (L.plus i) (0,u)))
    (hq : range q ⊆ Seam.space A) (j : Fin k) :
    V.form (loopClass ℤ ((S.normalArc (L.dbl i) (L.two i) hu).trans q)) (L.alphaZ j) =
      if i = j then L.direction V j else 0 := by
  have he := V.form_normal S (L.dbl i) (L.two i) hu q hq (L.dbl j) (L.two j)
  simp only [L.dbl_inj.eq_iff] at he
  exact he

end Labelling

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  (hs : S.Framed) (L : Labelling S k l)
  {T : letI := G.metric h
       Terminals S.Capped (2*k)}
  (ht : letI := G.metric h
       T.p = S.pole ∘ L.code)

include hs ht in
theorem reads_integer (V : SignedVolume M) :
    letI := G.metric h
    Reads T firstSide secondSide (toll L)
      (readSeams V.form L.alphaZ) (L.direction V) := by
  let _ := G.metric h
  apply G.crossing_data h hs L ht
  · exact fun _ q hq => funext (L.safe_integer V q hq)
  exact fun hu i q hq j => L.single_integer V hu i q hq j

end Comparison

end BKP.Tube.System

namespace BKP.Tree.Paired

open BKP.Graph
local notation "J₀" => 𝓘(ℝ, Plane)
variable {k b : ℕ} {X M : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace M]
  [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [CompactSpace M] [Nonempty M]
  {ν : Measure X} {T : Terminals X (2*k)} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2*k)} {l : Fin k → ℝ}
  (Q : Output Z p n l) (V : SignedVolume M) (α : Fin k → RingLoop M)
  (sgn : Fin k → ℤ)

def chordInteger : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => coefficient ℤ (Q.cycle i) j

theorem chordInteger_apply (i j : Fin k) :
    (chordInteger Q i j : ℚ) = Q.cycle i (chord Z.a T.J k j) :=
  coefficient_int (Q.circuit i).signs j

theorem chordInteger_unit : IsUnit (chordInteger Q) := by
  obtain ⟨C,hc,hq,_⟩ := integral_and_triangular p n Q
  have he : chordInteger Q = C :=
    Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((chordInteger_apply Q i j).trans (hq i j).symm)
  exact he.symm ▸ hc

/-- 有序配对矩阵的行是第一条圈的指标，列是第二条圈的指标。 -/
def crossMatrix (Γ α : Fin k → RingLoop M) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => V.form (clsZ (Γ i)) (clsZ (α j))

theorem crossMatrix_skew (Γ : Fin k → RingLoop M) :
    crossMatrix V Γ α = -(crossMatrix V α Γ).transpose := by
  ext i j
  exact V.skew _ _

theorem crossMatrix_rows {β : Fin k → RingLoop M} {fee : Fin k → ℝ}
    (H : IntegralRows α β fee) (Γ : Fin k → RingLoop M) :
    crossMatrix V Γ β = crossMatrix V Γ α * H.C.transpose := by
  ext i j
  simp only [crossMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,H.row,
    map_sum,map_smul,smul_eq_mul,mul_comm]

theorem crossMatrix_rows_unit {β : Fin k → RingLoop M} {fee : Fin k → ℝ}
    (H : IntegralRows α β fee) (Γ : Fin k → RingLoop M)
    (h : IsUnit (crossMatrix V Γ α)) : IsUnit (crossMatrix V Γ β) := by
  rw [crossMatrix_rows V α H Γ]
  exact h.mul ((Matrix.isUnit_transpose _).mpr H.unit)

/-- 整数穿越族。单条闭路的长度、全部有向交数和任意允许费用的总预算
对同一组实际闭路同时成立。 -/
structure SignedPassage (b : ℕ) (ε : ℝ) (Γ : Fin k → RingLoop M) : Prop where
  length : ∀ i, (Γ i).2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z l) (Q.cycle i) + ε)
  read : ∀ i j, V.form (clsZ (Γ i)) (clsZ (α j)) = coefficient ℤ (Q.cycle i) j * sgn j
  sign_unit : ∀ j, sgn j = 1 ∨ sgn j = -1
  budget : ∀ D : Fin k → ℝ, (∀ i, D i ≤ edgeCost Z l (Q.mark i)) →
      ∑ i, D i * (Γ i).2.length.toReal ≤ 128 * (b : ℝ) * BKP.L b ^ 2

theorem passage_of_reads
    (hA : Reads T p n l (readSeams V.form (clsZ ∘ α)) sgn)
    (hsgn : ∀ j, sgn j = 1 ∨ sgn j = -1)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Γ, SignedPassage Q V α sgn b ε Γ := by
  obtain ⟨Γ,h₁,h₂,h₃⟩ := read_from_corridors Q _ _ hA hb hr hw hw' hl hs he
  exact ⟨Γ,h₁,h₂,hsgn,h₃⟩

namespace SignedPassage
variable {Q V α sgn} {ε : ℝ} {Γ : Fin k → RingLoop M}
  (H : SignedPassage Q V α sgn b ε Γ)

include H

theorem matrix_eq : crossMatrix V Γ α = chordInteger Q * Matrix.diagonal sgn := by
  ext i j
  rw [Matrix.mul_diagonal]
  exact H.read i j

theorem matrix_unit : IsUnit (crossMatrix V Γ α) := by
  rw [H.matrix_eq]
  apply (chordInteger_unit Q).mul
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro i
  rcases H.sign_unit i with h|h <;> simp [h]

theorem projected_eq {β : Fin k → RingLoop M} {fee : Fin k → ℝ} (R : IntegralRows α β fee) :
    crossMatrix V Γ β = chordInteger Q * Matrix.diagonal sgn * R.C.transpose := by
  rw [crossMatrix_rows V α R Γ,H.matrix_eq]

theorem projected_unit {β : Fin k → RingLoop M} {fee : Fin k → ℝ} (R : IntegralRows α β fee) :
    IsUnit (crossMatrix V Γ β) :=
  crossMatrix_rows_unit V α R Γ H.matrix_unit

theorem projected_reverse {β : Fin k → RingLoop M} {fee : Fin k → ℝ} (R : IntegralRows α β fee) :
    IsUnit (crossMatrix V β Γ) := by
  rw [crossMatrix_skew]
  exact ((Matrix.isUnit_transpose _).mpr (H.projected_unit R)).neg

theorem projected_budget {β : Fin k → RingLoop M}
    (R : IntegralRows α β (edgeCost Z l ∘ Q.mark)) (hl : ∀ i, 0 < l i) :
    ∑ i, (β i).2.length.toReal * (Γ i).2.length.toReal ≤
      128 * (b : ℝ) * BKP.L b ^ 2 :=
  H.budget (fun i => (β i).2.length.toReal) (R.bound (fun i => edgeCost_nonneg Z hl (Q.mark i)))

theorem finite (i : Fin k) : (Γ i).2.length ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.length i)

end SignedPassage
end BKP.Tree.Paired
