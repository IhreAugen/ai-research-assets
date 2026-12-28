module

public import BKP.CappedCore
public import BKP.CoareaPolarLabels

/-!
# 展开稿 §1 方案中的独立数值估计

这里分别核对提升之前的闭路、任意小的总提升误差、单侧缝长度和图的两项费用。
厚核可以是零秩。所用的是单位收缩长度定理和短缝构造，无需主定理。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Manifold Bundle Singular BKP.Tree BKP.Tree.Paired MeasureTheory
open scoped ContDiff Bundle ENNReal Classical

variable {q b k l : ℕ}

theorem conversion (hb : 2 ≤ b) :
    64 * L b ≤ (128 / Real.log 2) * Real.log (b:ℝ) ∧
    (128 / Real.log 2) * Real.log (b:ℝ) < 185 * Real.log (b:ℝ) := by
  have h : Real.log 2 ≤ Real.log (b:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have ht := log_two_pos
  have h₁ : 128 / Real.log 2 < 185 :=
    (div_lt_iff₀ ht).mpr (by linarith [Real.log_two_gt_d9])
  refine ⟨?_,mul_lt_mul_of_pos_right h₁ (ht.trans_le h)⟩
  rw [L_eq (by omega : 0 < b)]
  field_simp
  linarith

/-- 只在正秩处对 q 调用对数单调性，零秩的闭路族为空。 -/
theorem core_payment (hb : 0 < b) (hq : q ≤ b) {H : ℝ} (h₀ : 0 ≤ H)
    (hH : 32 * H ≤ 40 * (b:ℝ) + 17 * l) :
    (32 * H + q) * L q ≤ (40 * (b:ℝ) + 17 * l + q) * L b := by
  have hL := L_pos hb
  rcases Nat.eq_zero_or_pos q with h|h
  · rw [h,show L 0 = 0 from by simp [L],mul_zero]
    positivity
  exact (mul_le_mul_of_nonneg_left (L_mono h hq) (by positivity : 0 ≤ 32 * H + q)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hH _) hL.le)

local notation "J" => 𝓘(ℝ, Plane)

section Core
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [ChartedSpace Plane Y] [IsManifold J ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun y : Y ↦ TangentSpace J y)]
  [IsRiemannianManifold J Y]

/-- 封帽曲面本身的 q 个闭路总长界，不含提升误差。 -/
theorem before_lifting (hb : 0 < b) (hq : modTwoRank Y ≤ b)
    (hH : 32 * surfaceArea Y ≤ 40 * (b:ℝ) + 17 * l) (hs : UnitSystole Y) :
    LoopBasisWithin Y (modTwoRank Y)
      ((40 * (b:ℝ) + 17 * l + modTwoRank Y) * L b) := by
  rcases Nat.eq_zero_or_pos (modTwoRank Y) with h|h
  · let _ : IsEmpty (Fin (modTwoRank Y)) := Fin.isEmpty_iff.mpr h
    let _ : Module.Finite F₂ (H1 F₂ Y) := surface_H1_finite F₂
    refine ⟨isEmptyElim,fun i ↦ isEmptyElim i,Module.finBasis F₂ (H1 F₂ Y),
      fun i ↦ isEmptyElim i,?_⟩
    rw [Fintype.sum_empty]
    exact bot_le
  obtain ⟨x,p,B,hB,hp⟩ := surface_core hs h
  exact ⟨x,p,B,hB,hp.trans
    (ENNReal.ofReal_le_ofReal (core_payment hb hq surfaceArea_pos.le hH))⟩

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {A : Finset (Seam.Loop M)}

/-- 各闭路共同使用一个任意小的总提升误差。 -/
theorem after_lifting {j : C(↥(Seam.space A),Y)}
    (hb : 0 < b) (hq : modTwoRank Y ≤ b)
    (hH : 32 * surfaceArea Y ≤ 40 * (b:ℝ) + 17 * l)
    (hs : UnitSystole Y) (hl : Seam.Lifts j F₂) {τ : ℝ} (ht : 0 < τ) :
    Nonempty (Seam.Lifted A j F₂ (modTwoRank Y)
      ((40 * (b:ℝ) + 17 * l + modTwoRank Y) * L b + τ)) := by
  rcases Nat.eq_zero_or_pos (modTwoRank Y) with h|h
  · let _ : IsEmpty (Fin (modTwoRank Y)) := Fin.isEmpty_iff.mpr h
    let _ : Module.Finite F₂ (H1 F₂ Y) := surface_H1_finite F₂
    refine ⟨⟨isEmptyElim,fun i ↦ isEmptyElim i,Module.finBasis F₂ (H1 F₂ Y),
      fun i ↦ isEmptyElim i,fun i ↦ isEmptyElim i,?_⟩⟩
    rw [Fintype.sum_empty]
    have hL := L_pos hb
    positivity
  obtain ⟨x,p,B,hB,hp⟩ := before_lifting hb hq hH hs
  have hL := L_pos hb
  exact hl.family h x p B hB (by positivity) hp ht

/-- 单侧缝总长，直接使用原曲面的路径长度。 -/
theorem one_sided {S : Tube.System A} (D : S.Labelling k l) (h : Seam.Admissible A) :
    ∑ i, (D.zeta i).2.length ≤ (l : ℝ≥0∞) := by
  calc
    _ ≤ ∑ _ : Fin l, (1:ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ ↦ (h.short _ (D.sgl i).property).le
    _ = _ := by simp

end Core

/-- 保留同一张图、同一组标记，分别给出两项费用。 -/
theorem simultaneous {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {T : Terminals X (2*k)} {ν : Measure X} {W : ℝ} {F : Finset X}
    (Z : Construction T ν W F) (p n : Fin k → Fin (2*k))
    (hb : 0 < b) (hr : 2*k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21/10 * (b:ℝ))
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) (hs : ∀ i, d i ≤ 1) :
    Module.finrank ℤ (graph Z.a T.J p n).cyclesZ = k ∧
    ∑ e, edgeLen Z d e * edgeCost Z d e ≤ 56 * (b:ℝ) * L b ∧
    ∃ P : Output Z p n d, (∀ i, (graph Z.a T.J p n).SimpleCycle (Graph.edges (P.cycle i))) ∧
      Function.Injective P.mark ∧
      ∑ i, Graph.length (edgeLen Z d) (P.cycle i) * edgeCost Z d (P.mark i) ≤
        112 * (b:ℝ) * L b ^ 2 := by
  obtain ⟨P⟩ := certificate Z p n hd
  exact ⟨graph_rank_int ..,cost_bound Z hb hr hw hw' hd hs,
    P,P.simple,P.distinct,paid_cycles Z P hb hr hw hw' hd hs⟩

end BKP.PaperTree
