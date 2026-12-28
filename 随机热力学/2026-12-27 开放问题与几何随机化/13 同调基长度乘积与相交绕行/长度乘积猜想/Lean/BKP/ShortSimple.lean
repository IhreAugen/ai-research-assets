module

public import BKP.SurfaceThick

/-!
# 用光滑单圈检查同调收缩长度

对任意正阈值，只要一个非零模二类有短于该阈值的连续闭路代表，
就能找到某个非零类的光滑嵌入圆也短于阈值。分解后的那一个类
可以与原类不同。任意短圈存在的判据正好不需要它们相同。
-/

@[expose] public noncomputable section
namespace BKP
open Set MeasureTheory Metric Filter Manifold Bundle unitInterval
open scoped ENNReal Topology NNReal ContDiff Bundle

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

open Singular Rounding

namespace Seam
variable [CompactSpace M]

theorem short_simple {r : ℝ} (hr : 0 < r) {x : M} (p : Path x x)
    (hn : loopClass F₂ p ≠ 0) (hp : p.length < ENNReal.ofReal r) :
    ∃ c : Loop M, cls c ≠ 0 ∧ c.path.length < ENNReal.ofReal r := by
  let g : M → ↥(univ : Set M) := fun y => ⟨y,mem_univ y⟩
  have hg : Continuous g := continuous_id.subtype_mk _
  let q := p.map hg
  have hf := (hp.trans ENNReal.ofReal_lt_top).ne
  have hd : p.length.toReal < r := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hp
  let ε := (r - p.length.toReal)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n,c,he,hl⟩ := surface_simple_loops (Diagonal.diagonal_smooth M)
    isOpen_univ q hf hε
  have hsum : ∑ i, cls (liftLoop (c i)) = loopClass F₂ p := by
    have h := congrArg (induced F₂ (into (univ : Set M))) he
    rw [map_sum,induced_loop] at h
    simp_rw [induced_loop] at h
    exact h
  have hsl : q.length + ENNReal.ofReal ε < ENNReal.ofReal r := by
    change p.length + ENNReal.ofReal ε < _
    conv_lhs => lhs; rw [← ENNReal.ofReal_toReal hf]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,ENNReal.ofReal_lt_ofReal_iff hr]
    unfold ε
    linarith
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hn :
    ∑ i, cls (liftLoop (c i)) ≠ 0)
  refine ⟨liftLoop (c i),hi,?_⟩
  exact (Finset.single_le_sum (f := fun k => (c k).path.length) (fun k _ => bot_le)
    (Finset.mem_univ i)).trans_lt (hl.trans_lt hsl)

end Seam

variable [CompactSpace M] [ConnectedSpace M]

/-- 只检查光滑单圈的版本。 -/
theorem thick_of_simple (hb : 0 < modTwoRank M)
    (hs : ∀ c : Seam.Loop M, Seam.cls c ≠ 0 →
      ENNReal.ofReal (Real.sqrt (surfaceArea M / modTwoRank M)) ≤ c.path.length) :
    HasShortBasis F₂ M (modTwoRank M) (33 * L (modTwoRank M)) := by
  apply thick_surface hb
  intro x p hn
  by_contra! hp
  have ha := surfaceArea_pos (M := M)
  obtain ⟨c,hc,hl⟩ := Seam.short_simple (by positivity) p hn hp
  exact hl.not_ge (hs c hc)

/-- 原证明中两类切缝的数目同时为零时，全部结论直接在原曲面内成立。 -/
theorem thick_of_empty_maximal (hb : 0 < modTwoRank M)
    (ha : surfaceArea M = (modTwoRank M : ℝ))
    (h : Seam.MaxSystem (∅ : Finset (Seam.Loop M))) :
    HasShortBasis F₂ M (modTwoRank M) (33 * L (modTwoRank M)) := by
  apply thick_of_simple hb
  intro c hc
  rw [ha,div_self (show (modTwoRank M : ℝ) ≠ 0 by positivity),Real.sqrt_one,ENNReal.ofReal_one]
  by_contra! hl
  have he := h.contains hl (by simp [Seam.space,Seam.removed])
  exact hc (by simpa [Seam.span] using he)

end BKP
