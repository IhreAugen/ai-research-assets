module
public import BKP.CapStretch

/-!
# 以领圈推移后的实际路径连接所有配对点

先连接极点，再用带端点费用的逐段换弧，把路径放回闭底面。
所有有限个端点对共用同一个推移。费用按原面上的弧长计算。
-/
@[expose] public noncomputable section
namespace BKP.Tree.Paired.Caps
open Set Function unitInterval Singular Manifold Bundle Filter
open scoped Topology ENNReal Classical ContDiff Bundle
variable {X M C : Type*} [MetricSpace X] [MetricSpace M] {m : ℕ}
  {T : Terminals X m} {B : Caps T C M} (R : Type) [CommRing R]

def gate (B : Caps T C M) (i : Fin m) : ↥B.base := ⟨B.matchPt i,B.rim_base _ (B.matchOn i)⟩

def expense (B : Caps T C M) (i j : Fin m) :=
  dist (T.p i) (T.p j) + B.half i + B.half j

theorem Rims.between (H : B.Rims) (ha : B.Approximates R) (hi : Intrinsic X)
    (i j : Fin m) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Path (B.gate i) (B.gate j),
      B.cost (q.map continuous_subtypeVal) ≤ ENNReal.ofReal (B.expense i j + ε) := by
  obtain ⟨p,hp⟩ := hi.path_lt (show dist (T.p i) (T.p j) <
    dist (T.p i) (T.p j) + ε / 2 by linarith)
  obtain ⟨r,_,hl,hf⟩ := ha p (ne_top_of_lt hp) (ε/2) (by positivity)
  obtain ⟨q,hq,hc,_⟩ := H.route R r hf (u := B.matchPt i) (v := B.matchPt j)
    (e := ENNReal.ofReal (B.half i)) (f := ENNReal.ofReal (B.half j))
    (Or.inr ⟨i,rfl,rfl,rfl⟩) (Or.inr ⟨j,rfl,rfl,rfl⟩)
  let v : Path (B.gate i) (B.gate j) :=
    ⟨⟨fun t => ⟨q t,hq (mem_range_self _)⟩,q.continuous.subtype_mk _⟩,
      Subtype.ext q.source,Subtype.ext q.target⟩
  refine ⟨v,hc.trans ?_⟩
  have h₁ := B.half_nonneg i
  have h₂ := B.half_nonneg j
  refine (add_le_add_left (add_le_add_right (hl.trans (add_le_add_left hp.le _)) _) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add h₁ (by positivity),← ENNReal.ofReal_add (by positivity) h₂]
  apply ENNReal.ofReal_le_ofReal
  unfold expense
  linarith

variable {U : Set M} {j : C(↥U,X)}

def Links (B : Caps T C M) (F : C(↥B.base,↥U)) (δ : ℝ) : Prop :=
  ∀ i j, ∃ q : Path (F (B.gate i)).val (F (B.gate j)).val,
    range q ⊆ U ∧ q.length ≤ ENNReal.ofReal (B.expense i j + δ)

theorem Rims.connections (H : B.Rims) (ha : B.Approximates R) (hi : Intrinsic X)
    {δ : ℝ} (hδ : 0 < δ) (j : C(↥U,X)) :
    ∃ r : ℝ, 1 < r ∧ ∀ F : C(↥B.base,↥U), B.Inset R j F r → B.Links F δ := by
  have hf : ∀ᶠ r in 𝓝[>] (1:ℝ), ∀ i j,
      r * (B.expense i j + δ/2) < B.expense i j + δ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro v
    have h : Continuous (fun r : ℝ => r * (B.expense i v + δ/2)) := by fun_prop
    exact (h.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r from self_mem_nhdsWithin).and hf).exists
  refine ⟨r,hr,?_⟩
  intro F hF i v
  obtain ⟨q,hq⟩ := H.between R ha hi i v (half_pos hδ)
  let m := q.map F.continuous
  refine ⟨m.map continuous_subtypeVal,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (m t).property
  change m.length ≤ _
  apply (hF.length q).trans
  apply (mul_le_mul_of_nonneg_left hq bot_le).trans
  rw [← ENNReal.ofReal_mul (zero_lt_one.trans hr).le]
  exact ENNReal.ofReal_le_ofReal (hr' i v).le

end BKP.Tree.Paired.Caps
