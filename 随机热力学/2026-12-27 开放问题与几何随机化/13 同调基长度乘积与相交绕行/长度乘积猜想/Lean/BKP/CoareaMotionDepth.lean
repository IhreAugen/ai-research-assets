module

public import BKP.CoareaMotionStable

/-!
# 用同一扰动量保持有限深度树的全部横截性

在同一历史内，由尺度和标签组成一个约束指标。在同一点同时取等号的
不同约束必有不同标签，因而一般位置条件中的单射指标始终适用。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology Classical
open Set Filter Bundle Manifold BKP.Tree

namespace BKP.Coarea.Motion

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {m : ℕ} {M : Type*} {f : Fin m → M → ℝ} {R c t : ℝ} {s : Fin m → ℝ}
  {σ : Equiv.Perm (Fin m)} {a : ℕ → Fin m → Fin m} {j : ℕ} {i : Fin m}

/-- 一般位置的三标签检验。 -/
def tripleLabels (u v w : Fin m) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Fin 3 ↪ Fin m :=
  ⟨![u,v,w],by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (huv h).elim
    · exact (huw h).elim
    · exact (huv h.symm).elim
    · rfl
    · exact (hvw h).elim
    · exact (huw h.symm).elim
    · exact (hvw h.symm).elim
    · rfl⟩

theorem different_labels (hR : 0 < R) (ht : 0 < t)
    {q r : Index σ a j i} (hne : q ≠ r) {x : M}
    (hq : moved f c s q.1.2 x = t * radius R q.1.1)
    (hr : moved f c s r.1.2 x = t * radius R r.1.1) : q.1.2 ≠ r.1.2 := by
  intro he
  rw [he] at hq
  have hb := (radius_strictAnti hR).injective (mul_left_cancel₀ ht.ne' (hq.symm.trans hr))
  exact hne (Subtype.ext (Prod.ext (Fin.ext hb) he))

variable [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] {F : Finset M}

set_option backward.isDefEq.respectTransparency false in
theorem history_transverse (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hR : 0 < R) (ht : 0 < t) (hp : InPosition F f R c s t)
    (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :
    (history f R c s t σ a j i).Transverse F 0 := by
  let W := history f R c s t σ a j i
  have hq (q : Index σ a j i) (x : M) (h : W.gap q 0 x = 0) :=
    (initial q x).mp (W.gap_zero.mp h)
  constructor
  · intro q x h
    obtain ⟨hx,hx'⟩ := hp.single _ _ x (hq q x h)
    have hn : slope (f q.1.2) x ≠ 0 := fun he ↦ hx
      ((mfderiv J L₁ (f q.1.2) x).opNorm_zero_iff.mp he)
    exact ⟨smooth_adapted (hf q.1.2) hn,hx'⟩
  · intro q r hne x h h'
    have b := hq q x h
    have d := hq r x h'
    let e := twoLabels q.1.2 r.1.2 (different_labels hR ht hne b d)
    let n (u : Fin 2) := if u = 0 then (q.1.1 : ℕ) else (r.1.1 : ℕ)
    have he := hp.pair e n x (by intro v; fin_cases v; exact b; exact d)
    exact twoChart_of_pair (Sard.smooth_joint hf e) he
  · intro q r u hqr hqu hru x h h' h''
    have b := hq q x h
    have d := hq r x h'
    have g := hq u x h''
    let e := tripleLabels q.1.2 r.1.2 u.1.2 (different_labels hR ht hqr b d)
      (different_labels hR ht hqu b g) (different_labels hR ht hru d g)
    let n : Fin 3 → ℕ := ![q.1.1.val,r.1.1.val,u.1.1.val]
    exact hp.triple e n x (by intro v; fin_cases v; exact b; exact d; exact g)

variable [CompactSpace M]

/-- 对既定历史，同时覆盖所有相关层和所有终端。 -/
theorem finite_depth (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hR : 0 < R) (ht : 0 < t) (hp : InPosition F f R c s t)
    (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (N : ℕ) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ j ≤ N, ∀ i, (history f R c s t σ a j i).Transverse F δ := by
  have hall : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ j : Fin (N + 1), ∀ i,
      (history f R c s t σ a j i).Transverse F δ := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun i ↦ ?_
    let W := history f R c s t σ a j i
    apply W.transverse_stable (fun q ↦ (hf q.1.2).continuous) _
      (history_transverse hf hR ht hp σ a j i)
    intro q
    unfold W history
    dsimp only
    split <;> fun_prop
  filter_upwards [hall] with δ hδ j hj i
  exact hδ ⟨j,Nat.lt_succ_of_le hj⟩ i

end BKP.Coarea.Motion
