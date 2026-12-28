module

public import BKP.Geodesic
public import BKP.CoareaPullback
public import BKP.CoareaIso
public import BKP.Local

/-!
# 有限接触折线的拼接与齐次长度界

固定端点与系数环，以每小段任意的加法误差拼合有限接触的替换。允许端点本身位于障碍。
-/

@[expose] public noncomputable section

namespace BKP.Contact

open Set Filter unitInterval Singular Manifold Bundle Metric Coarea
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal


variable {X : Type*} [MetricSpace X] {x y z : X} {F : Set X} {K : ℝ≥0∞}
  {R : Type*} [CommRing R]

/-- 计数的是参数。多次回访同一点也必须只有有限多个时刻。 -/
def FiniteHits (F : Set X) (p : Path x y) : Prop := {t | p t ∈ F}.Finite

theorem FiniteHits.trans {p : Path x y} {q : Path y z}
    (hp : FiniteHits F p) (hq : FiniteHits F q) : FiniteHits F (p.trans q) := by
  have hf : {t : I | 2*(t:ℝ) ∈ Subtype.val '' {s | p s ∈ F}}.Finite := by
    apply (Set.Finite.image Subtype.val hp).preimage
    intro t _ u _ h
    exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)
  have hg : {t : I | 2*(t:ℝ)-1 ∈ Subtype.val '' {s | q s ∈ F}}.Finite := by
    apply (Set.Finite.image Subtype.val hq).preimage
    intro t _ u _ h
    exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (sub_left_inj.mp h))
  refine (hf.union hg).subset ?_
  intro t ht
  change (p.trans q) t ∈ F at ht
  rw [Path.trans_apply] at ht
  split at ht
  · exact Or.inl ⟨_,ht,rfl⟩
  exact Or.inr ⟨_,ht,rfl⟩

/-- 允许任意小的加法误差，乘法常数 K 在各段相同。 -/
def Piece (R : Type*) [CommRing R] (F : Set X) (K : ℝ≥0∞) (p : Path x y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Path x y,
    edge R q.toContinuousMap = edge R p.toContinuousMap ∧
    q.length ≤ K * p.length + ENNReal.ofReal ε ∧ FiniteHits F q

theorem Piece.join (p : Path x y) {a b c : I} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h : Piece R F K (p.subpath a b)) (k : Piece R F K (p.subpath b c)) :
    Piece R F K (p.subpath a c) := by
  intro ε hε
  obtain ⟨q,hq,hl,hs⟩ := h (ε/2) (by positivity)
  obtain ⟨r,hr,hm,ht⟩ := k (ε/2) (by positivity)
  refine ⟨q.trans r,?_,?_,hs.trans ht⟩
  · rw [Singular.join,hq,hr,split_path]
  rw [Path.length_trans]
  apply (add_le_add hl hm).trans
  rw [add_add_add_comm,← mul_add,subpath_add p h₁ h₂,
    ← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- 局部替换性质在整个参数区间上成立。即使某些分点重合也直接对零长段使用局部性质。 -/
theorem Piece.of_local (h : ∀ u : X, ∃ V : Set X, IsOpen V ∧ u ∈ V ∧
    ∀ {a b : X} (p : Path a b), (∀ s, p s ∈ V) → Piece R F K p)
    (p : Path x y) : Piece R F K p := by
  choose U ho hu hs using h
  have hc : univ ⊆ ⋃ u, p ⁻¹' U u := fun t _ => mem_iUnion.mpr ⟨p t,hu (p t)⟩
  obtain ⟨t,ht,hm,⟨n,hn⟩,hw⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun u => (ho u).preimage p.continuous) hc
  have ha (i : ℕ) : Piece R F K (p.subpath (t i) (t (i+1))) := by
    obtain ⟨u,hsub⟩ := hw i
    have he := hm (Nat.le_succ i)
    apply hs u
    exact fun s => hsub ⟨Icc.le_convexComb he s,Icc.convexComb_le he s⟩
  have hb (i : ℕ) : Piece R F K (p.subpath (t 0) (t (i+1))) := by
    induction i with
    | zero => exact ha 0
    | succ i ih => exact Piece.join p (hm (Nat.zero_le _)) (hm (Nat.le_succ _)) ih (ha _)
  have h₀ := hb n
  rw [ht,hn _ (Nat.le_succ n),Path.subpath_zero_one] at h₀
  intro ε hε
  obtain ⟨q,hq,hl,hf⟩ := h₀ ε hε
  exact ⟨q.cast p.source.symm p.target.symm,hq,hl,hf⟩

theorem Piece.away (p : Path x y) (hK : 1 ≤ K) (hp : ∀ t, p t ∉ F) : Piece R F K p := by
  intro ε _
  have hl : p.length ≤ K * p.length := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (show (0:ℝ≥0∞) ≤ p.length from bot_le)
  exact ⟨p,rfl,hl.trans le_self_add,(show {t | p t ∈ F}.Finite by simp [hp])⟩

/-- 在整个区间拼合后，才把统一的乘法误差换成任意给定的加法误差。 -/
theorem Piece.finish {p : Path x y} (hp : p.length ≠ ⊤)
    (h : ∀ r : ℝ≥0, 1 < r → Piece R F (ENNReal.ofReal ((r:ℝ)^2)) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Path x y, edge R q.toContinuousMap = edge R p.toContinuousMap ∧
      q.length ≤ p.length + ENNReal.ofReal ε ∧ FiniteHits F q := by
  let L := p.length.toReal
  have ht : Tendsto (fun r : ℝ => r^2 * L) (𝓝[>] (1:ℝ)) (𝓝 (1^2 * L)) :=
    (by fun_prop : Continuous (fun r : ℝ => r^2 * L)).continuousWithinAt
  have he : 1^2 * L < L + ε/2 := by linarith
  obtain ⟨s,hs,hℓ⟩ := ((show ∀ᶠ r in 𝓝[>] (1:ℝ), r ∈ Ioi (1:ℝ) from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  change 1 < s at hs
  change s^2 * L < L + ε/2 at hℓ
  let r : ℝ≥0 := ⟨s,by linarith⟩
  obtain ⟨q,hq,hl,hf⟩ := h r (show 1 < s from hs) (ε/2) (by positivity)
  refine ⟨q,hq,hl.trans ?_,hf⟩
  change ENNReal.ofReal (s^2) * p.length + ENNReal.ofReal (ε/2) ≤ _
  have hm : ENNReal.ofReal (s^2) * p.length ≤ p.length + ENNReal.ofReal (ε/2) := by
    have h₁ := ENNReal.ofReal_le_ofReal hℓ.le
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_add
      (show 0 ≤ L from ENNReal.toReal_nonneg) (by positivity)] at h₁
    unfold L at h₁
    rwa [ENNReal.ofReal_toReal hp] at h₁
  calc
    _ ≤ p.length + ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by gcongr
    _ = _ := by rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- 同一坐标凸片中的两条边有相同端点，就给出同一模边界一链。 -/
theorem chart_edge (R : Type*) [CommRing R] (e : OpenPartialHomeomorph Point X)
    {U : Set Point} (hu : Convex ℝ U) (hs : U ⊆ e.source) (p q : Path x y)
    (hp : Set.range p ⊆ e '' U) (hq : Set.range q ⊆ e '' U) :
    edge R p.toContinuousMap = edge R q.toContinuousMap := by
  let L := Isodiametric.e.symm
  let d : OpenPartialHomeomorph X Plane := e.symm.transHomeomorph L.toHomeomorph
  have hc : Convex ℝ (L '' U) := hu.linear_image L.toLinearEquiv.toLinearMap
  have hm : L '' U ⊆ d.target := by
    rintro _ ⟨u,hu',rfl⟩
    change L.symm (L u) ∈ e.source
    rw [L.symm_apply_apply]
    exact hs hu'
  have hr : Set.range (p.trans q.symm) ⊆ e '' U := by
    rw [Path.trans_range,Path.symm_range]
    exact union_subset hp hq
  have h := vanish_in_chart R d hc hm (p.trans q.symm) (by
    intro t
    obtain ⟨z,hz,he⟩ := hr (mem_range_self t)
    rw [← he]
    refine ⟨e.map_source (hs hz),z,hz,?_⟩
    change L z = L (e.symm (e z))
    rw [e.left_inv (hs hz)])
  have h₀ := congrArg Subtype.val h
  change edge R (p.trans q.symm).toContinuousMap = 0 at h₀
  rw [Singular.join,Singular.reverse,← sub_eq_add_neg] at h₀
  exact sub_eq_zero.mp h₀

end BKP.Contact
