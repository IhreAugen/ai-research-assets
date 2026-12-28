module

public import BKP.CoareaPolarReparam

/-!
# 整数有向边界的切分与局部比较

先给每条简单边界闭路赋予由曲面方向和区域内侧确定的符号。
再对有限分割作相对一链运算。只要切除区域的目标像中所有闭路零调，
其余各小弧的匹配便把原来的积分同调类原样保留下来。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour.Family.Split

structure Good (vol : TopForm X) (U : Set X) : Prop extends Tame U where
  frames : ∀ x ∈ frontier U, Nonempty (Frame vol U x)

namespace Good

variable (H : Good vol U) (A : Family (frontier U))

def spin (i : A.Idx) : Bool := Classical.choose (direction H.opened H.frames
  (A.p i).2.continuous (A.simple i) (A.subset i))

theorem runs (i : A.Idx) : Runs vol U (A.p i).2 (H.spin A i) :=
  Classical.choose_spec (direction H.opened H.frames (A.p i).2.continuous
    (A.simple i) (A.subset i))

variable {S : Type*} [TopologicalSpace S] {ρ : X → S}

def total (h : ContinuousOn ρ (frontier U)) : H1 ℤ S :=
  ∑ i, sign (H.spin A i) • loopClass ℤ (A.mapped h i).2

theorem sumArcs (q : RingLoop S) (t : ℕ → I) (n : ℕ) :
    ∑ i ∈ Finset.range n, edge ℤ (interval q t i) =
      edge ℤ (q.2.subpath (t 0) (t n)).toContinuousMap := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Path.subpath_self]
    exact (constant_edge ℤ _).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact split_path ℤ q.2 (t 0) (t n) (t (n + 1))

theorem fullLoop (q : RingLoop S) (t : ℕ → I) (n : ℕ) (h₀ : t 0 = 0) (h₁ : t n = 1) :
    (∑ i : Fin n, edge ℤ (interval q t i.val)) = edge ℤ q.2.toContinuousMap := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ edge ℤ (interval q t i)),
    sumArcs, h₀, h₁, Path.subpath_zero_one]
  rfl

variable {D E : Set X} {A} {B : Family (frontier V)}
  (P : A.Split D) (Q : B.Split D) (h : ContinuousOn ρ (frontier U))
  (g : ContinuousOn ρ (frontier V)) {W : Set S}

def term (W : Set S) (i : Index P) : Relative ℤ W :=
  (away ℤ W).mkQ (sign (H.spin A i.1) • edge ℤ (mapped P h i))

theorem total_split (W : Set S) :
    ∑ i : Index P, H.term P h W i = forgetAway ℤ W (H.total A h) := by
  rw [total,map_sum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul]
  change ∑ j : Fin (P i).n, (away ℤ W).mkQ
      (sign (H.spin A i) • edge ℤ (interval (A.mapped h i) (P i).t j)) =
    sign (H.spin A i) • (away ℤ W).mkQ (edge ℤ (A.mapped h i).2.toContinuousMap)
  rw [← map_sum, ← Finset.smul_sum, fullLoop _ _ _ (P i).start (P i).stop,map_smul]

theorem term_zero (ho : IsOpen E) (hv : MapsTo ρ (frontier U \ E) W) (i : Index P)
    (hn : ¬ active D E (arc P i)) : H.term P h W i = 0 := by
  have h0 : (away ℤ W).mkQ (edge ℤ (mapped P h i)) = 0 := by
    apply trace_zero ℤ W (asPath (mapped P h i))
    rintro _ ⟨t,rfl⟩
    exact hv ⟨subset P i (mem_range_self t),(clean P i).outside ho hn (mem_range_self t)⟩
  rw [term,map_smul,h0,smul_zero]

theorem term_row (H' : Shared (frontier U) (frontier V) E D)
    (hv : MapsTo ρ (frontier U \ E) W) (i : Index P) :
    H.term P h W i = ∑ j : Index Q,
      if range (arc P i) = range (arc Q j) then H.term P h W i else 0 := by
  by_cases h' : active D E (arc P i)
  · obtain ⟨j,hj⟩ := match_exists P Q H' i h'
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hne
      apply ite_eq_right
      intro he
      obtain ⟨x,hx,_⟩ := h'
      exact hne (unique Q hx.2 (show x ∈ range (arc Q k) by rw [← he]; exact hx.1)
        (show x ∈ range (arc Q j) by rw [← hj]; exact hx.1))
    · simp
  simp [H.term_zero P h H'.opened hv i h']

variable (K : Good vol V)

include P Q in
theorem compare_terms (H' : Shared (frontier U) (frontier V) E D)
    (heq : ∀ x ∈ E, U =ᶠ[𝓝 x] V)
    (hv : MapsTo ρ (frontier U \ E) W) (hw : MapsTo ρ (frontier V \ E) W) :
    forgetAway ℤ W (H.total A h) = forgetAway ℤ W (K.total B g) := by
  rw [← H.total_split P,← K.total_split Q]
  conv_lhs => enter [2,i]; rw [H.term_row P Q h H' hv i]
  conv_rhs => enter [2,j]; rw [K.term_row Q P g H'.symm hw j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases he : range (arc P i) = range (arc Q j)
  · rw [ite_eq_left he,ite_eq_left he.symm]
    by_cases ha : active D E (arc P i)
    · exact congrArg (away ℤ W).mkQ (signed_edge (clean P i) (clean Q j) he ha
        H.opened K.opened heq ((H.runs A i.1).arc (P i.1) i.2) ((K.runs B j.1).arc (Q j.1) j.2)
        _ _ (pointwise P h i) (pointwise Q g j))
    have hb : ¬active D E (arc Q j) := by simpa only [active,core,←he] using ha
    rw [H.term_zero P h H'.opened hv i ha,K.term_zero Q g H'.opened hw j hb]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]

theorem compare_total (A : Family (frontier U)) (B : Family (frontier V))
    (h : ContinuousOn ρ (frontier U)) (g : ContinuousOn ρ (frontier V))
    (ho : IsOpen E) (heq : ∀ x ∈ E, U =ᶠ[𝓝 x] V) (hf : (frontier U ∩ frontier E).Finite)
    (hv : MapsTo ρ (frontier U \ E) W) (hw : MapsTo ρ (frontier V \ E) W)
    (hn : ∀ x : S, ∀ p : Path x x, range p ⊆ W → loopClass ℤ p = 0) :
    H.total A h = K.total B g := by
  let D := (frontier U ∩ frontier E) ∪ (A.pins ∪ B.pins)
  have hd : D.Finite := hf.union (A.pins_finite.union B.pins_finite)
  have he (x) (hx : x ∈ E) : x ∈ frontier U ↔ x ∈ frontier V :=
    (same_frontier (heq x hx)).self_of_nhds
  have H' : Shared (frontier U) (frontier V) E D := by
    refine ⟨H.charts,K.charts,hd,ho,he,frontier U ∩ closure E,
      isClosed_frontier.inter isClosed_closure,?_⟩
    intro x hx
    constructor
    · intro hm
      exact ⟨hx.1.elim id ((he x hm).mpr),subset_closure hm⟩
    · intro hm
      by_contra h'
      exact hx.2 (Or.inl ⟨hm.1,by rw [ho.frontier_eq]; exact ⟨hm.2,h'⟩⟩)
  obtain ⟨P⟩ := A.split_exists hd (fun _ hx ↦ Or.inr (Or.inl hx))
  obtain ⟨Q⟩ := B.split_exists hd (fun _ hx ↦ Or.inr (Or.inr hx))
  apply sub_eq_zero.mp
  apply vanishing W ℤ (LinearMap.id : H1 ℤ S →ₗ[ℤ] H1 ℤ S) hn
  exact (map_sub (forgetAway ℤ W) _ _).trans
    (sub_eq_zero.mpr (H.compare_terms P Q h g K H' heq hv hw))

end Good

end BKP.Coarea.Oriented
