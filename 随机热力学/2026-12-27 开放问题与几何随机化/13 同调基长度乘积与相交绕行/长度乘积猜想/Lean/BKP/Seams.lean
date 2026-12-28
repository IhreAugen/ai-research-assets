module

public import BKP.Rounding
public import BKP.Surface
public import BKP.Induced

/-!
# 取最大独立短缝组

长度以面积归一化后的尺度计。有限族中每一条缝本身是光滑嵌入圆，
各条几何像不交，同调类在原曲面中独立。通过基数的有界性取最大值。
开补集的所有短闭路（允许自交）在原曲面中的类都落在这组缝的张成内。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Filter Function unitInterval Singular Rounding Manifold Bundle
open scoped Topology ENNReal ContDiff Bundle Classical
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

abbrev Loop (M : Type*) [MetricSpace M] [ChartedSpace Plane M] :=
  SmoothSimple (id : M → M)

def cls (c : Loop M) : H1 F₂ M := loopClass F₂ c.path

def carrier (c : Loop M) : Set M := range c.path

structure Admissible (A : Finset (Loop M)) : Prop where
  short : ∀ c ∈ A, c.path.length < 1
  apart : (A : Set (Loop M)).PairwiseDisjoint carrier
  independent : LinearIndepOn F₂ cls (A : Set (Loop M))

def MaxSystem (A : Finset (Loop M)) : Prop :=
  Admissible A ∧ ∀ B : Finset (Loop M), Admissible B → B.card ≤ A.card

def removed (A : Finset (Loop M)) := ⋃ c ∈ (A : Set (Loop M)), carrier c

def space (A : Finset (Loop M)) : Set M := (removed A)ᶜ

def span (A : Finset (Loop M)) : Submodule F₂ (H1 F₂ M) :=
  Submodule.span F₂ (cls '' (A : Set (Loop M)))

variable {A : Finset (Loop M)}

theorem space_open (A : Finset (Loop M)) : IsOpen (space A) :=
  (A.finite_toSet.isClosed_biUnion
    (fun c _ => (isCompact_range c.path.continuous).isClosed)).isOpen_compl

theorem empty : Admissible (∅ : Finset (Loop M)) := by
  constructor
  · simp
  · simp
  · rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _

theorem Admissible.bound [Module.Finite F₂ (H1 F₂ M)] (h : Admissible A) :
    A.card ≤ modTwoRank M := by
  have hi : LinearIndependent F₂ (fun c : ↥A => cls c.val) := h.independent
  simpa only [Fintype.card_coe,modTwoRank] using hi.fintype_card_le_finrank

theorem largest [Module.Finite F₂ (H1 F₂ M)] : ∃ A : Finset (Loop M), MaxSystem A := by
  let T : Set ℕ := {n | ∃ B : Finset (Loop M), Admissible B ∧ B.card = n}
  have hf : T.Finite := (finite_Iic (modTwoRank M)).subset (by
    rintro _ ⟨B,hB,rfl⟩
    exact hB.bound)
  obtain ⟨_,⟨A,hA,rfl⟩,hm⟩ := hf.exists_maximal ⟨0,∅,empty,rfl⟩
  refine ⟨A,hA,fun B hB => ?_⟩
  exact le_of_not_gt fun hg => hg.not_ge (hm ⟨B,hB,rfl⟩ hg.le)

theorem MaxSystem.contains (h : MaxSystem A) {c : Loop M} (hc : c.path.length < 1)
    (hd : carrier c ⊆ space A) : cls c ∈ span A := by
  by_contra he
  have hn : c ∉ A := fun hA => he (Submodule.subset_span ⟨c,hA,rfl⟩)
  have hu : Admissible (insert c A) := by
    constructor
    · intro d hx
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact hc
      exact h.1.short _ h'
    · rw [Finset.coe_insert]
      apply h.1.apart.insert
      intro d hd' _
      exact disjoint_left.mpr fun x hx hxd => hd hx (mem_iUnion₂.mpr ⟨d,hd',hxd⟩)
    · rw [Finset.coe_insert]
      exact h.1.independent.insert he
  have hle := h.2 _ hu
  rw [Finset.card_insert_of_notMem hn] at hle
  exact Nat.not_succ_le_self _ hle

def into (U : Set M) : C(↥U,M) := ⟨Subtype.val,continuous_subtypeVal⟩

omit [ChartedSpace Plane M] in
lemma length_into {U : Set M} {x y : ↥U} (p : Path x y) :
    (p.map (into U).continuous).length = p.length := rfl

omit [ChartedSpace Plane M] in
lemma run_into {U : Set M} {x : ↥U} (p : Path x x) :
    run (p.map (into U).continuous) = (Subtype.val : ↥U → M) ∘ run p := rfl

def liftLoop {U : Set M} (c : SmoothSimple (Subtype.val : ↥U → M)) : Loop M where
  base := c.base.val
  path := c.path.map continuous_subtypeVal
  simple _ ht _ hs h := c.simple ht hs (Subtype.ext h)
  regular t := c.regular t
  finite := c.finite

theorem MaxSystem.simple {U : Set M} (h : MaxSystem A) (hu : U ⊆ space A)
    (c : SmoothSimple (Subtype.val : ↥U → M)) (hc : c.path.length < 1) :
    induced F₂ (into U) (loopClass F₂ c.path) ∈ span A := by
  rw [induced_loop]
  apply h.contains (c := liftLoop c)
  · exact hc
  · rintro _ ⟨s,rfl⟩
    exact hu (c.path s).property

lemma short_slack {L : ℝ≥0∞} (hl : L < 1) :
    ∃ ε : ℝ, 0 < ε ∧ L + ENNReal.ofReal ε < 1 := by
  have hf := (hl.trans ENNReal.one_lt_top).ne
  have hr : L.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top).mpr hl
  refine ⟨(1 - L.toReal)/2, by linarith, ?_⟩
  rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr
    ⟨hf,ENNReal.ofReal_ne_top⟩) ENNReal.one_ne_top,ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_one]
  linarith

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M]

theorem surface_largest [Nonempty M] : ∃ A : Finset (Loop M), MaxSystem A := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  exact largest

variable [IsManifold J ∞ M]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

/-- 这里的 p 不要求简单或光滑。先在开补集内分解，再用原曲面中的独立性。 -/
theorem MaxSystem.short_class (h : MaxSystem A) (hd : DiagonalSmooth M)
    {U : Set M} (hu : IsOpen U) (hs : U ⊆ space A) {x : ↥U} (p : Path x x)
    (hp : p.length < 1) : induced F₂ (into U) (loopClass F₂ p) ∈ span A := by
  obtain ⟨ε,hε,hsl⟩ := short_slack hp
  obtain ⟨n,c,he,hl⟩ := surface_simple_loops hd hu p (hp.trans ENNReal.one_lt_top).ne hε
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro i hi
  apply h.simple hs
  exact (Finset.single_le_sum (f := fun j => (c j).path.length)
    (fun j _ => bot_le) hi).trans_lt (hl.trans_lt hsl)

end BKP.Seam
