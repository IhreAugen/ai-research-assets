module

public import BKP.GenusCut
public import BKP.IntersectionSpan

/-!
# 由曲面上的切割数刻画第一模二 Betti 数

这里不加长度阈值，也不预设曲面分类。对任意有限个互不相交的光滑单圈，
开补集连通与模二独立等价。若曲面可定向，每个这样的族均可扩充成极大族，
一切极大族都有同样的基数，恰为第一模二 Betti 数的一半。
-/

@[expose] public noncomputable section

namespace BKP.Genus

open Set Manifold Bundle Singular Intersection Module
open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A B : Finset (Seam.Loop M)}

/-- 不设任何短缝阈值的两两不交独立族。 -/
structure Independent (A : Finset (Seam.Loop M)) : Prop where
  apart : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier
  free : LinearIndepOn F₂ Seam.cls (A : Set (Seam.Loop M))

/-- 将每一条闭曲线的像从曲面中删去，要求剩下的开集连通。 -/
structure Cut (A : Finset (Seam.Loop M)) : Prop where
  apart : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier
  connected : ConnectedSpace ↥(Seam.space A)

/-- 基数最大的独立族。 -/
def Largest (A : Finset (Seam.Loop M)) : Prop :=
  Independent A ∧ ∀ B : Finset (Seam.Loop M), Independent B → B.card ≤ A.card

/-- 按包含关系极大，只排除添入一条新圈。 -/
def Saturated (A : Finset (Seam.Loop M)) : Prop :=
  Independent A ∧ ∀ c : Seam.Loop M, c ∉ A → ¬ Independent (insert c A)

theorem empty : Independent (∅ : Finset (Seam.Loop M)) := by
  constructor
  · simp
  · rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _

theorem Independent.bound [Module.Finite F₂ (H1 F₂ M)] (h : Independent A) :
    A.card ≤ modTwoRank M := by
  have hi : LinearIndependent F₂ (fun c : ↥A => Seam.cls c.val) := h.free
  simpa only [Fintype.card_coe,modTwoRank] using hi.fintype_card_le_finrank

theorem Independent.add_one (h : Independent A) {c : Seam.Loop M}
    (hc : Seam.carrier c ⊆ Seam.space A) (hne : Seam.cls c ∉ Seam.span A) :
    Independent (insert c A) := by
  constructor
  · rw [Finset.coe_insert]
    apply h.apart.insert
    intro d hd _
    exact disjoint_left.mpr fun _ hx hy => hc hx (mem_iUnion₂.mpr ⟨d,hd,hy⟩)
  · rw [Finset.coe_insert]
    exact h.free.insert hne

theorem Largest.saturated (h : Largest A) : Saturated A := by
  refine ⟨h.1,fun c hc h' => ?_⟩
  have hn := h.2 _ h'
  rw [Finset.card_insert_of_notMem hc] at hn
  exact Nat.not_succ_le_self _ hn

theorem Saturated.contains (h : Saturated A) {c : Seam.Loop M}
    (hc : Seam.carrier c ⊆ Seam.space A) : Seam.cls c ∈ Seam.span A := by
  by_contra he
  have hn : c ∉ A := fun hA => he (Submodule.subset_span ⟨c,hA,rfl⟩)
  exact h.2 c hn (h.1.add_one hc he)


variable [CompactSpace M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem largest [Nonempty M] : ∃ A : Finset (Seam.Loop M), Largest A := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  let T : Set ℕ := {n | ∃ B : Finset (Seam.Loop M), Independent B ∧ B.card = n}
  have hf : T.Finite := (finite_Iic (modTwoRank M)).subset (by
    rintro _ ⟨B,hB,rfl⟩
    exact hB.bound)
  obtain ⟨_,⟨A,hA,rfl⟩,hm⟩ := hf.exists_maximal ⟨0,∅,empty,rfl⟩
  refine ⟨A,hA,fun B hB => ?_⟩
  exact le_of_not_gt fun hg => hg.not_ge (hm ⟨B,hB,rfl⟩ hg.le)

theorem Independent.extend [Nonempty M] (h : Independent A) :
    ∃ B : Finset (Seam.Loop M), A ⊆ B ∧ Saturated B := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  let T : Set ℕ := {n | ∃ B : Finset (Seam.Loop M), A ⊆ B ∧ Independent B ∧ B.card = n}
  have hf : T.Finite := (finite_Iic (modTwoRank M)).subset (by
    rintro _ ⟨B,_,hB,rfl⟩
    exact hB.bound)
  obtain ⟨_,⟨B,hab,hB,rfl⟩,hm⟩ := hf.exists_maximal ⟨_,A,Finset.Subset.refl _,h,rfl⟩
  refine ⟨B,hab,hB,fun c hc h' => ?_⟩
  have hlt : B.card < (insert c B).card := by
    rw [Finset.card_insert_of_notMem hc]
    omega
  exact hlt.not_ge (hm ⟨insert c B,hab.trans (Finset.subset_insert c B),h',rfl⟩ hlt.le)

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

/-- 考虑从开补集到商空间的映射。开集内任意连续奇异类可由可求长闭路
生成，再在开集内分解、磨圆，因此检验所有光滑单圈已经足够。 -/
theorem Saturated.interior_le (h : Saturated A) : Seam.interiorImage A ≤ Seam.span A := by
  let U := Seam.space A
  let L := (Seam.span A).mkQ.comp (induced F₂ (Seam.into U))
  have hz : L = 0 := by
    apply zero_on_simple (Seam.space_open A)
    intro c
    unfold L
    rw [LinearMap.comp_apply,induced_loop]
    apply (Submodule.Quotient.mk_eq_zero (Seam.span A)).mpr
    apply h.contains (c := Seam.liftLoop c)
    rintro x ⟨s,rfl⟩
    exact (c.path s).property
  rintro _ ⟨z,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero (Seam.span A)).mp
  exact DFunLike.congr_fun hz z


variable [ConnectedSpace M]

theorem independent_iff_cut (A : Finset (Seam.Loop M)) : Independent A ↔ Cut A :=
  ⟨fun h => ⟨h.apart,(independent_iff_connected A h.apart).mp h.free⟩,
   fun h => ⟨h.apart,(independent_iff_connected A h.apart).mpr h.connected⟩⟩

/-- 两条不同曲线因不交而配对为零。一条曲线与自己的配对才需要可定向性。 -/
theorem isotropic (ho : SurfaceOrientable M)
    (ha : (A : Set (Seam.Loop M)).PairwiseDisjoint Seam.carrier) :
    Seam.span A ≤ (surfaceForm M).orthogonal (Seam.span A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨d,hd,rfl⟩
  change Seam.cls d ∈ (surfaceForm M).orthogonal (Seam.span A)
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  have hz : Seam.span A ≤ LinearMap.ker ((surfaceForm M).flip (Seam.cls d)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    apply LinearMap.mem_ker.mpr
    change surfaceForm M (Seam.cls c) (Seam.cls d) = 0
    by_cases he : c = d
    · subst d
      exact surfaceForm_alternating ho (Seam.cls c)
    rw [surfaceForm_seam c (Seam.markers c)]
    apply (Seam.markers c).disjoint_zero d.path
    intro t ht
    exact disjoint_left.mp (ha hc hd he) ht (mem_range_self t)
  exact fun _ hx => LinearMap.mem_ker.mp (hz hx)

/-- 在极大族上，开补集的同调像、切缝张成空间、它的正交补三者相等。 -/
theorem Saturated.lagrangian (h : Saturated A) (ho : SurfaceOrientable M) :
    Seam.interiorImage A = Seam.span A ∧
    (surfaceForm M).orthogonal (Seam.span A) = Seam.span A := by
  have he := image_eq A h.1.apart h.1.free
  have hs := h.interior_le
  rw [he] at hs
  exact ⟨he.trans (le_antisymm hs (isotropic ho h.1.apart)),
    le_antisymm hs (isotropic ho h.1.apart)⟩

theorem Saturated.rank (h : Saturated A) (ho : SurfaceOrientable M) :
    modTwoRank M = 2 * A.card := by
  have he := rank_eq A h.1.apart h.1.free
  rw [(h.lagrangian ho).1,span_dim A h.1.free] at he
  omega

theorem Largest.rank (h : Largest A) (ho : SurfaceOrientable M) :
    modTwoRank M = 2 * A.card := h.saturated.rank ho

theorem Independent.double_le (h : Independent A) (ho : SurfaceOrientable M) :
    2 * A.card ≤ modTwoRank M := by
  obtain ⟨B,hab,hB⟩ := h.extend
  rw [hB.rank ho]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card hab)

theorem Saturated.largest (h : Saturated A) (ho : SurfaceOrientable M) : Largest A := by
  refine ⟨h.1,fun B hB => ?_⟩
  have he := h.rank ho
  have hn := hB.double_le ho
  omega


theorem Cut.double_le (h : Cut A) (ho : SurfaceOrientable M) :
    2 * A.card ≤ modTwoRank M :=
  ((independent_iff_cut A).mpr h).double_le ho

/-- 任意有限切割族都可以补足到最大数目，无须改动已给各圈。 -/
theorem Cut.complete (h : Cut A) (ho : SurfaceOrientable M) :
    ∃ B : Finset (Seam.Loop M), A ⊆ B ∧ Cut B ∧ modTwoRank M = 2 * B.card := by
  obtain ⟨B,hab,hB⟩ := ((independent_iff_cut A).mpr h).extend
  exact ⟨B,hab,(independent_iff_cut B).mp hB.1,hB.rank ho⟩

/-- 若切割数未达上界，可以在整个补集中再画一条光滑单圈，且补集仍连通。 -/
theorem Cut.add_one (h : Cut A) (ho : SurfaceOrientable M)
    (hlt : 2 * A.card < modTwoRank M) :
    ∃ c : Seam.Loop M, c ∉ A ∧ Seam.carrier c ⊆ Seam.space A ∧ Cut (insert c A) := by
  have hi := (independent_iff_cut A).mpr h
  have hn : ¬ ∀ c : Seam.Loop M, c ∉ A → ¬ Independent (insert c A) :=
    fun he => hlt.ne ((show Saturated A from ⟨hi,he⟩).rank ho).symm
  push Not at hn
  obtain ⟨c,hc,hi'⟩ := hn
  refine ⟨c,hc,?_,(independent_iff_cut _).mp hi'⟩
  intro x hx hx'
  obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp hx'
  have hne : c ≠ d := by rintro rfl; exact hc hd
  exact disjoint_left.mp (hi'.apart (Finset.mem_insert_self c A)
    (Finset.mem_insert_of_mem hd) hne) hx hxd

/-- 可由有限个光滑嵌入圆取得的切割数。 -/
def counts (M : Type*) [MetricSpace M] [ChartedSpace Plane M] : Set ℕ :=
  {n | ∃ A : Finset (Seam.Loop M), Cut A ∧ A.card = n}

/-- 模二秩与开补集连通的切割数。包括球面情形 g = 0。 -/
theorem rank_iff (ho : SurfaceOrientable M) (g : ℕ) :
    modTwoRank M = 2 * g ↔ IsGreatest (counts M) g := by
  obtain ⟨A,hA⟩ := largest (M := M)
  have hm := (independent_iff_cut _).mp hA.1
  have hg : IsGreatest (counts M) A.card := by
    refine ⟨⟨A,hm,rfl⟩,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    exact hA.2 _ ((independent_iff_cut _).mpr hB)
  have hr := hA.rank ho
  constructor
  · intro he
    rwa [show g = A.card by omega]
  · intro he
    exact (he.unique hg).symm ▸ hr


/-- 每个不大于最大切割数的自然数均可实现。 -/
theorem counts_iff (ho : SurfaceOrientable M) (n : ℕ) :
    n ∈ counts M ↔ 2 * n ≤ modTwoRank M := by
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact hA.double_le ho
  · intro hn
    obtain ⟨A,hA⟩ := largest (M := M)
    have hr := hA.rank ho
    obtain ⟨B,hb,he⟩ := Finset.exists_subset_card_eq (by omega : n ≤ A.card)
    have hs : (B : Set (Seam.Loop M)) ⊆ (A : Set (Seam.Loop M)) := hb
    refine ⟨B,(independent_iff_cut B).mp ⟨?_,hA.1.free.mono hs⟩,he⟩
    intro c hc d hd hne
    exact hA.1.apart (hs hc) (hs hd) hne

end BKP.Genus
