module

public import BKP.SeamSign

/-!
# 四块基的前三组输入

从缝的自交数分组直接给出穿缝推理所用的交数和费用。
尚待选出的两组圈分别来自投影后的边界和穿越树的图圈。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Function unitInterval Singular Module Manifold Bundle Tree.Paired
open scoped Topology ContDiff Bundle Classical ENNReal
variable {M Y : Type*} [MetricSpace M] [ChartedSpace Plane M] [MetricSpace Y]
  {A : Finset (Loop M)} {B : Form M} {D : Form Y} {j : C(↥(space A),Y)}
  {q : ℕ} {T : ℝ}

def list (A : Finset (Loop M)) (i : Fin A.card) : Loop M := (A.equivFin.symm i).val

theorem list_mem (A : Finset (Loop M)) (i : Fin A.card) : list A i ∈ A :=
  (A.equivFin.symm i).property

theorem list_injective (A : Finset (Loop M)) : Injective (list A) :=
  Subtype.val_injective.comp A.equivFin.symm.injective

def curves (A : Finset (Loop M)) (i : Fin A.card) : RingLoop M :=
  ⟨(list A i).base,(list A i).path⟩

theorem curves_cls (A : Finset (Loop M)) (i : Fin A.card) :
    Boundary.cls (curves A i) = cls (list A i) := rfl

theorem Admissible.length (h : Admissible A) (i : Fin A.card) :
    (curves A i).2.length ≤ 1 := (h.short _ (list_mem A i)).le

theorem Lifted.facts (C : Lifted A j F₂ q T) (H : Common A j B D) (t : Tested A B) :
    Boundary.CoreFacts B C.original (curves (odd A B)) (curves (even A B)) := by
  have hf (i) (c : Loop M) (hc : c ∈ A) : B (Boundary.cls (C.original i)) (cls c) = 0 := by
    rw [C.original_class,t.sym.eq]
    exact H.away c hc _
  have he (i) := Finset.mem_filter.mp (list_mem (even A B) i)
  have ho (i) := Finset.mem_filter.mp (list_mem (odd A B) i)
  constructor
  · exact t.sym.eq
  · exact C.nonsingular H
  · exact fun i k => hf i _ (ho k).1
  · intro i k
    rw [curves_cls,curves_cls]
    split
    · rename_i h
      subst k
      exact odd_eq_one (list_mem _ i)
    · rename_i h
      exact t.separate _ (ho i).1 _ (ho k).1 ((list_injective _).ne h)
  · exact fun i k => hf i _ (he k).1
  · intro i k
    apply t.separate _ (ho i).1 _ (he k).1
    intro h
    apply (ho i).2
    rw [h]
    exact (he k).2
  intro i k
  by_cases h : i = k
  · subst k
    exact (he i).2
  exact t.separate _ (he i).1 _ (he k).1 ((list_injective _).ne h)

def sizes (A : Finset (Loop M)) (i : Fin A.card) := (curves A i).2.length.toReal

theorem sizes_pos (A : Finset (Loop M)) (i : Fin A.card) : 0 < sizes A i := by
  let c := list A i
  have h := on_path_edist c.path 0 half
  have ht : half < 1 := by change (1:ℝ)/2 < 1; norm_num
  have hs : 0 < half := by change (0:ℝ) < 1/2; norm_num
  have hn : c.path 0 ≠ c.path half :=
    fun he => hs.ne (c.simple ⟨le_rfl,zero_lt_one⟩ ⟨hs.le,ht⟩ he)
  exact ENNReal.toReal_pos ((edist_pos.mpr hn).trans_le h).ne' c.finite

theorem sizes_eq (A : Finset (Loop M)) (i : Fin A.card) :
    (curves A i).2.length = ENNReal.ofReal (sizes A i) :=
  (ENNReal.ofReal_toReal (list A i).finite).symm

theorem Admissible.sizes_le (h : Admissible A) (i : Fin A.card) : sizes A i ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (h.length i)).trans_eq ENNReal.toReal_one

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace Y] [Nonempty Y] [ChartedSpace Plane Y]
  [IsManifold J ∞ Y] [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun y : Y => TangentSpace J y)]
  [IsRiemannianManifold J Y]
variable [Nonempty M]

def total (M Y : Type*) [MetricSpace M] [MetricSpace Y] :=
  (32 * surfaceArea Y + modTwoRank Y) * L (modTwoRank M) +
    modTwoRank M * L (modTwoRank M)

/-- 厚核总长中的对数可以换成原秩。秩零时保留空族。 -/
theorem Common.lifted (H : Common A j B D) (hA : MaxSystem A) (t : Tested A B)
    (hl : Lifts j F₂) (hb : 0 < modTwoRank M) :
    Nonempty (Lifted A j F₂ (modTwoRank Y) (total M Y)) := by
  have hL := L_pos hb
  have hτ : 0 < (modTwoRank M : ℝ) * L (modTwoRank M) := by positivity
  obtain ⟨C⟩ := H.core hA hl hτ
  refine ⟨⟨C.x,C.p,C.basis,C.represents,C.rect,?_⟩⟩
  have ha := surfaceArea_pos (M := Y)
  have he := H.rank (hl.onto riemannian_intrinsic) hA.1 t
  have hq : modTwoRank Y ≤ modTwoRank M := by omega
  have hℓ : L (modTwoRank Y) ≤ L (modTwoRank M) := by
    rcases Nat.eq_zero_or_pos (modTwoRank Y) with h|h
    · rw [h]
      simpa [L] using hL.le
    exact L_mono h hq
  apply C.budget.trans
  unfold total
  exact add_le_add_left (mul_le_mul_of_nonneg_left hℓ (by positivity)) _

end BKP.Seam
