module

public import BKP.ActualSeam
public import BKP.CoareaPolarProbe
public import BKP.CoareaPolarProject

/-!
# 用原有缝列表给封帽与极点编号

双侧缝的前后两帽分列，单侧缝只出现一次。对实际曲面，顺序直接取自
Seam.list，因而与交数矩阵和基的编号定义一致。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}

open BKP.Coarea.Contour BKP.Intersection

/-- 双侧和单侧缝按各自的序号枚举。 -/
structure Labelling (S : System A) (k l : ℕ) where
  dbl : Fin k → ↥A
  sgl : Fin l → ↥A
  two : ∀ i, (S.band (dbl i)).sign = 1
  one : ∀ i, (S.band (sgl i)).sign = -1
  bij : Bijective (Sum.elim dbl sgl)

namespace Labelling

variable {k l : ℕ} (L : Labelling S k l)

def plus (i : Fin k) := S.front (L.dbl i)
def minus (i : Fin k) := S.back (L.dbl i) (L.two i)
def single (i : Fin l) := S.front (L.sgl i)

def enumerate : Poles k l → S.Side := Sum.elim L.plus (Sum.elim L.minus L.single)

theorem dbl_inj : Injective L.dbl :=
  fun i j h ↦ Sum.inl.inj (L.bij.1 (a₁ := .inl i) (a₂ := .inl j) h)

theorem sgl_inj : Injective L.sgl :=
  fun i j h ↦ Sum.inr.inj (L.bij.1 (a₁ := .inr i) (a₂ := .inr j) h)

theorem separated (i : Fin k) (j : Fin l) : L.dbl i ≠ L.sgl j := by
  intro he
  have h := L.two i
  rw [he,L.one] at h
  norm_num at h

theorem enum_inj : Injective L.enumerate := by
  rintro (i | i | i) (j | j | j) he <;>
    have hb := congrArg (fun a : S.Side ↦ a.val.2) he <;>
    have h := congrArg (fun a : S.Side ↦ a.val.1) he
  · exact congrArg Sum.inl (L.dbl_inj h)
  · cases hb
  · exact (L.separated i j h).elim
  · cases hb
  · exact congrArg (fun i ↦ Sum.inr (Sum.inl i)) (L.dbl_inj h)
  · cases hb
  · exact (L.separated j i h.symm).elim
  · cases hb
  · exact congrArg (fun i ↦ Sum.inr (Sum.inr i)) (L.sgl_inj h)

theorem enum_onto : Surjective L.enumerate := by
  intro a
  obtain ⟨i,hi⟩ := L.bij.2 a.val.1
  rcases i with i | i
  · change L.dbl i = a.val.1 at hi
    cases hb : a.val.2 with
    | true => exact ⟨.inl i, Subtype.ext (Prod.ext hi hb.symm)⟩
    | false => exact ⟨.inr (.inl i), Subtype.ext (Prod.ext hi hb.symm)⟩
  exact ⟨.inr (.inr i), (S.only_front _ (L.one i) a hi.symm).symm⟩

def sides : Poles k l ≃ S.Side := Equiv.ofBijective _ ⟨L.enum_inj,L.enum_onto⟩

def plusPole (i : Fin k) := S.pole (L.plus i)
def minusPole (i : Fin k) := S.pole (L.minus i)
def singlePole (i : Fin l) := S.pole (L.single i)

theorem poles_eq : points L.plusPole L.minusPole L.singlePole = S.pole ∘ L.sides := by
  funext i
  rcases i with i | i | i <;> rfl

theorem poles_injective : Injective (points L.plusPole L.minusPole L.singlePole) := by
  rw [L.poles_eq]
  exact S.pole_injective.comp L.sides.injective

theorem poles_range : range (points L.plusPole L.minusPole L.singlePole) =
    (S.poles : Set S.Capped) := by
  rw [L.poles_eq,range_comp,L.sides.surjective.range_eq,image_univ,S.poles_eq]

def alpha (i : Fin k) : RingLoop M := ⟨(L.dbl i).val.base,(L.dbl i).val.path⟩
def zeta (i : Fin l) : RingLoop M := ⟨(L.sgl i).val.base,(L.sgl i).val.path⟩

end Labelling

section Actual

def listed (B : Finset (Seam.Loop M)) (hb : B ⊆ A) (i : Fin B.card) : ↥A :=
  ⟨Seam.list B i, hb (Seam.list_mem B i)⟩

theorem listed_inj (B : Finset (Seam.Loop M)) (hb : B ⊆ A) : Injective (listed B hb) :=
  fun _ _ he ↦ Seam.list_injective _ (congrArg (Subtype.val : ↥A → _) he)

theorem listed_surj (B : Finset (Seam.Loop M)) (hb : B ⊆ A) (a : ↥A) (ha : a.val ∈ B) :
    ∃ i, listed B hb i = a := by
  refine ⟨B.equivFin ⟨a.val,ha⟩, Subtype.ext ?_⟩
  exact congrArg (Subtype.val : ↥B → _) (B.equivFin.symm_apply_apply ⟨a.val,ha⟩)

variable (S) [Nonempty M] [CompactSpace M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

abbrev evens (A : Finset (Seam.Loop M)) := Seam.even A (surfaceForm M)
abbrev odds (A : Finset (Seam.Loop M)) := Seam.odd A (surfaceForm M)

def doubleIndex (i : Fin (evens A).card) : ↥A := listed (evens A) (Finset.filter_subset _ _) i

def singleIndex (i : Fin (odds A).card) : ↥A := listed (odds A) (Finset.filter_subset _ _) i

theorem double_sign (i : Fin (evens A).card) :
    (S.band (doubleIndex i)).sign = 1 :=
  (Seam.even_iff S _).mp (Seam.list_mem _ i)

theorem single_sign (i : Fin (odds A).card) :
    (S.band (singleIndex i)).sign = -1 :=
  (Seam.odd_iff S _).mp (Seam.list_mem _ i)

def labelling : Labelling S (evens A).card (odds A).card where
  dbl := doubleIndex
  sgl := singleIndex
  two := S.double_sign
  one := S.single_sign
  bij := by
    have hn (i : Fin (evens A).card) (j : Fin (odds A).card) :
        doubleIndex (A := A) i ≠ singleIndex (A := A) j := by
      intro he
      have h := S.double_sign i
      rw [he,S.single_sign] at h
      norm_num at h
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (listed_inj _ (Finset.filter_subset _ _) he)
      · exact (hn _ _ he).elim
      · exact (hn _ _ he.symm).elim
      · exact congrArg Sum.inr (listed_inj _ (Finset.filter_subset _ _) he)
    intro i
    rcases (S.band i).signs with h | h
    · obtain ⟨j,hj⟩ := listed_surj (evens A) (Finset.filter_subset _ _) i
        ((Seam.even_iff S i).mpr h)
      exact ⟨.inl j,hj⟩
    obtain ⟨j,hj⟩ := listed_surj (odds A) (Finset.filter_subset _ _) i
      ((Seam.odd_iff S i).mpr h)
    exact ⟨.inr j,hj⟩

theorem alpha_eq : S.labelling.alpha = Seam.curves (Seam.even A (surfaceForm M)) := rfl
theorem zeta_eq : S.labelling.zeta = Seam.curves (Seam.odd A (surfaceForm M)) := rfl

end Actual
end BKP.Tube.System
