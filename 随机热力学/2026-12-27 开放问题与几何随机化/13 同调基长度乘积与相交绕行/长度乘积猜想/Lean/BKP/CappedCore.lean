module

public import BKP.SurfaceThick
public import BKP.TreeSelection

/-!
# 封帽、同调与厚核的提升

U 是缝在原曲面 M 中的开补集，j : U → Y 是保留同一个内点的映射。
U 带 M 的子空间距离。它与切开后的内在距离未必相同。本文件计量的始终是
把一条 U 中的路径看成 M 中的路径时的长度，允许环境中另有更短的路。

分别列出需要由几何构造提供的两项事实。一个是闭路提升的定量误差，
另一个是在共同内点中计算交数。由此导出引理 13 的独立性判据和命题 15。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Function unitInterval Singular Rounding Manifold Bundle Module
open scoped Topology ENNReal ContDiff Bundle Classical
variable {M Y : Type*} [MetricSpace M] [ChartedSpace Plane M] [MetricSpace Y]
  {A : Finset (Loop M)}

abbrev Form (M : Type*) [TopologicalSpace M] := LinearMap.BilinForm F₂ (H1 F₂ M)

def Lifts {U : Set M} (j : C(↥U,Y)) (R : Type) [CommRing R] : Prop :=
  ∀ {y : Y} (p : Path y y), p.length ≠ ⊤ → loopClass R p ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ x : ↥U, ∃ q : Path x x,
      induced R j (loopClass R q) = loopClass R p ∧
      q.length ≤ p.length + ENNReal.ofReal ε

omit [ChartedSpace Plane M] in
theorem Lifts.onto {U : Set M} {j : C(↥U,Y)} [ChartedSpace Plane Y] [CompactSpace Y]
    [Nonempty Y] (hl : Lifts j F₂) (hi : Intrinsic Y) : Surjective (induced F₂ j) := by
  intro z
  by_cases hz : z = 0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  obtain ⟨p,hp,he⟩ := loop_of_class_modTwo hi (local_null_ball F₂) (Classical.arbitrary Y) z
  obtain ⟨_,q,hq,_⟩ := hl p hp (he.symm ▸ hz) 1 zero_lt_one
  exact ⟨loopClass F₂ q,hq.trans he⟩

structure Common (A : Finset (Loop M)) (j : C(↥(space A),Y)) (B : Form M) (D : Form Y) :
    Prop where
  nondeg : D.Nondegenerate
  agrees : ∀ u v, B (induced F₂ (into (space A)) u) (induced F₂ (into (space A)) v) =
    D (induced F₂ j u) (induced F₂ j v)
  away : ∀ c ∈ A, ∀ u, B (cls c) (induced F₂ (into (space A)) u) = 0

variable {j : C(↥(space A),Y)} {B : Form M} {D : Form Y}

/-- 如果内点中的类在原曲面上由缝生成，在封帽曲面上它与每个类的交数都为零。 -/
theorem Common.kill (H : Common A j B D) (ho : Surjective (induced F₂ j))
    (u : H1 F₂ (↥(space A))) (hu : induced F₂ (into (space A)) u ∈ span A) :
    induced F₂ j u = 0 := by
  have hk : induced F₂ j u ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := ho y
    rw [← H.agrees]
    have hspan : span A ≤ LinearMap.ker (B.flip (induced F₂ (into (space A)) v)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,hc,rfl⟩
      exact LinearMap.mem_ker.mpr (H.away c hc v)
    exact LinearMap.mem_ker.mp (hspan hu)
  rw [H.nondeg.ker_eq_bot] at hk
  exact hk

section Reduction
variable [CompactSpace Y] [Nonempty Y] [ChartedSpace Plane Y]
  [CompactSpace M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) M]

/-- 命题 15 的第一步。若封帽面还有短的非零类，提升后在开补集内的
有限族光滑单圈里至少有一条能扩大原来的最大短缝组。 -/
theorem Common.unit (H : Common A j B D) (hA : MaxSystem A)
    (hi : Intrinsic Y) (hl : Lifts j F₂) : UnitSystole Y := by
  intro y p hp
  by_contra hn
  obtain ⟨ε,hε,hp'⟩ := short_slack hp
  obtain ⟨x,q,he,hq⟩ := hl p (hp.trans ENNReal.one_lt_top).ne hn ε hε
  have hz := hA.short_in_complement q (hq.trans_lt hp')
  exact hn (he.symm.trans (H.kill (hl.onto hi) _ hz))

end Reduction

variable {q : ℕ} {T : ℝ}

structure Lifted (A : Finset (Loop M)) (j : C(↥(space A),Y)) (R : Type) [CommRing R]
    (q : ℕ) (T : ℝ) where
  x : Fin q → ↥(space A)
  p : ∀ i, Path (x i) (x i)
  basis : Basis (Fin q) R (H1 R Y)
  represents : ∀ i, basis i = induced R j (loopClass R (p i))
  rect : ∀ i, (p i).length ≠ ⊤
  budget : ∑ i, (p i).length.toReal ≤ T

/-- 逐圈提升，保留同一个基。原参数 T 是所有闭路长度之和的上界。 -/
theorem Lifts.family {R : Type} [CommRing R] [Nontrivial R] (hl : Lifts j R)
    (hq : 0 < q) (y : Fin q → Y) (p : ∀ i, Path (y i) (y i))
    (b : Basis (Fin q) R (H1 R Y)) (hb : ∀ i, b i = loopClass R (p i))
    (hT : 0 ≤ T) (hp : ∑ i, (p i).length ≤ ENNReal.ofReal T)
    {τ : ℝ} (ht : 0 < τ) : Nonempty (Lifted A j R q (T + τ)) := by
  have hf (i : Fin q) : (p i).length ≠ ⊤ :=
    ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp) i (Finset.mem_univ i)
  have hn (i : Fin q) : loopClass R (p i) ≠ 0 := (hb i) ▸ b.ne_zero i
  have hδ : 0 < τ / q := by positivity
  choose x u he hu using fun i => hl (p i) (hf i) (hn i) _ hδ
  have hfin i : (p i).length + ENNReal.ofReal (τ/q) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf i,ENNReal.ofReal_ne_top⟩
  refine ⟨⟨x,u,b,fun i => (hb i).trans (he i).symm,
    fun i => ne_top_of_le_ne_top (hfin i) (hu i),?_⟩⟩
  have hsum := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_sum (fun i _ => hf i), ENNReal.toReal_ofReal hT] at hsum
  calc
    _ ≤ ∑ i, ((p i).length.toReal + τ/q) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := ENNReal.toReal_mono (hfin i) (hu i)
      rwa [ENNReal.toReal_add (hf i) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at h
    _ = (∑ i, (p i).length.toReal) + τ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_div_cancel₀ _ (show (q:ℝ) ≠ 0 by positivity)]
    _ ≤ T + τ := by gcongr

section Surfaces
local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace Y] [Nonempty Y] [ChartedSpace Plane Y]
  [IsManifold J ∞ Y] [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun y : Y => TangentSpace J y)]
  [IsRiemannianManifold J Y]

/-- 命题 15，含秩零情形。Common 及 Lifts 的实际构造见 CapCommon 和 CapApplied。 -/
theorem Common.core (H : Common A j B D) (hA : MaxSystem A)
    (hl : Lifts j F₂) {τ : ℝ} (ht : 0 < τ) :
    Nonempty (Lifted A j F₂ (modTwoRank Y)
      ((32 * surfaceArea Y + modTwoRank Y) * L (modTwoRank Y) + τ)) := by
  by_cases hq : 0 < modTwoRank Y
  · have ha := surfaceArea_pos (M := Y)
    have hL := L_pos hq
    obtain ⟨x,p,b,hb,hp⟩ := surface_core (H.unit hA riemannian_intrinsic hl) hq
    exact hl.family hq x p b hb (by positivity) hp ht
  have he := Nat.eq_zero_of_not_pos hq
  let _ : IsEmpty (Fin (modTwoRank Y)) := Fin.isEmpty_iff.mpr he
  let _ : Module.Finite F₂ (H1 F₂ Y) := surface_H1_finite F₂
  refine ⟨⟨isEmptyElim,fun i => isEmptyElim i,Module.finBasis F₂ (H1 F₂ Y),
    fun i => isEmptyElim i,fun i => isEmptyElim i,?_⟩⟩
  rw [Fintype.sum_empty]
  simpa [he,L] using ht.le

end Surfaces

open BKP.Tree.Paired
namespace Lifted

def original {R : Type} [CommRing R] (C : Lifted A j R q T) (i : Fin q) : RingLoop M :=
  ⟨(C.x i).val,(C.p i).map continuous_subtypeVal⟩

theorem original_length {R : Type} [CommRing R] (C : Lifted A j R q T) (i : Fin q) :
    (C.original i).2.length = (C.p i).length := rfl

theorem original_inside {R : Type} [CommRing R] (C : Lifted A j R q T) (i : Fin q) :
    Set.range (C.original i).2 ⊆ space A := by
  rintro _ ⟨s,rfl⟩
  exact (C.p i s).property

theorem original_class (C : Lifted A j F₂ q T) (i : Fin q) :
    Boundary.cls (C.original i) =
      induced F₂ (into (space A)) (loopClass F₂ (C.p i)) :=
  (induced_loop F₂ (into (space A)) (C.p i)).symm

theorem nonsingular (C : Lifted A j F₂ q T) (H : Common A j B D) :
    (Lattice.intersections B (Boundary.cls ∘ C.original)).det ≠ 0 := by
  have he : Lattice.intersections B (Boundary.cls ∘ C.original) =
      LinearMap.BilinForm.toMatrix C.basis D := by
    ext i k
    rw [LinearMap.BilinForm.toMatrix_apply,C.represents,C.represents]
    change B (Boundary.cls (C.original i)) (Boundary.cls (C.original k)) = _
    rw [C.original_class,C.original_class,H.agrees]
  rw [he]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero C.basis).mp H.nondeg

end Lifted

end BKP.Seam
