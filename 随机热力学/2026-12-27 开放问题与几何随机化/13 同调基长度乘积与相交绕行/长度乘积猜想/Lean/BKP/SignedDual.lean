module
public import BKP.SignedRead
public import BKP.IntersectionFree
public import BKP.IntersectionCrossingKernel
public import BKP.CoareaPolarLabels

/-!
# 整数交形式的非退化性与原始缝子格

模二非退化性只给出根中元素可除以二。除二后仍在根中；
在每个整坐标上无穷递降，若同调自由，则根为零。
另一方向，实际横弧给缝的整系数左逆，不用同调自由性。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Intersection

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 95000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace M] [Nonempty M]

namespace SignedVolume
variable (V : SignedVolume M)

theorem halve_radical {z : H1 ℤ M} (h : ∀ w, V.form z w = 0) :
    ∃ y : H1 ℤ M, (2:ℤ) • y = z ∧ ∀ w, V.form y w = 0 := by
  have hz : fromInt F₂ z = 0 := by
    apply (surfaceForm_nondegenerate (M := M)).1
    intro w
    obtain ⟨w,rfl⟩ := fromInt_surjective 2 M w
    rw [← V.form_reduce,h,Int.cast_zero]
  obtain ⟨y,hy⟩ := (fromInt_zero_iff 2 z).mp hz
  norm_num at hy
  refine ⟨y,hy,fun w => ?_⟩
  have hw := h w
  rw [← hy,map_smul,LinearMap.smul_apply,smul_eq_mul] at hw
  omega

theorem silent {z : H1 ℤ M} (h : ∀ w, V.form z w = 0) (f : H1 ℤ M →ₗ[ℤ] ℤ) :
    f z = 0 := by
  induction hv : (f z).natAbs using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    obtain ⟨y,hy,h'⟩ := V.halve_radical h
    have he := congrArg f hy
    rw [map_smul,smul_eq_mul] at he
    by_contra hn
    have := ih (f y).natAbs (by omega) h' rfl
    omega

theorem nondegenerate : V.form.Nondegenerate := by
  have left (z : H1 ℤ M) (h : ∀ w, V.form z w = 0) : z = 0 := by
    let B := surface_integral_basis V.orientable
    apply B.ext_elem
    intro i
    rw [← B.coord_apply,← B.coord_apply,map_zero]
    exact V.silent h _
  exact ⟨fun _ h => left _ h,fun z h => left z (fun w => by rw [V.skew,h,neg_zero])⟩

end SignedVolume

end BKP.Intersection
open BKP.Intersection
namespace BKP.Tube.System
local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)

theorem half_width : S.width / 2 ∈ Ioo 0 S.width :=
  ⟨half_pos S.pos,half_lt_self S.pos⟩

variable [IsManifold J ∞ M] (V : SignedVolume M)

include V in
theorem positiveSign (i : ↥A) : (S.band i).sign = 1 :=
  AreaForm.band_sign (S.band i) V.orientable

def factorAt (i : ↥A) := (Ribbon.ofSystem S i (S.positiveSign V i)).face V

theorem factorAt_unit (i : ↥A) : S.factorAt V i = 1 ∨ S.factorAt V i = -1 :=
  (Ribbon.ofSystem S i (S.positiveSign V i)).face_unit V

theorem factorAt_sq (i : ↥A) : S.factorAt V i * S.factorAt V i = 1 := by
  rcases S.factorAt_unit V i with h|h <;> rw [h] <;> decide

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] (hc : IsPathConnected (Seam.space A))

/-- 从正半带到负半带后在补集内闭合，并修正坐标的定向。 -/
def signedDual (i : ↥A) :=
  S.factorAt V i • loopClass ℤ (S.crossLoop (S.positiveSign V) S.half_width hc i)

variable [CompactSpace M] [Nonempty M]

theorem signedDual_value (i j : ↥A) :
    V.form (S.signedDual V hc i) (loopClass ℤ j.val.path) = if i = j then 1 else 0 := by
  rw [signedDual,map_smul,LinearMap.smul_apply,smul_eq_mul,V.form_seam S j (S.positiveSign V j)]
  change S.factorAt V i * (S.factorAt V j * S.readCuts ℤ (S.positiveSign V)
    (loopClass ℤ (S.crossLoop (S.positiveSign V) S.half_width hc i)) j) = _
  rw [S.crossLoop_value]
  split
  · next h => subst j; rw [mul_one,S.factorAt_sq]
  simp

namespace Labelling
variable {S : System A} {k l : ℕ} (L : Labelling S k l)

/-- 与原方向一致的双侧缝整同调类。 -/
def alphaZ (i : Fin k) := loopClass ℤ (L.alpha i).2

def alphaMap : (Fin k → ℤ) →ₗ[ℤ] H1 ℤ M where
  toFun w := ∑ i, w i • L.alphaZ i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

def alphaRet : H1 ℤ M →ₗ[ℤ] (Fin k → ℤ) :=
  LinearMap.pi (fun i => V.form (S.signedDual V hc (L.dbl i)))

theorem alphaRet_eval (i j : Fin k) :
    L.alphaRet V hc (L.alphaZ j) i = if i = j then 1 else 0 := by
  change V.form (S.signedDual V hc (L.dbl i)) (loopClass ℤ (L.dbl j).val.path) = _
  simp only [S.signedDual_value,L.dbl_inj.eq_iff]

theorem alphaRetract (w : Fin k → ℤ) : L.alphaRet V hc (L.alphaMap w) = w := by
  ext i
  change L.alphaRet V hc (∑ j, w j • L.alphaZ j) i = _
  simp [map_sum,Finset.sum_apply,map_smul,L.alphaRet_eval]

include V hc in
theorem alpha_linear : LinearIndependent ℤ L.alphaZ := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have h := L.alphaRetract V hc w
  change L.alphaMap w = 0 at hw
  rw [hw,map_zero] at h
  exact congrFun h.symm i

omit [CompactSpace M] [Nonempty M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] in
theorem alpha_range : LinearMap.range L.alphaMap = Submodule.span ℤ (range L.alphaZ) := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    change (∑ i, w i • L.alphaZ i) ∈ _
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ (w i) (Submodule.subset_span (mem_range_self i))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i 1,?_⟩
  change (∑ j, (Pi.single i 1 : Fin k → ℤ) j • L.alphaZ j) = L.alphaZ i
  simp [Pi.single_apply]

/-- 任意整同调中的直和分解。无需先知道环境同调自由。 -/
theorem alpha_split : IsCompl (Submodule.span ℤ (range L.alphaZ))
    (LinearMap.ker (L.alphaRet V hc)) := by
  rw [← L.alpha_range]
  constructor
  · apply disjoint_iff.mpr
    apply bot_unique
    rintro _ ⟨⟨w,rfl⟩,h⟩
    have hw := LinearMap.mem_ker.mp h
    rw [L.alphaRetract] at hw
    exact show L.alphaMap w = 0 by rw [hw,map_zero]
  apply codisjoint_iff.mpr
  apply top_unique
  intro x _
  apply Submodule.mem_sup.mpr
  exact ⟨_,⟨L.alphaRet V hc x,rfl⟩,x - L.alphaMap (L.alphaRet V hc x),
    LinearMap.mem_ker.mpr (by rw [map_sub,L.alphaRetract,sub_self]),add_sub_cancel _ _⟩

include V hc in
theorem alpha_primitive {n : ℤ} (hn : n ≠ 0) {z : H1 ℤ M}
    (h : n • z ∈ Submodule.span ℤ (range L.alphaZ)) :
    z ∈ Submodule.span ℤ (range L.alphaZ) := by
  rw [← L.alpha_range] at h ⊢
  obtain ⟨w,hw⟩ := h
  have he := congrArg (L.alphaRet V hc) hw
  rw [L.alphaRetract,map_smul] at he
  refine ⟨L.alphaRet V hc z,?_⟩
  have hd : n • (L.alphaMap (L.alphaRet V hc z) - z) = 0 := by
    rw [smul_sub,← map_smul,← he,hw,sub_self]
  exact sub_eq_zero.mp (two_torsion_free V.orientable (surface_torsion_twice hn hd))

end Labelling

end BKP.Tube.System
