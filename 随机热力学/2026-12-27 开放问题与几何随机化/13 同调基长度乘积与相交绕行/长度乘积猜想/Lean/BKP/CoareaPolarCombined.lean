module

public import BKP.CoareaPolarActual
public import BKP.CoareaPolarPaid
public import BKP.SignedCap
public import BKP.SignedCorridor

/-!
# 实际有向曲面上的三块拼装

厚核输入为提升到开补集的整数闭路，要求它们投到封帽面时构成基，
并且在封帽交形式下的矩阵行列式为单位。厚核与其余部分间的
交数、投影行的选择、短穿越圈及最终乘积估计均由现有几何结论给出。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]
  [Nonempty M] [CompactSpace M]

open BKP.Singular BKP.Intersection BKP.Coarea.Oriented BKP.Lattice
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped) (V : SignedVolume M)

theorem core_pair {k l q : ℕ} {B : ℝ} (L : Labelling S k l) :
    letI := G.bundle
    letI := G.smooth
    letI := G.metric h
    letI := G.metric_is h
    letI := h
    ∀ (C : Seam.Lifted A S.put ℤ q B),
      IsUnit (intersections (G.signedVolume h V).form C.basis).det →
      CorePair V.form C.original L.alpha := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  intro C hc
  refine ⟨V.skew,?_,fun i j ↦ L.safe_integer V _ (C.original_inside i) j,?_⟩
  · have he : intersections V.form (clsZ ∘ C.original) =
        intersections (G.signedVolume h V).form C.basis := by
      ext i j
      change V.form (clsZ (C.original i)) (clsZ (C.original j)) =
        (G.signedVolume h V).form (C.basis i) (C.basis j)
      rw [C.represents,C.represents,← G.signed_common h V,
        induced_loop,induced_loop]
      rfl
    rw [he]
    exact hc
  intro i j
  change V.form (loopClass ℤ (L.dbl i).val.path) (loopClass ℤ (L.dbl j).val.path) = 0
  rw [V.form_seam S (L.dbl j) (L.two j),S.seamRead_seam _ _ ℤ _,mul_zero]

theorem normalized_given_lift (hs : S.Framed) (ha : Seam.MaxSystem A)
    (hb : 0 < modTwoRank M) (harea : surfaceArea M = (modTwoRank M : ℝ)) :
    letI := G.bundle
    letI := G.smooth
    letI := G.metric h
    letI := G.metric_is h
    letI := h
    ∀ C : Seam.Lifted A S.put ℤ (modTwoRank S.Capped) (Seam.total M S.Capped),
      IsUnit (intersections (G.signedVolume h V).form C.basis).det →
      HasShortBasis ℤ M (modTwoRank M) (64 * BKP.L (modTwoRank M)) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  let _ := borel S.Capped
  let _ : BorelSpace S.Capped := ⟨rfl⟩
  let _ : Module.Finite ℤ (H1 ℤ M) := finite_H1 riemannian_intrinsic (local_null_ball ℤ)
  let _ := surface_free V.orientable
  intro C hc
  have H := G.core_pair h V S.labelling C hc
  have ho : (odds A).card = 0 := by rw [odds,Seam.oriented_count A V.orientable]; rfl
  have hr := G.reduced_rank h hs ha.1
  have hh : 2 * (evens A).card + (odds A).card ≤ modTwoRank M := by omega
  have hpair : modTwoRank S.Capped + 2 * (evens A).card = modTwoRank M := by omega
  have hD : 32 * surfaceArea S.Capped ≤ 40 * (modTwoRank M : ℝ) := by
    simpa [ho] using G.area_core h harea ha.1 hh
  have hx : ∀ i, (C.original i).2.length ≠ ⊤ := C.rect
  have hcore : ∑ i, (C.original i).2.length.toReal ≤ Seam.total M S.Capped := C.budget
  rcases Nat.eq_zero_or_pos (evens A).card with hk|hk
  · exact normalized_empty hk H riemannian_intrinsic (local_null_length ℤ) hb hpair
      (surface_integral_rank V.orientable) harea hx hD hcore
  obtain ⟨T,ht,Z,⟨E⟩,_⟩ := G.paired_tree h S.labelling hk
  have hL : ∀ i, 0 < toll S.labelling i := Seam.sizes_pos (evens A)
  have hsmall : ∀ i, toll S.labelling i ≤ 1 :=
    (ha.1.sub (show evens A ⊆ A from Finset.filter_subset _ _)).sizes_le
  obtain ⟨P⟩ := certificate Z firstSide secondSide hL
  obtain ⟨β,⟨R⟩⟩ := G.integral_rows h hs ha V.orientable S.labelling hk ht E P
  have hs' (i) : IsUnit (S.labelling.direction V i) := by
    rcases S.labelling.direction_unit V i with he|he <;> simp [he]
  exact normalized_reads P H R riemannian_intrinsic (local_null_length ℤ) hb hpair
    (surface_integral_rank V.orientable) harea hx hD hcore hL hsmall
    (G.treeWeight_nonneg h) (G.treeWeight_bound h harea ha.1 hh)
    (G.reads_integer h hs S.labelling ht V) hs'

end Comparison
end BKP.Tube.System
