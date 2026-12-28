module

public import BKP.IntersectionTwoLayers
public import BKP.CoareaBoundaryCut
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# 由截断函数逐次选取横截层

以 Sard 正则值避开先前两轮廓的一切交点，再以交叉图验证分区的端点条件。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter Function unitInterval Singular Manifold Bundle MeasureTheory Coarea.Motion Coarea.Contour
open scoped Topology

open scoped Classical

namespace Mosaic

open scoped ContDiff Bundle


variable {M : Type*} [MetricSpace M] {U : Set M} {x : M} {f : M → ℝ} {t : ℝ}

theorem to_side {p : ℝ → ℝ × ℝ} (hp : Continuous p) {A : Set M}
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (hx : x ∈ e.source)
    (he : p 0 = e x)
    (ha : ∀ r > (0:ℝ), ∀ y ∈ e.source, e y = p r → y ∈ A) : x ∈ closure A := by
  rw [mem_closure_iff]
  intro W ho hw
  let V := e.target ∩ e.symm ⁻¹' W
  have hv : IsOpen V := e.symm.isOpen_inter_preimage ho
  have hm : p 0 ∈ V := by
    rw [he]
    exact ⟨e.map_source hx,(show e.symm (e x) ∈ W by rwa [e.left_inv hx])⟩
  obtain ⟨r,hr,hr'⟩ := Filter.nonempty_of_mem (inter_mem
    (mem_nhdsWithin_of_mem_nhds ((hv.preimage hp).mem_nhds hm)) self_mem_nhdsWithin :
    (p ⁻¹' V) ∩ Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))
  exact ⟨e.symm (p r),hr.2,ha r hr' _ (e.map_target hr.1) (e.right_inv hr.1)⟩

theorem transversality (C : Cross U f x) (ho : IsOpen U) (hf : Continuous f)
    (ht : f x = t) :
    x ∈ closure (frontier U ∩ {y | f y < t}) ∧
    x ∈ closure (frontier U \ closure {y | f y < t}) ∧
    x ∈ closure (frontier {y | f y < t} \ closure U) := by
  have he : (0,t) = C.e x := Prod.ext C.zero.symm ((C.height _ C.mem).trans ht).symm
  refine ⟨to_side (p := fun r => (0,t-r)) (by fun_prop) C.e C.mem (by simpa using he) ?_,
    to_side (p := fun r => (0,t+r)) (by fun_prop) C.e C.mem (by simpa using he) ?_,
    to_side (p := fun r => (-r,t)) (by fun_prop) C.e C.mem (by simpa using he) ?_⟩
  · intro r hr y hy hy'
    refine ⟨(C.toHalfChart.boundary ho hy).mpr (congrArg Prod.fst hy'),?_⟩
    show f y < t
    rw [← C.height y hy,hy']
    exact sub_lt_self t hr
  · intro r hr y hy hy'
    refine ⟨(C.toHalfChart.boundary ho hy).mpr (congrArg Prod.fst hy'),?_⟩
    have hs : closure {y | f y < t} ⊆ {y | f y ≤ t} :=
      closure_minimal (fun _ h => (show f _ < t from h).le) (isClosed_le hf continuous_const)
    intro hz
    have hl : f y ≤ t := hs hz
    rw [← C.height y hy,hy'] at hl
    exact (lt_add_of_pos_right t hr).not_ge hl
  intro r hr y hy hy'
  refine ⟨?_,(C.toHalfChart.outside hy).mpr ?_⟩
  · rw [(isOpen_lt hf (continuous_const (y := t))).frontier_eq]
    refine ⟨to_side (p := fun s => (-r,t-s)) (by fun_prop) C.e hy (by simpa using hy'.symm) ?_,?_⟩
    · intro s hs z hz hz'
      show f z < t
      rw [← C.height z hz,hz']
      exact sub_lt_self t hs
    change ¬ f y < t
    rw [← C.height y hy,hy']
    exact lt_irrefl _
  rw [hy']
  exact neg_lt_zero.mpr hr

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)

variable {ι : Type*} [LinearOrder ι] [Fintype ι]
  [ChartedSpace Plane M] [IsManifold J ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace J x)] [SecondCountableTopology M]

omit [CompactSpace M] in
theorem fresh {s : Finset ι} {V : ι → Set M} (hf : ContMDiff J L ∞ f)
    (hv : ∀ i ∈ s, Tame (V i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i < j → (frontier (V i) ∩ frontier (V j)).Finite) :
    ∃ t ∈ Ioo (0:ℝ) 1, Tame {y | f y < t} ∧
      (∀ i ∈ s, ∀ x ∈ frontier (V i), f x = t → Nonempty (Cross (V i) f x)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → ∀ x ∈ frontier (V i), x ∈ frontier (V j) → f x ≠ t) := by
  have hreg : ∀ᵐ u : ℝ, ∀ x, f x = u → mfderiv J L f x ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (by
      intro y hy
      by_contra hn
      exact hy (fun z h h' => hn ⟨z,h',h⟩)) (Sard.scalar hf)
  have hcross : ∀ᵐ t : ℝ, ∀ i ∈ s, ∀ x ∈ frontier (V i),
      f x = t → Nonempty (Cross (V i) f x) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => (hv i hi).transverse hf
  have hmiss : ∀ᵐ t : ℝ, ∀ i ∈ s, ∀ j ∈ s, i < j →
      t ∉ f '' (frontier (V i) ∩ frontier (V j)) := by
    simp only [ae_all_iff]
    intro i hi j hj h
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using ((hp i hi j hj h).image f).measure_zero volume
  have hi : volume (Ioo (0:ℝ) 1) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr zero_lt_one)).ne'
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
    (ae_restrict_of_ae (hreg.and (hcross.and hmiss)))
  exact ⟨r,hr,tame_cut hf h₁,h₂,fun i hi j hj h x hx hx' he =>
    h₃ i hi j hj h ⟨x,⟨hx,hx'⟩,he⟩⟩

theorem choose_levels (f : ι → M → ℝ) (hf : ∀ i, ContMDiff J L ∞ (f i))
    (s : Finset ι) : ∃ u : ι → ℝ,
    (∀ i ∈ s, u i ∈ Ioo (0:ℝ) 1 ∧ Tame {x | f i x < u i}) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → ∀ x ∈ frontier {x | f i x < u i},
      f j x = u j → Nonempty (Cross {x | f i x < u i} (f j) x)) ∧
    (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → ∀ x ∈ frontier {x | f i x < u i},
      x ∈ frontier {x | f j x < u j} → f k x ≠ u k) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a s ha ih =>
    obtain ⟨u,h₁,h₂,h₃⟩ := ih
    let V := fun i => {x | f i x < u i}
    have hv (i) (hi : i ∈ s) : Tame (V i) := (h₁ i hi).2
    have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) (h : i < j) :
        (frontier (V i) ∩ frontier (V j)).Finite :=
      cross_finite (hv i hi).opened (hf j).continuous (h₂ i hi j hj h)
    obtain ⟨t,ht,ht',hc,hm⟩ := fresh (hf a) hv hp
    let w := Function.update u a t
    have hw : w a = t := Function.update_self _ _ _
    have he (i) (hi : i ∈ s) : w i = u i := Function.update_of_ne (ha i hi).ne _ _
    have before {i j} (hi : i ∈ insert a s) (hj : j ∈ insert a s) (h : i < j) : i ∈ s := by
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · rcases Finset.mem_insert.mp hj with rfl|hj'
        · exact (lt_irrefl _ h).elim
        exact (h.not_ge (ha j hj').le).elim
      exact hi'
    refine ⟨w,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [hw]
        exact ⟨ht,ht'⟩
      rw [he i hi]
      exact h₁ i hi
    · intro i hi j hj h
      have hi' := before hi hj h
      rw [he _ hi']
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hw]
        exact hc i hi'
      rw [he _ hj]
      exact h₂ i hi' j hj h
    intro i hi j hj k hk h h'
    have hi' := before hi hj h
    have hj' := before hj hk h'
    rw [he _ hi',he _ hj']
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [hw]
      exact hm i hi' j hj' h
    rw [he _ hk]
    exact h₃ i hi' j hj' k hk h h'

theorem levels (f : ι → M → ℝ) (hf : ∀ i, ContMDiff J L ∞ (f i)) :
    ∃ t : ι → ℝ, (∀ i, t i ∈ Ioo 0 1) ∧ Layers (fun i => {x | f i x < t i}) := by
  obtain ⟨t,h₁,h₂,h₃⟩ := choose_levels f hf Finset.univ
  simp only [Finset.mem_univ,forall_const] at h₁ h₂ h₃
  refine ⟨t,fun i => (h₁ i).1,fun i => (h₁ i).2.opened,fun i => (h₁ i).2.charts,
    fun i j h => cross_finite (h₁ i).2.opened (hf j).continuous (h₂ i j h),
    ?_,?_⟩
  · exact fun i j k hij hjk x hi hj hk =>
      h₃ i j k hij hjk x hi hj (cut_frontier (hf k).continuous hk)
  intro i j h x hi hj
  have he := cut_frontier (hf j).continuous hj
  obtain ⟨C⟩ := h₂ i j h x hi he
  exact transversality C (h₁ i).2.opened (hf j).continuous he

/-- 任何开覆盖都能细化成上述闭分区。 -/
theorem subordinate (A : M → Set M) (ha : ∀ x, IsOpen (A x)) (hc : ∀ x, x ∈ A x) :
    ∃ (n : ℕ) (D : Patches M (Fin n) (Set (M × M))) (c : Fin n → M),
      ∀ i, D.K i ⊆ A (c i) := by
  have hb (x : M) : ∃ f : M → ℝ, ContMDiff J L ∞ f ∧
      {y | f y = 1} ∈ 𝓝 x ∧ ∀ y ∉ A x, f y = 0 := by
    have h : ({x} : Set M) ⊆ interior (A x) := by
      rw [(ha x).interior_eq]
      exact singleton_subset_iff.mpr (hc x)
    obtain ⟨f,hf,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
      (n := ⊤) isClosed_singleton h
    rw [nhdsSet_singleton] at hf
    exact ⟨f,f.contMDiff,hf,hz⟩
  choose f hf he hz using hb
  let B (x : M) := interior {y | f x y = 1}
  have hcv : univ ⊆ ⋃ x, B x := fun y _ => mem_iUnion.mpr
    ⟨y,mem_interior_iff_mem_nhds.mpr (he y)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B (fun _ => isOpen_interior) hcv
  let c := fun i : Fin s.card => (s.equivFin.symm i).val
  obtain ⟨t,ht,H⟩ := levels (fun i => f (c i)) (fun i => hf (c i))
  have hcov : ∀ x, ∃ i, x ∉ {y | f (c i) y < t i} := by
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    obtain ⟨i,hi⟩ := s.equivFin.symm.surjective ⟨y,hy⟩
    have hc' : c i = y := congrArg Subtype.val hi
    have hf' : f y x = 1 := interior_subset hxy
    refine ⟨i,?_⟩
    change ¬ f (c i) x < t i
    rw [hc',hf']
    exact (ht i).2.not_gt
  obtain ⟨D,hD⟩ := H.patches hcov
  refine ⟨_,D,c,?_⟩
  intro i
  rw [hD]
  intro x hx
  by_contra hn
  exact hx.1 (show f (c i) x < t i by rw [hz _ _ hn]; exact (ht i).1)

end Mosaic
end BKP.Intersection
