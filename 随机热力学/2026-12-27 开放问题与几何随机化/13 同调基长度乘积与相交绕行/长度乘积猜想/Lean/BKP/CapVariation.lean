module
public import BKP.CapDrift

/-!
# 从局部点对估计到所有路径的统一长度估计

分别计算同一条路径在两种映射下的全变差。每个小区间在一张图上，
允许相距很远的两个点在第一种映射下重合。
-/
@[expose] public noncomputable section
namespace BKP.Tube
open Set Filter Function unitInterval
open scoped Topology ENNReal Classical

variable {X M : Type*} [TopologicalSpace X] [MetricSpace M] {k : ℝ}

lemma variation_piece (hk : 0 ≤ k) {f g : I → M} {D : Set I}
    (hp : ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y) ≤ k * dist (f x) (f y)) :
    eVariationOn g D ≤ ENNReal.ofReal k * eVariationOn f D := by
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  refine le_trans (b := ENNReal.ofReal k * ∑ i ∈ Finset.range n,
    edist (f (u (i+1))) (f (u i))) ?_
    (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hu hs) bot_le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal (hp _ (hs _) _ (hs _))

theorem variation_local (hk : 0 ≤ k) (f g : X → M)
    (h : ∀ x, ∀ᶠ z : X × X in 𝓝 (x,x), dist (g z.1) (g z.2) ≤ k * dist (f z.1) (f z.2))
    (p : C(I,X)) :
    eVariationOn (g ∘ p) univ ≤ ENNReal.ofReal k * eVariationOn (f ∘ p) univ := by
  have he (x : X) : ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, dist (g y) (g z) ≤ k * dist (f y) (f z) := by
    obtain ⟨A,ha,B,hb,hs⟩ := mem_nhds_prod_iff.mp (h x)
    refine ⟨interior (A ∩ B),isOpen_interior,mem_interior_iff_mem_nhds.mpr
      (inter_mem ha hb),?_⟩
    exact fun y hy z hz => hs (show (y,z) ∈ A ×ˢ B from
      ⟨(interior_subset hy).1,(interior_subset hz).2⟩)
  choose U ho hu hb using he
  have hc : univ ⊆ ⋃ u, p ⁻¹' U u := fun t _ => mem_iUnion.mpr ⟨p t,hu (p t)⟩
  obtain ⟨t,ht,hm,⟨n,hn⟩,hw⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun u => (ho u).preimage p.continuous) hc
  have hd : univ = Icc (t 0) (t n) := by
    rw [ht,hn n le_rfl]
    exact (Set.eq_univ_of_forall (fun x : I => x.property)).symm
  rw [hd, ← eVariationOn.sum' _ hm, ← eVariationOn.sum' (f ∘ p) hm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨u,hs⟩ := hw i
  exact variation_piece hk (fun _ hx _ hy => hb u _ (hs hx) _ (hs hy))

theorem variation_uniform [CompactSpace X] (hk : 0 ≤ k) (f : X → M) (g : ℝ → X → M)
    (h : ∀ x, ∀ᶠ z : ℝ × X × X in 𝓝 (0,x,x),
      dist (g z.1 z.2.1) (g z.1 z.2.2) ≤ k * dist (f z.2.1) (f z.2.2)) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ p : C(I,X),
      eVariationOn (g u ∘ p) univ ≤ ENNReal.ofReal k * eVariationOn (f ∘ p) univ := by
  let D := {z : ℝ × X × X | dist (g z.1 z.2.1) (g z.1 z.2.2) ≤ k * dist (f z.2.1) (f z.2.2)}
  have hc : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ univ, (u,x,x) ∈ interior D := by
    apply (isCompact_univ (X := X)).eventually_forall_of_forall_eventually
    intro x _
    have hd : Continuous (fun z : ℝ × X => (z.1,z.2,z.2)) := by fun_prop
    exact hd.continuousAt.eventually (isOpen_interior.eventually_mem
      (mem_interior_iff_mem_nhds.mpr (h x)))
  filter_upwards [hc] with u hu p
  apply variation_local hk
  intro x
  have hd : Continuous (fun z : X × X => (u,z)) := by fun_prop
  exact hd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (hu x (mem_univ _)))

end BKP.Tube
