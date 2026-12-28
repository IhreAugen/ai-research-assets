module

public import BKP.CoareaPolarShort

/-!
# 不要求光滑参数的截面读数

只要求在截面的每个零点附近，局部标量在简单圈上单射。
像的规则性与参数速度无关。沿原参数，标量是区间上的连续单射，
所以严格单调。由此可同时计算两个方向的模二交数。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Intersection BKP.Singular
open BKP.Intersection.Potential.Signed
open scoped Classical Topology

namespace BKP.Coarea.Nest

variable {X ι κ : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {A : Potential X ι F₂} {a : X} {s : A.Signed} {p : Path a a}

structure Meets (s : A.Signed) (p : Path a a) : Prop where
  simple : InjOn p (Iio 1)
  avoid : a ∉ s.zeros
  reg : ∀ x ∈ range p, x ∈ s.zeros → ∃ i, x ∈ A.U i ∧
    ∃ V ∈ 𝓝 x, InjOn (s.f i) (V ∩ range p)

namespace Meets

variable (h : Meets s p)
include h

theorem interior {t : I} (ht : p t ∈ s.zeros) : t ∈ Ioo (0:I) 1 := by
  have h₀ : t ≠ 0 := by rintro rfl; rw [p.source] at ht; exact h.avoid ht
  have h₁ : t ≠ 1 := by rintro rfl; rw [p.target] at ht; exact h.avoid ht
  exact ⟨lt_of_le_of_ne bot_le h₀.symm,lt_of_le_of_ne le_top h₁⟩

theorem coord {t : I} (ht : p t ∈ s.zeros) :
    ∃ (i : ι), p t ∈ A.U i ∧ ∃ V ∈ 𝓝 t,
      ContinuousOn (s.f i ∘ p) V ∧ InjOn (s.f i ∘ p) V := by
  obtain ⟨i,hi,V,hv,he⟩ := h.reg _ (mem_range_self t) ht
  let D := p ⁻¹' (V ∩ A.U i) ∩ Iio 1
  have hd : D ∈ 𝓝 t := inter_mem (p.continuous.continuousAt.preimage_mem_nhds
    (inter_mem hv ((A.isOpen i).mem_nhds hi))) (Iio_mem_nhds (h.interior ht).2)
  exact ⟨i,hi,D,hd,fun _ hu ↦ ((s.smooth i _ hu.1.2).continuousAt.comp
    p.continuous.continuousAt).continuousWithinAt,
    he.comp (h.simple.mono inter_subset_right) (fun u hu ↦ ⟨hu.1.1,mem_range_self u⟩)⟩

theorem flip {t : I} (ht : p t ∈ s.zeros) :
    ∃ i, p t ∈ A.U i ∧ ∃ a : F₂, ∀ᶠ u in 𝓝 t,
      (u < t → p u ∉ s.zeros ∧ s.calibrated.value i (p u) = a) ∧
      (t < u → p u ∉ s.zeros ∧ s.calibrated.value i (p u) = a + 1) := by
  obtain ⟨i,hi,V,hv,hcont,hinj⟩ := h.coord ht
  obtain ⟨l,r,hl,hr,hs⟩ := Line.inner_interval (h.interior ht) hv
  have hm := (hcont.mono hs).strictMonoOn_of_injOn_Icc' (hl.trans hr).le (hinj.mono hs)
  have hz : (s.f i ∘ p) t = 0 := ht i hi
  have hpos (u : I) (hu : p u ∈ A.U i) (he : 0 < (s.f i ∘ p) u) :
      p u ∉ s.zeros ∧ s.calibrated.value i (p u) = 1 := by
    have hn := mt (s.mem_zeros hu).mp he.ne'
    exact ⟨hn,(s.off hu hn).trans (ite_eq_left he)⟩
  have hneg (u : I) (hu : p u ∈ A.U i) (he : (s.f i ∘ p) u < 0) :
      p u ∉ s.zeros ∧ s.calibrated.value i (p u) = 0 := by
    have hn := mt (s.mem_zeros hu).mp he.ne
    exact ⟨hn,(s.off hu hn).trans (ite_eq_right he.not_gt)⟩
  have ho := p.continuous.continuousAt.eventually ((A.isOpen i).eventually_mem hi)
  have he : t ∈ Icc l r := ⟨hl.le,hr.le⟩
  rcases hm with h₁|h₂
  · refine ⟨i,hi,0,?_⟩
    filter_upwards [ho,Icc_mem_nhds hl hr] with u hu hv'
    rw [zero_add]
    exact ⟨fun ht' ↦ hneg _ hu ((h₁ hv' he ht').trans_eq hz),
      fun ht' ↦ hpos _ hu (hz.symm.trans_lt (h₁ he hv' ht'))⟩
  refine ⟨i,hi,1,?_⟩
  filter_upwards [ho,Icc_mem_nhds hl hr] with u hu hv'
  rw [show (1:F₂) + 1 = 0 by decide]
  exact ⟨fun ht' ↦ hpos _ hu (hz.symm.trans_lt (h₂ hv' he ht')),
    fun ht' ↦ hneg _ hu ((h₂ he hv' ht').trans_eq hz)⟩


theorem jump {t : I} (ht : p t ∈ s.zeros) : s.calibrated.Jumps p t 1 := by
  obtain ⟨i,hi,b,he⟩ := h.flip ht
  refine ⟨i,hi,b,?_,he.mono (fun u hu hlt ↦ (hu.2 hlt).2)⟩
  rw [incoming,ite_eq_right (h.interior ht).1.ne']
  exact he.mono (fun u hu hlt ↦ (hu.1 hlt).2)

theorem finite : (range p ∩ s.zeros).Finite := by
  apply ((isCompact_range p.continuous).inter_right s.closed).finite
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  obtain ⟨i,hi,V,hv,he⟩ := h.reg _ hx.1 hx.2
  rw [inf_principal_eq_bot]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hv,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((A.isOpen i).mem_nhds hi)] with y hy hne hyi hy'
  exact hne (he ⟨hy,hy'.1⟩ ⟨mem_of_mem_nhds hv,hx.1⟩
    ((hy'.2 i hyi).trans (hx.2 i hi).symm))

theorem count : A.functional (loopClass F₂ p) = (range p ∩ s.zeros).ncard := by
  rw [← A.shift_loop s.ref p]
  change s.calibrated.functional _ = _
  have hf := h.finite
  rw [s.calibrated.count_vertices p h.simple hf.toFinset (fun _ ↦ 1)]
  · rw [Finset.sum_const,nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card _ hf]
  · exact fun _ hy ↦ (hf.mem_toFinset.mp hy).1
  · exact fun _ _ ht ↦ h.jump (hf.mem_toFinset.mp ht).2
  exact fun t ht ↦ s.quiet _ (fun hn ↦ ht (hf.mem_toFinset.mpr ⟨mem_range_self t,hn⟩))

theorem straddles {x : X} (hx : x ∈ range p) (hz : x ∈ s.zeros) :
    ∃ g : X → ℝ, Continuous g ∧ Sides.Straddles (range p) g 0 x ∧
      ∀ᶠ y in 𝓝 x, g y = 0 → y ∈ s.zeros := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨i,hi,V,hv,hc,he⟩ := h.coord hz
  obtain ⟨g,hg,hg'⟩ := s.extend_local hi
  refine ⟨g,hg,?_,?_⟩
  · intro W hw
    let D := V ∩ p ⁻¹' (W ∩ {y | g y = s.f i y})
    have hd : D ∈ 𝓝 t := inter_mem hv
      (p.continuous.continuousAt.preimage_mem_nhds (inter_mem hw hg'))
    have h0 := Line.real_interior (h.interior hz) hd
      (hc.mono inter_subset_left) (he.mono inter_subset_left)
    rw [Function.comp_apply,hz i hi] at h0
    obtain ⟨u,⟨v,hv',rfl⟩,hu⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds h0) self_mem_nhdsWithin :
        (s.f i ∘ p) '' D ∩ Iio 0 ∈ 𝓝[<] (0:ℝ))
    obtain ⟨u,⟨w,hw',rfl⟩,hw⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds h0) self_mem_nhdsWithin :
        (s.f i ∘ p) '' D ∩ Ioi 0 ∈ 𝓝[>] (0:ℝ))
    exact ⟨⟨_,hv'.2.1,mem_range_self v,hv'.2.2.trans_lt hu⟩,
      ⟨_,hw'.2.1,mem_range_self w,hw.trans_eq hw'.2.2.symm⟩⟩
  filter_upwards [hg',(A.isOpen i).mem_nhds hi] with y hy hy' he'
  exact (s.mem_zeros hy').mpr (hy.symm.trans he')

theorem crosses (D : Contours s.zeros) (S : Sides (range p) κ)
    (i : Fin D.n) (t : I) (ht : t < 1) (hx : D.p i t ∈ range p) :
    S.Crosses (D.p i) t := by
  have hf := h.finite.subset (inter_subset_inter_right _ (D.subset i))
  obtain ⟨g,hg,hs,hz⟩ := h.straddles hx (D.subset i ⟨t,rfl⟩)
  refine S.crosses_of_straddles _ hg (D.simple i)
    (Sides.finite_preimage _ (D.simple i) hf) ht hx hs ?_
  filter_upwards [hz,D.near (i := i) ⟨t,rfl⟩] with y hy hy' he
  exact hy' (hy he)

theorem eval (D : Contours s.zeros) (S : Sides (range p) κ) :
    S.parity D.cls = A.functional (loopClass F₂ p) := by
  rw [h.count]
  exact D.parity S (isCompact_range p.continuous).isClosed h.finite (h.crosses D S)

end Meets
end BKP.Coarea.Nest
