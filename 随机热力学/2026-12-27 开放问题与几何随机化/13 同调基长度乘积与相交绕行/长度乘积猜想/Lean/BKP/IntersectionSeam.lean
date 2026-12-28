module

public import BKP.IntersectionContours

/-!
# 简单闭路的几何交数与模二交形式相同

将待考察的简单闭路随同测地线基一起列为测试族。用一组共同的正则零圆，
得到对任意指定局部侧别均成立的行公式。只要求周期延拓逐点可微，不要求单位速度。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding
open scoped Topology

open scoped Bundle ContDiff
open Transversal

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M ι κ : Type*} [MetricSpace M] [ChartedSpace Plane M]


/-- 简单闭路用实直线展开。只要求展开后的函数逐点可微。 -/
structure TestLoop (M : Type*) [MetricSpace M] [ChartedSpace Plane M] where
  base : M
  path : Path base base
  simple : Set.InjOn path (Iio 1)
  diff : ∀ t, MDifferentiableAt L₁ J (Rounding.run path) t

namespace TestLoop
variable (c : TestLoop M)

def trace (f : M → ℝ) : ℝ → ℝ := f ∘ Rounding.run c.path

theorem trace_coe (f : M → ℝ) (t : I) : c.trace f t = f (c.path t) :=
  congrArg f (run_eq _ _)

def cls : H1 F₂ M := loopClass F₂ c.path

variable {A : Potential M ι F₂} (s : A.Signed)
open Potential.Signed

/-- 转移数据以实际测试圈为参数；此处无测地线假设。 -/
structure Meets (c : TestLoop M) : Prop where
  avoid : c.base ∉ s.zeros
  regular : ∀ t : I, c.path t ∈ s.zeros → ∃ i, c.path t ∈ A.U i ∧
    ∃ d ≠ (0:ℝ), HasDerivAt (trace c (s.f i)) d t

namespace Meets

variable {s : A.Signed} {c : TestLoop M} (h : Meets s c)
include h

theorem flip {t : I} (ht : c.path t ∈ s.zeros) :
    ∃ i, c.path t ∈ A.U i ∧ ∃ a : F₂, ∀ᶠ u in 𝓝 t,
      (u < t → c.path u ∉ s.zeros ∧ s.calibrated.value i (c.path u) = a) ∧
      (t < u → c.path u ∉ s.zeros ∧ s.calibrated.value i (c.path u) = a + 1) := by
  obtain ⟨i,hi,d,hne,hd⟩ := h.regular t ht
  have hz : trace c (s.f i) t = 0 := (trace_coe _ _ _).trans (ht i hi)
  obtain ⟨a,ha⟩ := bit_flip hz hd hne
  refine ⟨i,hi,a,?_⟩
  have ho := c.path.continuous.continuousAt.eventually ((A.isOpen i).eventually_mem hi)
  filter_upwards [ho,continuous_subtypeVal.continuousAt.eventually ha] with u hu he
  change ((u:ℝ) < t → _) ∧ ((t:ℝ) < u → _) at he
  simp only [trace_coe] at he
  constructor
  · intro hlt
    have hn := mt (s.mem_zeros hu).mp (he.1 hlt).1
    exact ⟨hn,(s.off hu hn).trans (he.1 hlt).2⟩
  intro hlt
  have hn := mt (s.mem_zeros hu).mp (he.2 hlt).1
  exact ⟨hn,(s.off hu hn).trans (he.2 hlt).2⟩

theorem jump {t : I} (ht : c.path t ∈ s.zeros) : s.calibrated.Jumps c.path t 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [c.path.source] at ht
    exact h.avoid ht
  obtain ⟨i,hi,a,he⟩ := h.flip ht
  refine ⟨i,hi,a,?_,he.mono (fun u hu hlt => (hu.2 hlt).2)⟩
  rw [incoming,ite_eq_right ht0]
  exact he.mono (fun u hu hlt => (hu.1 hlt).2)

theorem finite : (Set.range c.path ∩ s.zeros).Finite := by
  have hfin : (c.path ⁻¹' s.zeros).Finite := by
    apply (s.closed.preimage c.path.continuous).isCompact.finite
    rw [isDiscrete_iff_nhdsNE]
    intro t ht
    obtain ⟨_,_,_,he⟩ := h.flip ht
    rw [inf_principal_eq_bot]
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hne
    exact (lt_or_gt_of_ne (show u ≠ t from hne)).elim
      (fun hlt => (hu.1 hlt).1) (fun hlt => (hu.2 hlt).1)
  exact (hfin.image c.path).subset (by rintro y ⟨⟨t,rfl⟩,hy⟩; exact ⟨t,hy,rfl⟩)

theorem count (hc : Set.InjOn c.path (Iio 1)) :
    A.functional (cls c) = (Set.range c.path ∩ s.zeros).ncard := by
  classical
  rw [cls,← A.shift_loop s.ref c.path]
  change s.calibrated.functional _ = _
  have hf := h.finite
  rw [s.calibrated.count_vertices c.path hc hf.toFinset (fun _ => 1)]
  · rw [Finset.sum_const,nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card _ hf]
  · intro y hy
    exact (hf.mem_toFinset.mp hy).1
  · exact fun _ _ ht => h.jump (hf.mem_toFinset.mp ht).2
  exact fun t ht => s.quiet _ (fun hn => ht (hf.mem_toFinset.mpr ⟨mem_range_self t,hn⟩))

end Meets



variable {s : A.Signed} {c : TestLoop M}

theorem Meets.straddles (h : Meets s c) {x : M}
    (hx : x ∈ Set.range c.path) (hz : x ∈ s.zeros) :
    ∃ g : M → ℝ, Continuous g ∧ Sides.Straddles (Set.range c.path) g 0 x ∧
      ∀ᶠ y in 𝓝 x, g y = 0 → y ∈ s.zeros := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨i,hi,d,hne,hd⟩ := h.regular v hz
  obtain ⟨g,hg,he⟩ := s.extend_local hi
  have hz' : g (c.path v) = 0 := he.self_of_nhds.trans (hz i hi)
  have hv : trace c g v = 0 := (trace_coe _ _ _).trans hz'
  have he' : trace c g =ᶠ[𝓝 (v:ℝ)] trace c (s.f i) := by
    have ht := (run_continuous c.path).continuousAt
      (x := (v:ℝ)) |>.tendsto
    rw [← run_eq c.path v] at he
    exact he.comp_tendsto ht
  have hd := hd.congr_of_eventuallyEq he'
  refine ⟨g,hg,?_,?_⟩
  · intro W hw
    have hw' : ∀ᶠ u : ℝ in 𝓝 (v:ℝ), run c.path u ∈ W := by
      apply (run_continuous c.path).continuousAt
      rw [← run_eq] at hw
      exact hw
    constructor
    · by_contra hn
      apply hne
      apply IsLocalMin.hasDerivAt_eq_zero _ hd
      filter_upwards [hw'] with u hu
      rw [hv]
      exact le_of_not_gt fun h => hn ⟨_, hu, run_mem _ _, h⟩
    · by_contra hn
      apply hne
      apply IsLocalMax.hasDerivAt_eq_zero _ hd
      filter_upwards [hw'] with u hu
      rw [hv]
      exact le_of_not_gt fun h => hn ⟨_, hu, run_mem _ _, h⟩
  filter_upwards [he,(A.isOpen i).mem_nhds hi] with y hy hy' hyz
  exact (s.mem_zeros hy').mpr (hy.symm.trans hyz)

theorem Meets.crosses (h : Meets s c) (D : Contours s.zeros) (S : Sides (Set.range c.path) κ)
    (i : Fin D.n) (t : I) (ht : t < 1) (hx : D.p i t ∈ Set.range c.path) :
    S.Crosses (D.p i) t := by
  have hf := h.finite.subset (inter_subset_inter_right _ (D.subset i))
  obtain ⟨g,hg,hs,hz⟩ := h.straddles hx (D.subset i ⟨t,rfl⟩)
  refine S.crosses_of_straddles _ hg (D.simple i)
    (Sides.finite_preimage _ (D.simple i) hf) ht hx hs ?_
  filter_upwards [hz,D.near (i := i) ⟨t,rfl⟩] with y hy hy' he
  exact hy' (hy he)

theorem Meets.eval (h : Meets s c) (D : Contours s.zeros) (S : Sides (Set.range c.path) κ)
    (hc : Set.InjOn c.path (Iio 1)) :
    S.parity D.cls = A.functional (cls c) := by
  rw [h.count hc]
  exact D.parity S (isCompact_range c.path.continuous).isClosed h.finite (h.crosses D S)


/-- 相对于任意可数指定曲线族，避开全部基点并取横截截面。
只需把基点各视为一条常曲线，沿常曲线不可能有正则零点。 -/
theorem marked_section [IsManifold J ∞ M] [CompactSpace M] [Countable κ]
    (A : Potential M ι F₂) (c : κ → TestLoop M) :
    ∃ s : A.Signed, (∀ x ∈ s.zeros, ∃ i, x ∈ A.U i ∧ mvfderiv J (s.f i) x ≠ 0) ∧
      ∀ j, Meets s (c j) := by
  let G : κ ⊕ κ → ℝ → M := Sum.elim (fun j => Rounding.run (c j).path)
    (fun j _ => (c j).base)
  have hG (k : κ ⊕ κ) (u : ℝ) : MDifferentiableAt L₁ J (G k) u := by
    cases k with
    | inl j => exact (c j).diff u
    | inr j => exact mdifferentiableAt_const
  obtain ⟨s,hs⟩ := A.transverse_section hG
  refine ⟨s,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hr⟩ := hs x hx
    exact ⟨i,hi,hr.1⟩
  intro j
  constructor
  · intro hx
    obtain ⟨i,_,hr⟩ := hs _ hx
    exact hr.2 (.inr j) 0 rfl (mvfderiv_const _)
  intro t ht
  obtain ⟨i,hi,hr⟩ := hs _ ht
  have he : G (.inl j) t = (c j).path t := Rounding.run_eq _ t
  have hd : MDifferentiableAt J L₁ (s.f i) (G (.inl j) t) := by
    rw [he]
    exact (s.smooth i _ hi).mdifferentiableAt (by simp)
  exact ⟨i,hi,(line_deriv (hd.comp _ (hG (.inl j) t)).differentiableAt).mp
    (hr.2 _ _ he)⟩


end TestLoop

variable [IsManifold J ∞ M]

/-- 光滑缝可作为测试闭路。 -/
def TestLoop.ofSeam (c : Seam.Loop M) : TestLoop M where
  base := c.base
  path := c.path
  simple := fun _ h _ h' e => c.simple ⟨bot_le,h⟩ ⟨bot_le,h'⟩ e
  diff t := by
    have h : ContMDiff L₁ J ∞ (Rounding.run c.path) := c.contMDiff continuous_id
    exact (h t).mdifferentiableAt (by simp)

variable [CompactSpace M] [RiemannianBundle (fun x : M => TangentSpace J x)]

/-- 在给定的可数族简单可微圈上同时表示同一个泛函。 -/
theorem TestLoop.dual [Countable κ] (L : H1 F₂ M →ₗ[F₂] F₂) (c : κ → TestLoop M) :
    ∃ (K : Set M) (D : Contours K), ∀ i, ∀ {ι' : Type*} (S : Sides (Set.range (c i).path) ι'),
      S.parity D.cls = L (c i).cls ∧
      ∀ j t, t < 1 → D.p j t ∈ Set.range (c i).path → S.Crosses (D.p j) t := by
  obtain ⟨A,hA⟩ := potential_exists L
  obtain ⟨s,hs,hu⟩ := TestLoop.marked_section A c
  obtain ⟨D⟩ := Contours.of_charts (Potential.Signed.zero_charts hs) s.closed.isCompact
  refine ⟨s.zeros,D,?_⟩
  intro i ι' S
  rw [← hA]
  exact ⟨(hu i).eval D S (c i).simple,(hu i).crosses D S⟩

variable [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M]

/-- 加入简单测地线基，以共同横截族实现给定同调类而非只满足有限个交数。 -/
theorem TestLoop.represent [Countable κ] (u : H1 F₂ M) (c : κ → TestLoop M) :
    ∃ (K : Set M) (D : Contours K), D.cls = u ∧
      ∀ i, ∀ {ι' : Type*} (S : Sides (Set.range (c i).path) ι'),
      S.parity D.cls = surfaceForm M u (c i).cls ∧
      ∀ j t, t < 1 → D.p j t ∈ Set.range (c i).path → S.Crosses (D.p j) t := by
  let B := Classical.choice (geodesic_basis (M := M))
  let b := fun i => TestLoop.ofSeam (geodesicLoop (B.loop i) (B.simple i))
  let e := Sum.elim b c
  obtain ⟨A,hA⟩ := potential_exists (B.form u)
  obtain ⟨s,hs,ht⟩ := marked_section A e
  obtain ⟨D⟩ := Contours.of_charts (Potential.Signed.zero_charts hs) s.closed.isCompact
  refine ⟨s.zeros,D,?_,?_⟩
  · apply B.duality.injective
    change B.form D.cls = B.form u
    refine B.realizes ?_
    intro i
    rw [← B.cls i,← hA]
    exact (ht (.inl i)).eval D (B.flat i).sides (b i).simple
  intro i ι' S
  rw [surfaceForm_basis B,← hA]
  exact ⟨(ht (.inr i)).eval D S (c i).simple,(ht (.inr i)).crosses D S⟩

/-- 给定任一局部侧别标记，所得泛函恰为同调双线性形式的一整行。 -/
theorem surfaceForm_test (c : TestLoop M) (S : Sides (Set.range c.path) ι) :
    surfaceForm M c.cls = S.parity := by
  apply LinearMap.ext
  intro u
  obtain ⟨_,D,hD,h⟩ := TestLoop.represent u (fun _ : Unit => c)
  rw [surfaceForm_symmetric]
  exact (h () S).1.symm.trans (congrArg S.parity hD)

/-- 对任意光滑简单缝和任意标架的行公式，单侧情形也适用。 -/
theorem surfaceForm_seam (c : Seam.Loop M) (S : Sides (Seam.carrier c) ι) :
    surfaceForm M (Seam.cls c) = S.parity := surfaceForm_test (TestLoop.ofSeam c) S

end BKP.Intersection
