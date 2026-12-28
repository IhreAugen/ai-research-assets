module

public import BKP.IntersectionSection

/-!
# 截面换号与同调泛函求值

在零集外用截面符号校准局部势。每穿过一个正则零点，校准后的势恰好跳一次。
把有限多个指定基点视为常曲线一并要求横截，即可令截面在其上非零。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle MeasureTheory
open scoped Topology

open scoped Bundle ContDiff
open Transversal

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M ι κ : Type*} [MetricSpace M]

namespace Potential.Signed


def bit (r : ℝ) : F₂ := if 0 < r then 1 else 0

theorem bit_neg {r : ℝ} (hr : r ≠ 0) : bit (-r) = bit r + 1 := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · simp [bit,hr.not_gt,neg_pos.mpr hr]
  simp [bit,hr,(neg_neg_of_pos hr).not_gt]
  decide

theorem bit_pos_deriv {g : ℝ → ℝ} {v d : ℝ} (hz : g v = 0) (h : HasDerivAt g d v)
    (hd : 0 < d) :
    ∀ᶠ u in 𝓝 v, (u < v → g u < 0) ∧ (v < u → 0 < g u) := by
  have ht := h.tendsto_slope.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at ht
  filter_upwards [ht] with u hu
  have hp (h : u ≠ v) : 0 < g u / (u-v) := by
    have h' : 0 < slope g v u := hu h
    rwa [slope_def_field,hz,sub_zero] at h'
  constructor
  · intro h
    exact (div_pos_iff.mp (hp h.ne)).resolve_left (fun he =>
      (sub_neg.mpr h).not_gt he.2) |>.1
  intro h
  exact (div_pos_iff.mp (hp h.ne')).resolve_right (fun he =>
    (sub_pos.mpr h).not_gt he.2) |>.1

theorem bit_flip {g : ℝ → ℝ} {v d : ℝ} (hz : g v = 0) (h : HasDerivAt g d v)
    (hd : d ≠ 0) :
    ∃ a : F₂, ∀ᶠ u in 𝓝 v, (u < v → g u ≠ 0 ∧ bit (g u) = a) ∧
      (v < u → g u ≠ 0 ∧ bit (g u) = a + 1) := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · refine ⟨1,?_⟩
    have hh := bit_pos_deriv (g := fun u => -g u) (by simp [hz]) h.neg (neg_pos.mpr hd)
    filter_upwards [hh] with u hu
    constructor
    · intro huv
      have hh := neg_neg_iff_pos.mp (hu.1 huv)
      exact ⟨hh.ne',by simp [bit,hh]⟩
    intro hvu
    have hh := neg_pos.mp (hu.2 hvu)
    exact ⟨hh.ne,by rw [bit,ite_eq_right hh.not_gt]; decide⟩
  refine ⟨0,?_⟩
  filter_upwards [bit_pos_deriv hz h hd] with u hu
  exact ⟨fun huv => ⟨(hu.1 huv).ne,by simp [bit,(hu.1 huv).not_gt]⟩,
    fun hvu => ⟨(hu.2 hvu).ne',by simp [bit,hu.2 hvu]⟩⟩

variable [ChartedSpace Plane M] {A : Potential M ι F₂} (s : A.Signed)

theorem corrected {i j : ι} {x : M} (hi : x ∈ A.U i) (hj : x ∈ A.U j)
    (hx : x ∉ s.zeros) :
    A.value i x - bit (s.f i x) = A.value j x - bit (s.f j x) := by
  rw [s.glue i j x hi hj,transition]
  split
  · next he => rw [he,one_mul]
  · next he =>
    rw [neg_one_mul,bit_neg (mt (s.mem_zeros hj).mpr hx)]
    exact (show ∀ a b c : F₂, a ≠ b → a - (c+1) = b - c by decide) _ _ _ he

def ref (x : M) : F₂ :=
  let i := (A.cover x).choose
  A.value i x - bit (s.f i x)

def calibrated : Potential M ι F₂ := A.shift s.ref

theorem off {i : ι} {x : M} (hi : x ∈ A.U i) (hx : x ∉ s.zeros) :
    s.calibrated.value i x = bit (s.f i x) := by
  have he : A.value i x - bit (s.f i x) = s.ref x :=
    s.corrected hi (A.cover x).choose_spec hx
  change A.value i x - s.ref x = _
  rw [← he,sub_sub_cancel]

theorem quiet {x : M} (p : Path x x) {t : I} (ht : p t ∉ s.zeros) :
    s.calibrated.Quiet p t := by
  obtain ⟨i,hi⟩ := A.cover (p t)
  refine ⟨i,hi,?_⟩
  have hn : s.f i (p t) ≠ 0 := mt (s.mem_zeros hi).mpr ht
  have hc : ContinuousAt (s.f i ∘ p) t :=
    (s.smooth i _ hi).continuousAt.comp p.continuous.continuousAt
  have ho := p.continuous.continuousAt.eventually ((A.isOpen i).eventually_mem hi)
  have he : ∀ᶠ u in 𝓝 t, bit (s.f i (p u)) = bit (s.f i (p t)) := by
    rcases lt_or_gt_of_ne hn with hn|hn
    · filter_upwards [hc.eventually (gt_mem_nhds hn)] with u hu
      simp [bit,hn.not_gt,(show s.f i (p u) < 0 from hu).not_gt]
    filter_upwards [hc.eventually (lt_mem_nhds hn)] with u hu
    simp [bit,hn,show 0 < s.f i (p u) from hu]
  filter_upwards [ho,hc.eventually_ne hn,he] with u hu hx he'
  have h' : p u ∉ s.zeros := mt (s.mem_zeros hu).mp hx
  rw [s.off hu h',s.off hi ht]
  exact he'


/-- 横截条件只处理真正被截面命中的参数。 -/
structure Marked (c : ClosedGeodesic M) : Prop where
  avoid : c.base ∉ s.zeros
  regular : ∀ t : I, c.path t ∈ s.zeros → ∃ i, c.path t ∈ A.U i ∧
    ∃ d ≠ (0:ℝ), HasDerivAt (Ball.trace c (s.f i)) d t

namespace Marked

variable {s : A.Signed} {c : ClosedGeodesic M} (h : s.Marked c)
include h

theorem flip {t : I} (ht : c.path t ∈ s.zeros) :
    ∃ i, c.path t ∈ A.U i ∧ ∃ a : F₂, ∀ᶠ u in 𝓝 t,
      (u < t → c.path u ∉ s.zeros ∧ s.calibrated.value i (c.path u) = a) ∧
      (t < u → c.path u ∉ s.zeros ∧ s.calibrated.value i (c.path u) = a + 1) := by
  obtain ⟨i,hi,d,hne,hd⟩ := h.regular t ht
  have hz : Ball.trace c (s.f i) t = 0 := (Ball.trace_coe _ _ _).trans (ht i hi)
  obtain ⟨a,ha⟩ := bit_flip hz hd hne
  refine ⟨i,hi,a,?_⟩
  have ho := c.path.continuous.continuousAt.eventually ((A.isOpen i).eventually_mem hi)
  filter_upwards [ho,continuous_subtypeVal.continuousAt.eventually ha] with u hu he
  change ((u:ℝ) < t → _) ∧ ((t:ℝ) < u → _) at he
  simp only [Ball.trace_coe] at he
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
    A.functional (Pair.Cls c) = (Set.range c.path ∩ s.zeros).ncard := by
  classical
  rw [Pair.Cls,← A.shift_loop s.ref c.path]
  change s.calibrated.functional _ = _
  have hf := h.finite
  rw [s.calibrated.count_vertices c.path hc hf.toFinset (fun _ => 1)]
  · rw [Finset.sum_const,nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card _ hf]
  · intro y hy
    exact (hf.mem_toFinset.mp hy).1
  · exact fun _ _ ht => h.jump (hf.mem_toFinset.mp ht).2
  exact fun t ht => s.quiet _ (fun hn => ht (hf.mem_toFinset.mpr ⟨mem_range_self t,hn⟩))

end Marked

/-- 相对于任意可数指定曲线族，避开全部基点并取横截截面。
只需把基点各视为一条常曲线，沿常曲线不可能有正则零点。 -/
theorem marked_section [IsManifold J ∞ M] [CompactSpace M] [Countable κ]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] (A : Potential M ι F₂) (c : κ → ClosedGeodesic M) :
    ∃ s : A.Signed, (∀ x ∈ s.zeros, ∃ i, x ∈ A.U i ∧ mvfderiv J (s.f i) x ≠ 0) ∧
      ∀ j, s.Marked (c j) := by
  let G : κ ⊕ κ → ℝ → M := Sum.elim (fun j => Rounding.run (c j).path)
    (fun j _ => (c j).base)
  have hG (k : κ ⊕ κ) (u : ℝ) : MDifferentiableAt L₁ J (G k) u := by
    cases k with
    | inl j => exact run_mdiff (c j) u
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

end Potential.Signed

end BKP.Intersection
