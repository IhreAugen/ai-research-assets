module

public import BKP.IntersectionTimePieces

/-!
# 有限个单调局部坐标的平均

每个点至少有一项能够用作局部参数。平均值的一阶增量支配该项，因而局部逆函数不会出现零导数。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding
open scoped Topology

open scoped Classical Bundle ContDiff ENNReal

namespace Parameter

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)


variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {f : ℝ → M}

theorem SmoothOnCurve.finsum {ι : Type*} (T : ι → Tick f) (s : Finset ι) :
    SmoothOnCurve f (fun a => ∑ i ∈ s, (T i).h a) := by
  intro a
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,contMDiffAt_const,Eventually.of_forall (fun _ => by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨w,hw,hz⟩ := (T i).smooth a
    refine ⟨fun x => w x + u x,hw.add hu,?_⟩
    filter_upwards [he,hz] with y h h'
    rw [Finset.sum_insert hi,h,h']
    rfl

/-- C 表示局部坐标的个数。每一点的某个真坐标增量都至多是平均增量的 C 倍。 -/
structure Clock (f : ℝ → M) extends Tick f where
  C : ℝ
  pos : 0 < C
  bound : ∀ s, ∃ T : Tick f, Active f T.h s ∧
    ∀ x y, x ≤ y → T.h y - T.h x ≤ C * (h y - h x)

theorem clock_exists (hf : Continuous f) (hp : ∀ t (n : ℤ), f (t+n) = f t)
    (hw : ∀ a, Nonempty (Window f a)) : Nonempty (Clock f) := by
  let W := fun a => Classical.choice (hw a)
  let T := fun a => (W a).tick hf hp
  let U := fun a => interior {t | Active f (T a).h t}
  have hc : Icc (0:ℝ) 1 ⊆ ⋃ a, U a :=
    fun y _ => mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr ((W y).active hf hp)⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_interior) hc
  have cover (t : ℝ) : ∃ i ∈ s, Active f (T i).h t := by
    let n := ⌊t⌋
    have h : t-n ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t),(sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs h)
    have ha : Active f (T i).h (t-n) := interior_subset hi'
    exact ⟨i,hi,by simpa only [sub_add_cancel] using ha.shift (T := T i) hp n⟩
  let C := (s.card:ℝ)
  have hC : 0 < C := by
    obtain ⟨i,hi,_⟩ := cover 0
    unfold C
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  let A := fun t => (∑ i ∈ s, (T i).h t) / C
  refine ⟨⟨⟨A,?_,?_,?_⟩,C,hC,?_⟩⟩
  · intro a b h
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => (T i).mono h)) hC.le
  · intro a n
    unfold A
    simp only [Tick.shift,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [add_div]
    exact congrArg _ (mul_div_cancel_left₀ (n:ℝ) hC.ne')
  · intro a
    obtain ⟨u,hu,he⟩ := SmoothOnCurve.finsum T s a
    refine ⟨fun x => u x * C⁻¹,hu.mul contMDiffAt_const,?_⟩
    filter_upwards [he] with t ht
    unfold A
    rw [ht,div_eq_mul_inv]
    rfl
  intro a
  obtain ⟨i,hi,ha⟩ := cover a
  refine ⟨T i,ha,?_⟩
  intro x y hxy
  unfold A
  rw [← sub_div,mul_div_cancel₀ _ hC.ne',← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j => (T j).h y - (T j).h x)
    (fun j _ => sub_nonneg.mpr ((T j).mono hxy)) hi


namespace Clock
variable (P : Clock f) (hf : Continuous f)

theorem increasing : StrictMono P.h := by
  intro a b h
  obtain ⟨T,⟨_,_,_,S,hs,hm⟩,hb⟩ := P.bound a
  obtain ⟨x,⟨hx,hx'⟩,hx''⟩ := Filter.nonempty_of_mem (inter_mem
    (mem_nhdsWithin_of_mem_nhds (inter_mem hs (gt_mem_nhds h))) self_mem_nhdsWithin :
    (S ∩ Iio b) ∩ Ioi a ∈ 𝓝[>] a)
  have hh := sub_pos.mpr (hm (mem_of_mem_nhds hs) hx (show a < x from hx''))
  have hax := (mul_pos_iff_of_pos_left P.pos).mp (hh.trans_le (hb a x hx''.le))
  exact (sub_pos.mp hax).trans_le (P.mono (show x < b from hx').le)

theorem shift_int (k : ℤ) : P.h k = P.h 0 + k := by simpa using P.shift 0 k

theorem shift_one (s : ℝ) : P.h (s+1) = P.h s + 1 := by simpa using P.shift s 1

include hf in
theorem onto : Function.Surjective P.h := by
  intro r
  let n := ⌊r-P.h 0⌋
  have hl : (n:ℝ) ≤ r-P.h 0 := Int.floor_le _
  have hh : r-P.h 0 < (n:ℝ)+1 := Int.lt_floor_add_one _
  have h : r ∈ Icc (P.h n) (P.h (n+1:ℝ)) := by
    rw [P.shift_one,P.shift_int]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨s,_,he⟩ := intermediate_value_Icc (show (n:ℝ) ≤ n+1 by linarith)
    (P.toTick.continuous hf).continuousOn h
  exact ⟨s,he⟩

def order (hf : Continuous f) : ℝ ≃o ℝ :=
  P.increasing.orderIsoOfSurjective _ (P.onto hf)

def trace (hf : Continuous f) := f ∘ (P.order hf).symm

theorem trace_apply (t : ℝ) : P.trace hf (P.h t) = f t :=
  congrArg f ((P.order hf).symm_apply_apply t)

theorem trace_continuous : Continuous (P.trace hf) := hf.comp (P.order hf).symm.continuous

theorem trace_period (hp : ∀ s (n : ℤ), f (s+n) = f s) (t : ℝ) (n : ℤ) :
    P.trace hf (t+n) = P.trace hf t := by
  obtain ⟨s,rfl⟩ := P.onto hf t
  rw [← P.shift,P.trace_apply,P.trace_apply,hp]

end Clock

end Parameter
end BKP.Intersection
