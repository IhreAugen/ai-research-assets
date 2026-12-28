module

public import BKP.IntersectionTimeInverse

/-!
# 局部实坐标的定向与归一化

在零曲线的小区间上实坐标严格单调。反向时同时反转实坐标与逆参数，再作一次仿射归一化。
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

/-- 只需在曲线的像上局部互逆，不要求环境中有全局定义函数。 -/
def Axes (K : Set M) : Prop := ∀ x ∈ K, ∃ (u : M → ℝ) (v : ℝ → M),
  ∀ᶠ y in 𝓝 x, y ∈ K →
    ContMDiffAt J L ∞ u y ∧ ContMDiffAt L J ∞ v (u y) ∧ v (u y) = y

private theorem normalize {l a r : ℝ} {u : M → ℝ} {v : ℝ → M}
    (hr : a - 1/3 < l ∧ l < a ∧ a < r ∧ r < a + 1/3)
    (hs : ∀ t ∈ Icc l r, ContMDiffAt J L ∞ u (f t) ∧
      ContMDiffAt L J ∞ v (u (f t)) ∧ v (u (f t)) = f t)
    (hm : StrictMonoOn (u ∘ f) (Icc l r)) : Nonempty (Window f a) := by
  have ha : a ∈ Icc l r := ⟨hr.2.1.le,hr.2.2.1.le⟩
  have hlr := ha.1.trans ha.2
  let z := u (f a)
  have hl : u (f l) < z := hm (left_mem_Icc.mpr hlr) ha hr.2.1
  have hh : z < u (f r) := hm ha (right_mem_Icc.mpr hlr) hr.2.2.1
  let c := min (z-u (f l)) (u (f r)-z)
  have hc : 0 < c := lt_min (sub_pos.mpr hl) (sub_pos.mpr hh)
  let U := fun y => (u y-z)/c + 1/2
  let V := fun t => (t-1/2)*c+z
  have hi (x : M) : V (U x) = u x := by
    unfold V U
    rw [add_sub_cancel_right,div_mul_cancel₀ _ hc.ne',sub_add_cancel]
  refine ⟨⟨l,r,hr,U,v ∘ V,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s hs t ht h
    exact add_lt_add_left (div_lt_div_of_pos_right (sub_lt_sub_right (hm hs ht h) z) hc) _
  · unfold U
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hc]
    linarith [show c ≤ z-u (f l) from min_le_left _ _]
  · unfold U
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hc]
    linarith [show c ≤ u (f r)-z from min_le_right _ _]
  · simp [U,z]
  · intro t ht
    unfold U
    simp only [div_eq_mul_inv]
    exact (((hs t ht).1.sub contMDiffAt_const).mul contMDiffAt_const).add contMDiffAt_const
  · intro t ht
    have hv : ContMDiffAt L J ∞ v (V (U (f t))) := by rw [hi]; exact (hs t ht).2.1
    exact hv.comp _ (contMDiffAt_iff_contDiffAt.mpr (by unfold V; fun_prop))
  · intro t ht
    rw [Function.comp_apply,hi]
    exact (hs t ht).2.2

theorem Axes.window {K : Set M} (A : Axes K) {x : M} {p : Path x x}
    (hp : Simple p) (hk : range p ⊆ K) (a : ℝ) : Nonempty (Window (run p) a) := by
  obtain ⟨u,v,hu⟩ := A _ (hk (run_mem p a))
  obtain ⟨d,hd,hr⟩ := Metric.eventually_nhds_iff.mp
    ((run_continuous p).continuousAt.eventually hu)
  let e := min (d/2) (1/4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he' : e < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he'' : e < 1/3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let l := a-e
  let r := a+e
  have h : a - 1/3 < l ∧ l < a ∧ a < r ∧ r < a + 1/3 := by
    unfold l r
    constructor <;> [linarith; exact ⟨by linarith, by linarith, by linarith⟩]
  have hl := (h.2.1.trans h.2.2.1).le
  have hs (t : ℝ) (ht : t ∈ Icc l r) := hr (y := t) (by
    rw [Real.dist_eq,abs_lt]
    unfold l r at ht
    constructor <;> linarith [ht.1,ht.2]) (hk (run_mem p t))
  have hc : ContinuousOn (u ∘ run p) (Icc l r) :=
    fun t ht => ((hs t ht).1.continuousAt.comp (run_continuous p).continuousAt).continuousWithinAt
  have hi : InjOn (u ∘ run p) (Icc l r) := by
    intro s hs' t ht' hz
    apply coe_short (by
      rw [abs_lt]
      constructor <;> linarith [h.1,h.2.2.2,hs'.1,hs'.2,ht'.1,ht'.2])
    apply hp
    exact ((hs s hs').2.2.symm.trans (congrArg v hz)).trans (hs t ht').2.2
  rcases hc.strictMonoOn_of_injOn_Icc' hl hi with hm|hm
  · exact normalize h hs hm
  · apply normalize (u := fun y => -u y) (v := fun t => v (-t)) h
    · intro t ht
      refine ⟨(hs t ht).1.neg,?_,by simpa using (hs t ht).2.2⟩
      have hv : ContMDiffAt L J ∞ v (- -u (run p t)) := by
        rw [neg_neg]
        exact (hs t ht).2.1
      exact hv.comp _ (f := fun z : ℝ => -z) (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
    · intro s hs t ht hst
      exact neg_lt_neg (hm hs ht hst)

end Parameter
end BKP.Intersection
