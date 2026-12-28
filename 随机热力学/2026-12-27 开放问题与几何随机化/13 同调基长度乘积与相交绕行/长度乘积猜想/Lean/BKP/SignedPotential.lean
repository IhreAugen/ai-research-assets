module
public import BKP.SignedRibbon

/-!
# 双侧横截势与截线平移

选用带正侧的示性函数乘一个有符号的整数。把截线平移到任一内部平行圈时，
局部势之差支撑在一条紧子带上。沿闭路积分时，改变量在首尾抵消。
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

namespace Potential
variable {N ι κ : Type*} [TopologicalSpace N] {x : M} {y : N}

omit [ChartedSpace Plane M] in
/-- 两个势的有权差仅相差一项全局修正时，闭路积分相等。
这里允许比较不同曲面上的闭路。 -/
theorem integral_linear (A : Potential M ι ℤ) (B : Potential N κ ℤ)
    (p : Path x x) (q : Path y y) (a b : ℤ) (f : I → ℤ) (he : f 1 = f 0)
    (h : ∀ t, ∃ i, p t ∈ A.U i ∧ ∃ j, q t ∈ B.U j ∧
      ∀ᶠ s in 𝓝 t, a * A.value i (p s) - b * B.value j (q s) = f s) :
    a * A.functional (loopClass ℤ p) = b * B.functional (loopClass ℤ q) := by
  let u := A.primitive p.toContinuousMap
  let v := B.primitive q.toContinuousMap
  let d := fun t => a * u t - b * v t - f t
  have hd (t : I) : ∀ᶠ s in 𝓝 t, d s = d t := by
    obtain ⟨i,hi,j,hj,hg⟩ := h t
    have ht := hg.self_of_nhds
    filter_upwards [hg,A.primitive_fits p.toContinuousMap t i hi,
      B.primitive_fits q.toContinuousMap t j hj] with s hs hu hv
    change u s - u t = A.value i (p s) - A.value i (p t) at hu
    change v s - v t = B.value j (q s) - B.value j (q t) at hv
    unfold d
    linear_combination a * hu - b * hv + hs - ht
  have h₁ := constant_of_local d hd 1 0
  unfold d at h₁
  rw [he] at h₁
  rw [eval_loop,eval_loop]
  change a * (u 1 - u 0) = b * (v 1 - v 0)
  linear_combination h₁

end Potential

namespace Ribbon
variable (B : Ribbon M) {r : ℝ} {x : M}

def step (r : ℝ) (a : ℤ) (x : M) := if r < B.level x then a else 0

lemma step_local (hr : |r| < B.width) (a : ℤ) (hx : x ∈ B.zone)
    (hne : x ∉ range (B.loop hr)) : ∀ᶠ y in 𝓝 x, B.step r a y = B.step r a x := by
  have hn : B.level x ≠ r := fun he => hne (by rw [B.loop_range hr]; exact ⟨hx,he⟩)
  have h := (B.level_smooth hx).continuousAt
  rcases lt_or_gt_of_ne hn with h'|h'
  · filter_upwards [h.eventually (gt_mem_nhds h')] with y hy
    simp only [step,ite_eq_right (not_lt.mpr (le_of_lt hy)),ite_eq_right (not_lt.mpr h'.le)]
  filter_upwards [h.eventually (lt_mem_nhds h')] with y hy
  exact (ite_eq_left hy).trans (ite_eq_left h').symm

def potential (hr : |r| < B.width) (a : ℤ) : Potential M Bool ℤ where
  U i := if i then B.zone else (range (B.loop hr))ᶜ
  isOpen i := by
    cases i
    · exact (isCompact_range (B.loop hr).continuous).isClosed.isOpen_compl
    exact B.opened
  cover x := by
    by_cases hx : x ∈ range (B.loop hr)
    · rw [B.loop_range hr] at hx
      exact ⟨true,hx.1⟩
    exact ⟨false,hx⟩
  value i x := if i then B.step r a x else 0
  shifts i j x hi hj := by
    cases i <;> cases j
    · exact Eventually.of_forall fun _ => rfl
    · filter_upwards [B.step_local hr a hj hi] with y hy
      simp [hy]
    · filter_upwards [B.step_local hr a hi hj] with y hy
      simp [hy]
    exact Eventually.of_forall fun _ => rfl

theorem quiet (hr : |r| < B.width) (a : ℤ) {y : M} (p : Path y y) (t : I)
    (ht : p t ∉ range (B.loop hr)) : (B.potential hr a).Quiet p t :=
  ⟨false,ht,Eventually.of_forall fun _ => rfl⟩

theorem rescale (hr : |r| < B.width) (a k : ℤ) {y : M} (p : Path y y) :
    (B.potential hr (k*a)).functional (loopClass ℤ p) =
      k * (B.potential hr a).functional (loopClass ℤ p) := by
  rw [← one_mul ((B.potential hr (k*a)).functional _)]
  apply Potential.integral_linear _ _ _ _ _ _ (fun _ => 0) rfl
  intro t
  obtain ⟨i,hi⟩ := (B.potential hr a).cover (p t)
  refine ⟨i,hi,i,hi,Eventually.of_forall (fun s => ?_)⟩
  cases i <;> simp [potential,step,mul_ite]

theorem off_slab (h : 0 ≤ r) (a : ℤ) (hx : x ∉ B.slab r) :
    B.step r a x = B.step 0 a x := by
  by_cases hi : 0 < B.level x
  · have hz : x ∈ B.zone := by
      by_contra hn
      rw [B.level_off hn] at hi
      exact lt_irrefl _ hi
    have ht : r < B.level x := lt_of_not_ge fun he =>
      hx (B.slab_mem hz (by rw [abs_of_pos hi]; exact he))
    simp [step,hi,ht]
  simp only [step,ite_eq_right hi,ite_eq_right (not_lt.mpr ((le_of_not_gt hi).trans h))]

/-- 在同一管带内同步平移截线，所有闭路的整数读数不变。 -/
theorem translate (hr : |r| < B.width) (h : 0 ≤ r) (a : ℤ) {y : M} (p : Path y y) :
    (B.potential hr a).functional (loopClass ℤ p) =
      (B.potential B.center_lt a).functional (loopClass ℤ p) := by
  let d := fun t => B.step r a (p t) - B.step 0 a (p t)
  have he : d 1 = d 0 := by simp [d]
  rw [← one_mul ((B.potential hr a).functional _),
    ← one_mul ((B.potential B.center_lt a).functional _)]
  apply Potential.integral_linear _ _ _ _ _ _ d he
  intro t
  by_cases hx : p t ∈ B.zone
  · refine ⟨true,hx,true,hx,Eventually.of_forall fun _ => ?_⟩
    simp [potential,d]
  have h₁ : p t ∉ range (B.loop hr) := fun ht => hx ((B.loop_range hr ▸ ht :
    p t ∈ {x | x ∈ B.zone ∧ B.level x = r})).1
  have h₂ : p t ∉ range (B.loop B.center_lt) := by
    rw [B.loop_range]
    exact fun hh => hx hh.1
  refine ⟨false,h₁,false,h₂,?_⟩
  have hw : r < B.width := (le_abs_self _).trans_lt hr
  have hs : p t ∉ B.slab r := fun ht => hx (B.slab_sub hw ht)
  filter_upwards [p.continuous.continuousAt.preimage_mem_nhds
    ((B.slab_compact hw).isClosed.isOpen_compl.mem_nhds hs)] with u hu
  simp [potential,d,B.off_slab h a (x := p u) hu]

/-- 非零实数的符号，用作整数系数。零点不在下列跳跃公式的适用范围。 -/
def sgn (d : ℝ) : ℤ := if 0 < d then 1 else -1

theorem sgn_mul {d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) :
    sgn (d*e) = sgn d * sgn e := by
  rcases lt_or_gt_of_ne hd with h|h <;> rcases lt_or_gt_of_ne he with g|g
  · simp [sgn,h.not_gt,g.not_gt,mul_pos_of_neg_of_neg h g]
  · simp [sgn,h.not_gt,g,(mul_neg_of_neg_of_pos h g).not_gt]
  · simp [sgn,h,g.not_gt,(mul_neg_of_pos_of_neg h g).not_gt]
  · simp [sgn,h,g,mul_pos h g]

theorem sgn_neg {d : ℝ} (hd : d ≠ 0) : sgn (-d) = -sgn d := by
  rcases lt_or_gt_of_ne hd with h | h <;> simp [sgn,h,h.not_gt]

theorem sgn_sq (d : ℝ) : sgn d * sgn d = 1 := by
  unfold sgn
  split <;> norm_num

theorem jump_sides (a : ℤ) {g : ℝ → ℝ} {u d : ℝ} (he : g u = r)
    (h : HasDerivAt g d u) (hd : d ≠ 0) :
    ∃ b : ℤ, ∀ᶠ s in 𝓝 u,
      (s < u → (if r < g s then a else 0) = b) ∧
      (u < s → (if r < g s then a else 0) = b + a * sgn d) := by
  have hf := h.sub_const r
  rcases lt_or_gt_of_ne hd with h'|h'
  · refine ⟨a,?_⟩
    filter_upwards [Potential.Signed.bit_pos_deriv
      (g := fun s => -(g s - r)) (by simp [he]) hf.neg (neg_pos.mpr h')] with s hs
    constructor
    · intro h₁
      exact ite_eq_left (sub_pos.mp (neg_neg_iff_pos.mp (hs.1 h₁)))
    intro h₁
    have h₂ := sub_neg.mp (neg_pos.mp (hs.2 h₁))
    simp [sgn,h₂.not_gt,h'.not_gt]
  refine ⟨0,?_⟩
  filter_upwards [Potential.Signed.bit_pos_deriv
    (g := fun s => g s - r) (by simp [he]) hf h'] with s hs
  constructor
  · exact fun h₁ => ite_eq_right (sub_neg.mp (hs.1 h₁)).not_gt
  intro h₁
  simp [sgn,h',sub_pos.mp (hs.2 h₁)]

variable (C : Ribbon M) {s : ℝ}

/-- 非零的横截速度决定整数跳跃。零参数处的左侧取自参数一。 -/
theorem jump (hr : |r| < B.width) (hs : |s| < C.width) (a : ℤ) (t : I)
    (hx : C.loop hs t ∈ range (B.loop hr)) {d : ℝ}
    (h : HasDerivAt (B.level ∘ C.axis s) d t) (hd : d ≠ 0) :
    (B.potential hr a).Jumps (C.loop hs) t (a * sgn d) := by
  rw [B.loop_range] at hx
  obtain ⟨b,hb⟩ := jump_sides a (r := r) hx.2 h hd
  have h₀ := (continuous_subtypeVal.continuousAt (x := t)).eventually hb
  refine ⟨true,hx.1,b,?_,?_⟩
  · by_cases ht : t = 0
    · subst t
      rw [show incoming 0 = 1 by simp [incoming]]
      have he : Tendsto (fun u : I => (u:ℝ)-1) (𝓝 1) (𝓝 ((0:I):ℝ)) := by
        have hh : Continuous (fun u : I => (u:ℝ)-1) := by fun_prop
        simpa using (hh.continuousAt (x := (1:I))).tendsto
      filter_upwards [he.eventually hb] with u hu
      intro h'
      have ht : (u:ℝ)-1 < 0 := sub_neg.mpr h'
      have ha := hu.1 ht
      have hp : C.axis s ((u:ℝ)-1) = C.axis s u :=
        (show C.axis s ((u:ℝ)-1 + 1) = C.axis s ((u:ℝ)-1) from C.period _ hs _).symm.trans
          (by rw [sub_add_cancel])
      change (if r < B.level (C.axis s ((u:ℝ)-1)) then a else 0) = b at ha
      rw [hp] at ha
      exact ha
    rw [show incoming t = t by simp [incoming,ht]]
    filter_upwards [h₀] with u hu
    exact fun h' => hu.1 h'
  filter_upwards [h₀] with u hu
  exact fun h' => hu.2 h'

end Ribbon
end BKP.Intersection
