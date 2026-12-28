module

public import BKP.IntersectionBranches

/-!
# 简单多边形的交数对称性

不要求任何横截扰动，允许相切、局部重合和整圈重合。每个公共点附近
两条折线共用一个横坐标。两种读数在每个半轴上相加都得到同一个常数。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


namespace PlaneRays

/-- 折线的两支改用到原点的横向距离作参数。 -/
def rise (m n : ℝ) (a : F₂) := if a = 1 then m else -n

theorem bend_rise (m n t : ℝ) : bend m n t = rise m n (sign t) * |t| := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [bend_neg ht,sign_neg ht,abs_of_neg ht]
    simp [rise]
  · simp
  rw [bend_pos ht,sign_pos ht,abs_of_pos ht]
  simp [rise]

theorem bend_ne {m n t : ℝ} (ht : t ≠ 0) (h : rise m n (sign t) ≠ 0) :
    bend m n t ≠ 0 := by
  rw [bend_rise]
  exact mul_ne_zero h (abs_ne_zero.mpr ht)

theorem sign_scale (r : ℝ) {t : ℝ} (ht : 0 < t) : sign (r*t) = sign r := by
  simp [sign,mul_pos_iff_of_pos_right ht]

theorem sign_opposite {r : ℝ} (hr : r ≠ 0) : sign r + sign (-r) = 1 := by
  rcases lt_or_gt_of_ne hr with h|h
  · rw [sign_neg h,sign_pos (neg_pos.mpr h),zero_add]
  rw [sign_pos h,sign_neg (neg_neg_of_pos h),add_zero]

end PlaneRays

open PlaneRays

namespace FlatLoop

variable {X : Type*} [MetricSpace X] (c d : FlatLoop X) {x : X}
  {e : OpenPartialHomeomorph X P} {m n : ℝ} {s t : I}

/-- 在同一半轴上斜率恰为零时，两条折线在该半轴的内部局部重合。
图册的两个任意侧标记在曲线外的和为常数，因而修正后的两个势值之和
在重合弧上恰好是这个常数加一。 -/
theorem shared_branch (hc : BendAt c.carrier x e 0 0) (hd : BendAt d.carrier x e m n)
    (i : c.Index) (j : d.Index) {b k : F₂}
    (hbc : ∀ᶠ y in 𝓝 x, y ∉ c.carrier → c.sides.side i y = b + PlaneRays.sign (e y).2)
    (hkd : ∀ᶠ y in 𝓝 x, y ∉ d.carrier → d.sides.side j y =
      k + PlaneRays.sign ((e y).2 - bend m n (e y).1)) :
    ∀ᶠ y in 𝓝 x, y ∈ c.sides.U i → y ∈ d.sides.U j →
      y ∈ c.carrier → y ∈ d.carrier → (e y).1 ≠ 0 → rise m n (horizontal e y) = 0 →
        c.first.value i y + (c.second d).value j y = b + k + 1 := by
  have ha : ∀ᶠ y in 𝓝 x, y ∈ c.carrier ↔ (e y).2 = 0 := by
    simpa [bend] using hc.graph
  filter_upwards [e.open_source.mem_nhds hc.mem, eventually_eventually_nhds.mpr ha,
    eventually_eventually_nhds.mpr hd.graph, eventually_eventually_nhds.mpr hbc,
    eventually_eventually_nhds.mpr hkd] with y hye h₁ h₂ h₃ h₄ hi hj hyc hyd hn hr
  apply c.common_value d i j hi hj hyc hyd
  have ht := (e.continuousAt hye).fst.tendsto.eventually (sign_near hn)
  filter_upwards [h₁,h₂,h₃,h₄,ht] with z hz₁ hz₂ hz₃ hz₄ hz₅ hzc
  have hz : bend m n (e z).1 = 0 := by
    rw [bend_rise,hz₅,show rise m n (PlaneRays.sign (e y).1) = 0 from hr,zero_mul]
  have hzd : z ∉ d.carrier := fun h => hzc (hz₁.mpr ((hz₂.mp h).trans hz))
  refine ⟨hzd,?_⟩
  rw [hz₃ hzc,hz₄ hzd,hz,sub_zero]
  exact (show ∀ b k r : F₂, b + r + (k + r) = b + k by decide) _ _ _


/-- 关键局部等式。在上下分离的一侧，一条圈看到另一条在上方，
另一条必看到第一条在下方。重合的一侧由上面的参照修正给出相同的和。 -/
theorem paired_branches (hc : BendAt c.carrier x e 0 0) (hd : BendAt d.carrier x e m n)
    (hs : s < 1) (hx : c.path s = x) (i : c.Index) (j : d.Index)
    (hi : x ∈ c.sides.U i) (hj : x ∈ d.sides.U j) :
    ∃ A B : F₂ → F₂, A 0 + A 1 = B 0 + B 1 ∧
      (∀ᶠ y in 𝓝 x, y ∈ d.carrier → y ≠ x → c.first.value i y = A (horizontal e y)) ∧
      (∀ᶠ y in 𝓝 x, y ∈ c.carrier → y ≠ x → (c.second d).value j y = B (horizontal e y)) := by
  classical
  obtain ⟨f,hf⟩ := c.first_branches hc hs hx i hi
  obtain ⟨b,hb⟩ := hc.read c.sides i hi
  obtain ⟨k,hk⟩ := hd.read d.sides j hj
  have hbc : ∀ᶠ y in 𝓝 x, y ∉ c.carrier → c.sides.side i y = b + PlaneRays.sign (e y).2 := by
    simpa [bend] using hb
  have ca : ∀ᶠ y in 𝓝 x, y ∈ c.carrier ↔ (e y).2 = 0 := by simpa [bend] using hc.graph
  let A := fun a : F₂ => if rise m n a = 0 then f a else b + PlaneRays.sign (rise m n a)
  let B := fun a : F₂ => if rise m n a = 0 then b+k+1-f a else k + PlaneRays.sign (-rise m n a)
  have rel (a : F₂) : A a + B a = b+k+1 := by
    by_cases h : rise m n a = 0
    · simp [A,B,h]
    simp only [A,B,ite_eq_right h]
    rw [add_add_add_comm,sign_opposite h]
  have eq : A 0 + A 1 = B 0 + B 1 := by
    have H : ∀ a b c d : F₂, a + b = c + d → a + c = b + d := by decide
    exact H _ _ _ _ ((rel 0).trans (rel 1).symm)
  refine ⟨A,B,eq,?_,?_⟩
  · filter_upwards [hf,hbc,ca,hd.graph,hd.punctured,(c.sides.isOpen i).mem_nhds hi]
      with y hyf hyb hyc hyd hype hyi hdy hne
    have h₀ := hype hdy hne
    have hval := hyd.mp hdy
    by_cases hr : rise m n (horizontal e y) = 0
    · have hcy : y ∈ c.carrier := by
        apply hyc.mpr
        rw [hval,bend_rise]
        change rise m n (horizontal e y) * _ = _
        rw [hr,zero_mul]
      exact (hyf hcy hne).trans (by simp [A,hr])
    have hcy : y ∉ c.carrier := fun h =>
      bend_ne h₀ hr (hval.symm.trans (hyc.mp h))
    rw [c.first_off hyi hcy,hyb hcy,hval,bend_rise,sign_scale _ (abs_pos.mpr h₀)]
    exact (ite_eq_right hr).symm
  filter_upwards [hf,hk,ca,hd.graph,hc.punctured,(c.sides.isOpen i).mem_nhds hi,
    (d.sides.isOpen j).mem_nhds hj,c.shared_branch d hc hd i j hbc hk]
    with y hyf hyk hyc hyd hype hyi hyj hshared hcy hne
  have h₀ := hype hcy hne
  have hval := hyc.mp hcy
  by_cases hr : rise m n (horizontal e y) = 0
  · have hdy : y ∈ d.carrier := by
      apply hyd.mpr
      rw [hval,bend_rise]
      change _ = rise m n (horizontal e y) * _
      rw [hr,zero_mul]
    have he := hshared hyi hyj hcy hdy h₀ hr
    rw [hyf hcy hne] at he
    simp only [B,ite_eq_left hr]
    exact eq_sub_of_add_eq' he
  have hdy : y ∉ d.carrier := fun h =>
    bend_ne h₀ hr ((hyd.mp h).symm.trans hval)
  rw [c.second_off d hyj hdy,hyk hdy,hval,zero_sub,bend_rise,← neg_mul,
    sign_scale _ (abs_pos.mpr h₀)]
  exact (ite_eq_right hr).symm

theorem same_jump (hc : BendAt c.carrier x e 0 0) (hd : BendAt d.carrier x e m n)
    (hs : s < 1) (ht : t < 1) (hx : c.path s = x) (hy : d.path t = x) :
    ∃ w, (c.second d).Jumps c.path s w ∧ c.first.Jumps d.path t w := by
  obtain ⟨i,hi⟩ := c.sides.cover x
  obtain ⟨j,hj⟩ := d.sides.cover x
  obtain ⟨A,B,he,hA,hB⟩ := c.paired_branches d hc hd hs hx i j hi hj
  refine ⟨_,c.jumps_branches hc hs hx (c.second d) j hj B hB,?_⟩
  rw [← he]
  exact d.jumps_branches hd ht hy c.first i hi A hA

/-- 直接的交换定理。假设只涉及每一点的共同径向图。重合时两个原参照
可能不一致，但两套修正的跳跃始终相等。 -/
theorem exchange_polygons (D : ∀ y : X, Nonempty (RayChart y))
    (hc : Polygonal c.path) (hd : Polygonal d.path) : c.value d.cls = d.value c.cls := by
  symm
  apply c.exchange_by_jumps d
  intro s t hs ht he
  let u : SimplePolygon X := ⟨c.base,c.path,c.simple.mono (fun _ h => h.2),hc⟩
  let v : SimplePolygon X := ⟨d.base,d.path,d.simple.mono (fun _ h => h.2),hd⟩
  have h₁ : ShortArcs.At c.carrier (c.path s) := ShortArcs.polygon u ⟨s,rfl⟩
  have h₂ : ShortArcs.At d.carrier (c.path s) := ShortArcs.polygon v ⟨t,he.symm⟩
  obtain ⟨e,m,n,hi,hz,hc',hd'⟩ := (Classical.choice (D _)).common h₁ h₂
  exact c.same_jump d (BendAt.axis hi hz hc') (m := m) (n := n) ⟨hi,hz,hd'⟩ hs ht rfl he.symm

end FlatLoop

end BKP.Intersection
