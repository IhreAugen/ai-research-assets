module

public import BKP.CoareaPolarRegular

/-!
# 象限角点处的单侧方向

展平图的逆在 t>0 和 t<0 两侧分别为 (s+t,s) 与 (s,s−t)。
两个矩阵的行列式均为 −1，所以同一次纵轴反射就能校正整张图。
不在角点作任何可微性假设。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

theorem unfolded {q : Point} (hn : q.1 ≠ q.2) :
    ContDiffAt ℝ 1 unfoldCorner q ∧ ContDiffAt ℝ 1 unfoldCorner.symm (unfoldCorner q) ∧
    ∃ L : Point →L[ℝ] Point,
      HasFDerivAt unfoldCorner.symm L (unfoldCorner q) ∧ jac L = -1 := by
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  rcases hn.lt_or_gt with h|h
  · have he : unfoldCorner =ᶠ[𝓝 q] (fun p ↦ (p.1,p.1 - p.2)) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds h] with p hp
      exact Prod.ext (min_eq_left (le_of_lt hp)) rfl
    let L := a.prod (a - b)
    have hi : unfoldCorner.symm =ᶠ[𝓝 (unfoldCorner q)] (L : Point → Point) := by
      have hu : (unfoldCorner q).2 < 0 := sub_neg.mpr h
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hu] with p hp
      change (p.1 + max p.2 0, p.1 + max (-p.2) 0) = (p.1,p.1 - p.2)
      rw [max_eq_right (le_of_lt hp),max_eq_left (neg_nonneg.mpr (le_of_lt hp)),add_zero,sub_eq_add_neg]
    exact ⟨(show ContDiffAt ℝ 1 (fun p : Point ↦ (p.1,p.1-p.2)) q by fun_prop).congr_of_eventuallyEq he,
      L.contDiff.contDiffAt.congr_of_eventuallyEq hi,L,L.hasFDerivAt.congr_of_eventuallyEq hi,
      by simp [jac,L,a,b]⟩
  have he : unfoldCorner =ᶠ[𝓝 q] (fun p ↦ (p.2,p.1 - p.2)) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds h] with p hp
    exact Prod.ext (min_eq_right (le_of_lt hp)) rfl
  let L := (a+b).prod a
  have hi : unfoldCorner.symm =ᶠ[𝓝 (unfoldCorner q)] (L : Point → Point) := by
    have hu : 0 < (unfoldCorner q).2 := sub_pos.mpr h
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hu] with p hp
    change (p.1 + max p.2 0, p.1 + max (-p.2) 0) = (p.1+p.2,p.1)
    rw [max_eq_left (le_of_lt hp),max_eq_right (neg_nonpos.mpr (le_of_lt hp)),add_zero]
  exact ⟨(show ContDiffAt ℝ 1 (fun p : Point ↦ (p.2,p.1-p.2)) q by fun_prop).congr_of_eventuallyEq he,
    L.contDiff.contDiffAt.congr_of_eventuallyEq hi,L,L.hasFDerivAt.congr_of_eventuallyEq hi,
    by simp [jac,L,a,b]⟩

variable [IsManifold J ∞ X] {e : OpenPartialHomeomorph X Point}

theorem Regular.side (h : Regular e x) (hx : x ∈ e.source) (hv : Orientation vol)
    (hz : (e x).1 = 0) (he : ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < (e y).1) :
    Nonempty (Frame vol U x) := by
  obtain ⟨k,hk,hh⟩ := h.constant_sign hx hv
  apply frame_of_sign hx hz he hk
  filter_upwards [h.near,hh] with y hr hy _ _
  exact ⟨hr,hy⟩

theorem Regular.quadrant (h : Regular e x) (hx : x ∈ e.source) (hv : Orientation vol)
    (ho : IsOpen U) (hz : e x = (0,0))
    (he : ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < (e y).1 ∧ 0 < (e y).2) :
    Nonempty (Frame vol U x) := by
  let d := e.transHomeomorph unfoldCorner
  have h₀ : (d x).1 = 0 := by change min (e x).1 (e x).2 = 0; rw [hz,min_self]
  have hin : ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < (d y).1 :=
    he.mono fun _ hy ↦ hy.trans lt_min_iff.symm
  obtain ⟨W,hw,hw',hm⟩ := mem_nhds_iff.mp hin
  let B : HalfChart U x := ⟨d.restrOpen W hw',⟨hx,hm⟩,h₀,fun _ hy ↦ hw hy.2⟩
  obtain ⟨k,hk,hh⟩ := h.constant_sign hx hv
  have hk' : -k = 1 ∨ -k = -1 := by rcases hk with rfl|rfl <;> simp
  apply frame_of_sign (e := d) hx h₀ hin hk'
  filter_upwards [h.near,hh,B.e.open_source.mem_nhds B.mem] with y hr hy hb hf hn
  have hne : (e y).1 ≠ (e y).2 := by
    intro heq
    have hm : min (e y).1 (e y).2 = 0 := (B.boundary ho hb).mp hf
    rw [heq,min_self] at hm
    exact hn (e.injOn hb.1 hx ((Prod.ext (heq.trans hm) hm).trans hz.symm))
  obtain ⟨hc,hi,L,hL,hj⟩ := unfolded hne
  refine ⟨hr.post hc hi,?_⟩
  unfold d
  rw [post_area vol hr hL,hj,neg_one_mul,neg_mul_neg]
  exact hy

omit [IsManifold J ∞ X] in
theorem adjusted (C : Patch X) (hx : x ∈ C.e.target) (b d : Prop) (a c : ℝ) :
    Regular (C.e.symm.transHomeomorph ((signShift b a).prodCongr (signShift d c))) x := by
  have h : Regular C.e.symm x :=
    ⟨C.backward.contMDiffAt (C.e.open_target.mem_nhds hx),
      C.forward.contMDiffAt (C.e.open_source.mem_nhds (C.e.map_target hx))⟩
  apply h.post
  · change ContDiffAt ℝ 1 (fun z : Point ↦ (signShift b a z.1,signShift d c z.2)) _
    by_cases hb : b <;> by_cases hd : d <;> simp [signShift,hb,hd] <;> fun_prop
  change ContDiffAt ℝ 1 (fun z : Point ↦ ((signShift b a).symm z.1,(signShift d c).symm z.2)) _
  by_cases hb : b <;> by_cases hd : d <;> simp [signShift,hb,hd] <;> fun_prop

theorem frame_side (hv : Orientation vol) (h : Side U x) : Nonempty (Frame vol U x) := by
  obtain ⟨C,b,a,hx,_,hz,he⟩ := h
  exact (adjusted C hx b False a 0).side hx hv hz he

theorem frame_corner (hv : Orientation vol) (ho : IsOpen U) (h : Quadrant U x) :
    Nonempty (Frame vol U x) := by
  obtain ⟨C,b,d,a,c,hx,_,hz,hz',he⟩ := h
  exact (adjusted C hx b d a c).quadrant hx hv ho (Prod.ext hz hz') he

theorem Good.of_piecewise (hv : Orientation vol) (H : Piecewise U) : Good vol U := by
  refine ⟨tame_of_piecewise H,?_⟩
  obtain ⟨_,_,h⟩ := H.split
  exact fun x hx ↦ (h x hx).elim (fun a ↦ frame_side hv a.2)
    (fun a ↦ frame_corner hv H.opened a.2)

end BKP.Coarea.Oriented
