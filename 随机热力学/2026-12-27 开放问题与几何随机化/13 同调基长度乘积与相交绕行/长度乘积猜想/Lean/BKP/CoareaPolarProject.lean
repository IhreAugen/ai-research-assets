module

public import BKP.CoareaPolarPush
public import BKP.CapBoundary

/-!
# 实际封帽面的穿孔投影

在底面上取恒等，在每一个闭帽中沿射线推到赤道，再按剪开前的缝粘回。
极点上的任意延拓仅为给出全函数，连续性与局部伸缩界均避开这些点。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)

def pole (a : S.Side) : S.Capped := .disk a ⟨0,show rad 0 ≤ 1 by simp [rad]⟩

def poles : Finset S.Capped := Finset.univ.image S.pole

theorem pole_injective : Injective S.pole := by
  intro a b he
  unfold pole at he
  cases he
  rfl

@[simp] theorem poles_eq : (S.poles : Set S.Capped) = range S.pole := by
  simp [poles]

@[simp] theorem pole_mem (a : S.Side) : S.pole a ∈ S.poles := by
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

def poleWeight : S.Capped → ℝ
  | .base _ => 1
  | .disk _ p => Polar.weight (rad p.val)

@[simp] theorem poleWeight_pole (a : S.Side) : S.poleWeight (S.pole a) = 0 := by
  simp [poleWeight,pole,rad]

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

def meridian : S.Capped → S.Capped
  | .base x => .base x
  | .disk a p => S.attach a (Polar.push p.val)

def radial : S.Capped → M := S.project ∘ S.meridian

@[simp] theorem radial_put (x : ↥(Seam.space A)) : S.radial (S.put x) = x.val := rfl

@[simp] theorem poleWeight_put (x : ↥(Seam.space A)) : S.poleWeight (S.put x) = 1 := rfl

theorem pole_attach (a : S.Side) : S.attach a 0 = S.pole a :=
  S.attach_disk a 0 (show rad 0 ≤ 1 by simp [rad])

theorem pole_hat (a : S.Side) : S.pole a ∈ S.hat a :=
  ⟨0,show rad 0 < 1 by simp [rad], S.pole_attach a⟩

theorem bottom_off {x : S.Capped} (hx : x ∈ S.bottom) : x ∉ S.poles := by
  intro hp
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  exact hx (mem_iUnion.mpr ⟨a,S.pole_hat a⟩)

theorem attach_off (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.attach a p ∉ S.poles ↔ 0 < rad p := by
  constructor
  · intro hn
    apply Polar.rad_pos
    rintro rfl
    rw [S.pole_attach] at hn
    exact hn (S.pole_mem a)
  intro h hn
  obtain ⟨b,_,he⟩ := Finset.mem_image.mp hn
  rw [← S.pole_attach] at he
  have he' := (S.attach_unique (S.patch_mem _ (show rad 0 ≤ 1 by simp [rad])) hp he).2
  subst p
  simp [rad] at h

theorem meridian_attach (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.meridian (S.attach a p) = S.attach a (Polar.push p) := by
  rcases S.cases_patch a hp with h | h
  · rw [S.attach_disk a p h]; rfl
  have hh := ((S.height_pos a).mp h.1).le
  rw [Polar.push_outer hh, S.attach_base a p h]
  rfl

theorem push_patch (a : S.Side) {p : Point} (hp : p ∈ S.patch a) (hr : 0 < rad p) :
    Polar.push p ∈ S.patch a := by
  rcases le_total (rad p) 1 with h | h
  · exact S.patch_mem _ ((Polar.rad_push hr).trans (max_eq_left h)).le
  rwa [Polar.push_outer h]

theorem radial_attach (a : S.Side) {p : Point} (hp : p ∈ S.patch a) (hr : 0 < rad p) :
    S.radial (S.attach a p) = S.ann a (Polar.push p) := by
  rw [radial,comp_apply,S.meridian_attach a hp,S.project_attach a (S.push_patch a hp hr)]

theorem radial_pol (a : S.Side) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (t : ℝ) :
    S.radial (S.attach a (Polar.pol r t)) = S.rim a (t,0) := by
  rw [S.radial_attach a (S.patch_mem a ((rad_pol hr.le _).le.trans hu))
    (by rw [rad_pol hr.le]; exact hr), Polar.push_pol hr,max_eq_left hu,
    S.ann_pol a _ zero_lt_one,S.height_one]

theorem poleWeight_attach (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.poleWeight (S.attach a p) = Polar.weight (min 1 (rad p)) := by
  rcases S.cases_patch a hp with h | h
  · rw [min_eq_right h,S.attach_disk a p h]; rfl
  rw [min_eq_left ((S.height_pos a).mp h.1).le,S.attach_base a p h,Polar.weight_one]
  rfl

theorem meridian_bottom {x : S.Capped} (hx : x ∈ S.bottom) : S.meridian x = x := by
  cases x with
  | base _ => rfl
  | disk a p =>
    have hr := (S.disk_bottom a p).mp hx
    change S.attach a (Polar.push p.val) = _
    rw [Polar.push_outer hr.ge, S.attach_disk a p.val p.property]

theorem radial_bottom {x : S.Capped} (hx : x ∈ S.bottom) : S.radial x = S.project x := by
  rw [radial,comp_apply,S.meridian_bottom hx]

theorem poleWeight_bottom {x : S.Capped} (hx : x ∈ S.bottom) : S.poleWeight x = 1 := by
  cases x with
  | base _ => rfl
  | disk a p =>
    change Polar.weight (rad p.val) = _
    rw [(S.disk_bottom a p).mp hx,Polar.weight_one]

theorem meridian_to_bottom {x : S.Capped} (hx : x ∉ S.poles) : S.meridian x ∈ S.bottom := by
  cases x with
  | base u => exact S.put_bottom u
  | disk a p =>
    rw [← S.attach_disk a p.val p.property] at hx ⊢
    have hp := S.patch_mem a p.property
    have hr := (S.attach_off a hp).mp hx
    rw [S.meridian_attach a hp,S.bottom_at a (S.push_patch a hp hr)]
    exact (le_max_left _ _).trans (Polar.rad_push hr).ge

theorem poleWeight_ge_one {x : S.Capped} (hx : x ∉ S.poles) : 1 ≤ S.poleWeight x := by
  cases x with
  | base _ => exact le_rfl
  | disk a p =>
    rw [← S.attach_disk a p.val p.property] at hx
    exact Polar.weight_ge_one ((S.attach_off a (S.patch_mem a p.property)).mp hx)

theorem cont_attach {Y : Type*} [TopologicalSpace Y] {f : S.Capped → Y}
    (a : S.Side) {p : Point} (hp : p ∈ S.patch a)
    (h : ContinuousAt (f ∘ S.attach a) p) : ContinuousAt f (S.attach a p) := by
  let e := S.attach_chart a
  have ht : e p ∈ e.target := e.map_source hp
  have hc : ContinuousAt (f ∘ e) (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact h
  apply (hc.comp (e.continuousAt_symm ht)).congr
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  exact congrArg f (e.right_inv hy)

theorem meridian_cont {x : S.Capped} (hx : x ∉ S.poles) : ContinuousAt S.meridian x := by
  cases x with
  | base u =>
    exact (S.put_open.continuousAt_iff (g := S.meridian) (x := u)).mp S.put.continuous.continuousAt
  | disk a p =>
    rw [← S.attach_disk a p.val p.property] at hx ⊢
    have hp := S.patch_mem a p.property
    have hr := (S.attach_off a hp).mp hx
    apply S.cont_attach a hp
    have hc := (S.attach_cont a).continuousAt
      ((S.patch_open a).mem_nhds (S.push_patch a hp hr))
    apply (hc.comp (Polar.continuousAt_push hr)).congr
    filter_upwards [(S.patch_open a).mem_nhds hp] with q hq
    exact (S.meridian_attach a hq).symm

theorem radial_cont : ContinuousOn S.radial (S.poles : Set S.Capped)ᶜ :=
  S.project_cont.comp (fun _ hx ↦ (S.meridian_cont hx).continuousWithinAt)
    (fun _ hx ↦ S.meridian_to_bottom hx)

theorem poleWeight_cont {x : S.Capped} (hx : x ∉ S.poles) : ContinuousAt S.poleWeight x := by
  cases x with
  | base u =>
    exact (S.put_open.continuousAt_iff (g := S.poleWeight) (x := u)).mp
      (continuousAt_const (y := (1 : ℝ)))
  | disk a p =>
    rw [← S.attach_disk a p.val p.property] at hx ⊢
    have hp := S.patch_mem a p.property
    have hr := (S.attach_off a hp).mp hx
    apply S.cont_attach a hp
    have hc : ContinuousAt (fun z ↦ min 1 (rad z)) p.val :=
      continuousAt_const.min rad_cont.continuousAt
    apply ((Polar.continuousAt_weight (lt_min zero_lt_one hr)).comp
      (f := fun z : Point ↦ min 1 (rad z)) hc).congr
    filter_upwards [(S.patch_open a).mem_nhds hp] with q hq
    exact (S.poleWeight_attach a hq).symm

theorem poleWeight_meas [MeasurableSpace S.Capped] [BorelSpace S.Capped]
    [T1Space S.Capped] : Measurable S.poleWeight := by
  have h : ContinuousOn S.poleWeight (S.poles : Set S.Capped)ᶜ :=
    fun _ hx ↦ (S.poleWeight_cont hx).continuousWithinAt
  exact h.measurable_of_countable_compl (by
    rw [compl_compl]; exact S.poles.finite_toSet.countable)

end BKP.Tube.System
