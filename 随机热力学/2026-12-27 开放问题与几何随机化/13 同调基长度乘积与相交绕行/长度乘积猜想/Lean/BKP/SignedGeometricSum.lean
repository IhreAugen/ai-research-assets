module

public import BKP.SignedGeometricLocal

/-!
# 整数交形式等于横截交点的符号和

先沿第二条闭路的参数数跳跃，随后改用半开参数对。
若第二条圈也简单，参数对与几何交点一一对应。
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

namespace Geometric

open Rounding Ribbon

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {x y : M}

variable [IsManifold J ∞ M] (V : SignedVolume M)
  [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
  [IsRiemannianManifold J M]

variable (c : Seam.Loop M) (q : Path y y)
  (hd : ∀ t : I, q t ∈ range c.path → MDifferentiableAt L₁ J (run q) t)
  (ht : Transverse V c.path q)

include hd ht in
theorem seam_times_finite : (times c.path q).Finite := by
  obtain ⟨_,he,_,hr⟩ := center_axis V c
  exact times_finite V he hr q hd ht

omit [IsManifold J ∞ M] [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
theorem pairs_eq :
    pairs c.path q = (fun t ↦ (first c.path (q t),t)) '' times c.path q := by
  ext z
  constructor
  · rintro ⟨hu,hv,he⟩
    have hy : q z.2 ∈ range c.path := ⟨_,he⟩
    have ht' := first_spec c.path hy
    exact ⟨z.2,⟨hv,hy⟩,Prod.ext (c.simple ⟨bot_le,ht'.1⟩ ⟨bot_le,hu⟩
      (ht'.2.trans he.symm)) rfl⟩
  rintro ⟨t,⟨ht',hx⟩,rfl⟩
  exact ⟨(first_spec c.path hx).1,ht',(first_spec c.path hx).2⟩

include hd ht in
theorem pairs_finite : (pairs c.path q).Finite := by
  rw [pairs_eq]
  exact (seam_times_finite V c q hd ht).image _

variable [CompactSpace M] [Nonempty M]

include hd ht in
/-- 第二条闭路只须在交点处可微。其余弧段可任意绕行。 -/
theorem form_times :
    V.form (loopClass ℤ c.path) (loopClass ℤ q) =
      ∑ t ∈ (seam_times_finite V c q hd ht).toFinset,
        sgn (determinant V c.path q (first c.path (q t)) t) := by
  obtain ⟨B,he,hc,hr⟩ := center_axis V c
  rw [← hc, V.left]
  apply Potential.count_jumps
  · intro t h
    exact ((Set.Finite.mem_toFinset _).mp h).1
  · intro t h
    have hx : q t ∈ range c.path := ((Set.Finite.mem_toFinset _).mp h).2
    have hy := (first_spec c.path hx).2
    obtain ⟨hn,hsg⟩ := local_sign V he hy (ht _ _ hy)
    rw [hsg]
    have hb : q t ∈ range (B.loop B.center_lt) := hr ▸ hx
    have ha := hb
    rw [B.loop_range] at ha
    exact jump_param B q t hb (level_deriv B q t ha.1 (hd t hx)) hn _
  intro t h
  apply B.quiet
  intro hx
  apply h
  exact (Set.Finite.mem_toFinset _).mpr ⟨cyclic_lt _,by rw [eval_cyclic,hr]; exact hx⟩

include hd ht in
/-- 每个横截参数对用两个实际速度的定向行列式计一次。 -/
theorem form_pairs :
    V.form (loopClass ℤ c.path) (loopClass ℤ q) =
      ∑ z ∈ (pairs_finite V c q hd ht).toFinset,
        sgn (determinant V c.path q z.1 z.2) := by
  rw [form_times V c q hd ht]
  refine Finset.sum_bij (fun t _ ↦ (first c.path (q t),t)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht'
    rw [Set.Finite.mem_toFinset,pairs_eq]
    exact mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mp ht')
  · exact fun _ _ _ _ h ↦ congrArg Prod.snd h
  intro z hz
  rw [Set.Finite.mem_toFinset,pairs_eq] at hz
  obtain ⟨t,ht',rfl⟩ := hz
  exact ⟨t,(Set.Finite.mem_toFinset _).mpr ht',rfl⟩

variable (d : Seam.Loop M)

omit [CompactSpace M] [Nonempty M] in
/-- 两条简单光滑横截圈的几何交点集有限。 -/
theorem points_finite (h : Transverse V c.path d.path) :
    (Seam.carrier c ∩ Seam.carrier d).Finite := by
  have hf := seam_times_finite V c d.path (fun t _ ↦ seam_diff V d t) h
  refine (hf.image d.path).subset ?_
  rintro z ⟨hc, t,rfl⟩
  exact ⟨cyclic t,⟨cyclic_lt _,by rw [eval_cyclic]; exact hc⟩,eval_cyclic _ _⟩

/-- 在几何点读出先 c 后 d 的有向符号。只在横截交点上使用。 -/
def signAt (z : M) : ℤ :=
  sgn (determinant V c.path d.path (first c.path z) (first d.path z))

theorem form_points (h : Transverse V c.path d.path) :
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) =
      ∑ z ∈ (points_finite V c d h).toFinset, signAt V c d z := by
  rw [form_times V c d.path (fun t _ ↦ seam_diff V d t) h]
  refine Finset.sum_bij (fun t _ ↦ d.path t) ?_ ?_ ?_ ?_
  · intro t ht'
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨((Set.Finite.mem_toFinset _).mp ht').2,mem_range_self _⟩
  · intro t ht' u hu'
    exact d.simple ⟨bot_le,((Set.Finite.mem_toFinset _).mp ht').1⟩
      ⟨bot_le,((Set.Finite.mem_toFinset _).mp hu').1⟩
  · intro z hz
    obtain ⟨hc,t,rfl⟩ := (Set.Finite.mem_toFinset _).mp hz
    exact ⟨cyclic t,(Set.Finite.mem_toFinset _).mpr
      ⟨cyclic_lt _,by rw [eval_cyclic]; exact hc⟩,eval_cyclic _ _⟩
  intro t ht'
  have hf := first_spec d.path (mem_range_self t)
  have he : first d.path (d.path t) = t :=
    d.simple ⟨bot_le,hf.1⟩ ⟨bot_le,((Set.Finite.mem_toFinset _).mp ht').1⟩ hf.2
  rw [signAt,he]

/-- 唯一交点的符号给出整数交数。参数 0 允许为交点。 -/
theorem form_unique (h : Transverse V c.path d.path)
    {u t : I} (hu : u < 1) (ht' : t < 1) (he : c.path u = d.path t)
    (hone : Seam.carrier c ∩ Seam.carrier d = {c.path u}) :
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) =
      sgn (V.vol (c.path u) ![velocity c.path u,velocity d.path t]) := by
  have h₁ := first_spec c.path (mem_range_self u)
  have h₂ := first_spec d.path (show c.path u ∈ range d.path from ⟨t,he.symm⟩)
  have hu' : first c.path (c.path u) = u :=
    c.simple ⟨bot_le,h₁.1⟩ ⟨bot_le,hu⟩ h₁.2
  have ht'' : first d.path (c.path u) = t :=
    d.simple ⟨bot_le,h₂.1⟩ ⟨bot_le,ht'⟩ (h₂.2.trans he)
  have hz : (points_finite V c d h).toFinset = {c.path u} := by
    ext z
    rw [Set.Finite.mem_toFinset,hone,Finset.mem_singleton,Set.mem_singleton_iff]
  rw [form_points V c d h,hz,Finset.sum_singleton,signAt,hu',ht'']
  rfl

end Geometric
end BKP.Intersection
