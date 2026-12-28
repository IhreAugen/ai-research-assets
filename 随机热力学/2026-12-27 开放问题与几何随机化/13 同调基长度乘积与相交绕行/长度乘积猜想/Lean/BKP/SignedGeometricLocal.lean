module

public import BKP.SignedRead
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# 整数交形式的几何核对，局部符号与横截时间

对光滑简单的第一条圈选取参数化不变的双侧带。第二条圈允许自交，
只要求在接触时刻一阶可微且横截。用周期延拓处理零时刻的两侧，
半开时间区间避免把一个接触计两次。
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

/-- 速度用切空间的模型向量表示。周期延拓保证在接缝处读到真正的双侧速度。 -/
def velocity (p : Path x x) (u : ℝ) : Plane :=
  mfderiv L₁ J (run p) u ((NormedSpace.fromTangentSpace u).symm 1)

/-- 两个参数都落在半开区间的接触对。 -/
def pairs (p : Path x x) (q : Path y y) : Set (I × I) :=
  {z | z.1 < 1 ∧ z.2 < 1 ∧ p z.1 = q z.2}

def times (p : Path x x) (q : Path y y) : Set I :=
  {t | t < 1 ∧ q t ∈ range p}

def first (p : Path x x) (v : M) : I :=
  if h : v ∈ range p then cyclic h.choose else 0

omit [ChartedSpace Plane M] in
theorem first_spec (p : Path x x) {v : M} (h : v ∈ range p) :
    first p v < 1 ∧ p (first p v) = v := by
  rw [first,dite_eq_left h]
  exact ⟨cyclic_lt _,(eval_cyclic p _).trans h.choose_spec⟩

theorem vel_axis {p : Path x x} {B : Ribbon M} (he : B.axis 0 = run p) (u : ℝ) :
    velocity p u = B.tangent (u,0) := by
  unfold velocity
  rw [← he]
  exact (B.axis_diff B.center_lt u).2

theorem level_deriv (B : Ribbon M) (q : Path y y) (t : I)
    (hx : q t ∈ B.zone) (hf : MDifferentiableAt L₁ J (run q) t) :
    HasDerivAt (B.level ∘ run q) (B.vertical (q t) (velocity q t)) t := by
  rw [← run_eq q t] at hx ⊢
  have hg := (B.level_smooth hx).mdifferentiableAt (by simp)
  have hd := mdifferentiableAt_iff_differentiableAt.mp (hg.comp (t:ℝ) hf)
  have h := mfderiv_comp (t:ℝ) hg hf
  rw [mfderiv_eq_fderiv,hd.hasDerivAt.hasFDerivAt.fderiv] at h
  have h' := congr($h ((NormedSpace.fromTangentSpace (t:ℝ)).symm 1))
  change (1:ℝ) • deriv (B.level ∘ run q) t = B.vertical (run q t) (velocity q t) at h'
  rw [one_smul] at h'
  rw [← h']
  exact hd.hasDerivAt

variable [IsManifold J ∞ M] (V : SignedVolume M)

/-- 沿先后两条曲线的参数方向取定向面积。只在相交的参数对上使用。 -/
def determinant (p : Path x x) (q : Path y y) (u t : I) : ℝ :=
  V.vol (p u) ![velocity p u,velocity q t]

def Transverse (p : Path x x) (q : Path y y) : Prop :=
  ∀ u t : I, p u = q t → determinant V p q u t ≠ 0

theorem local_sign {p : Path x x} {B : Ribbon M} (he : B.axis 0 = run p)
    {q : Path y y} {u t : I} (h : p u = q t) (ht : determinant V p q u t ≠ 0) :
    B.vertical (q t) (velocity q t) ≠ 0 ∧
    sgn (determinant V p q u t) = B.face V * sgn (B.vertical (q t) (velocity q t)) := by
  have hx : B.U (u,0) = p u := (congrFun he u).trans (run_eq p u)
  have hd : determinant V p q u t = B.jac V (u,0) * B.vertical (q t) (velocity q t) := by
    change area V (p u) (velocity p u) (velocity q t) = _
    rw [vel_axis he,← hx, B.at_tangent V (z := (u,0)) B.center_lt,hx,h]
  rw [hd] at ht ⊢
  have hn := right_ne_zero_of_mul ht
  exact ⟨hn,by rw [sgn_mul (B.jac_ne V B.center_lt) hn, B.face_at V B.center_lt]⟩

omit [IsManifold J ∞ M] in
theorem jump_param (B : Ribbon M) (q : Path y y) (t : I)
    (hx : q t ∈ range (B.loop B.center_lt)) {d : ℝ}
    (h : HasDerivAt (B.level ∘ run q) d t) (hd : d ≠ 0) (a : ℤ) :
    (B.potential B.center_lt a).Jumps q t (a * sgn d) := by
  rw [B.loop_range] at hx
  have he : (B.level ∘ run q) t = 0 := by rw [comp_apply,run_eq]; exact hx.2
  obtain ⟨b,hb⟩ := jump_sides a he h hd
  have h₀ := (continuous_subtypeVal.continuousAt (x := t)).eventually hb
  refine ⟨true,hx.1,b,?_,?_⟩
  · by_cases ht : t = 0
    · subst t
      rw [show incoming 0 = 1 by simp [incoming]]
      have he' : Tendsto (fun u : I ↦ (u:ℝ)-1) (𝓝 1) (𝓝 ((0:I):ℝ)) := by
        have hh : Continuous (fun u : I ↦ (u:ℝ)-1) := by fun_prop
        simpa using (hh.continuousAt (x := (1:I))).tendsto
      filter_upwards [he'.eventually hb] with u hu h'
      have ha := hu.1 (show (u:ℝ)-1 < 0 from sub_neg.mpr h')
      have hp : run q ((u:ℝ)-1) = q u := by
        rw [← run_eq q u]
        apply run_congr
        rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
      rw [comp_apply,hp] at ha
      exact ha
    rw [show incoming t = t by simp [incoming,ht]]
    filter_upwards [h₀] with u hu h'
    have ha := hu.1 h'
    rw [comp_apply,run_eq] at ha
    exact ha
  filter_upwards [h₀] with u hu h'
  have ha := hu.2 h'
  rw [comp_apply,run_eq] at ha
  exact ha

theorem times_finite {p : Path x x} {B : Ribbon M} (he : B.axis 0 = run p)
    (hr : range p = range (B.loop B.center_lt)) (q : Path y y)
    (hd : ∀ t : I, q t ∈ range p → MDifferentiableAt L₁ J (run q) t)
    (ht : Transverse V p q) : (times p q).Finite := by
  have hc : IsCompact (q ⁻¹' range p) :=
    ((isCompact_range p.continuous).isClosed.preimage q.continuous).isCompact
  suffices h : (q ⁻¹' range p).Finite from h.subset (fun _ h' ↦ h'.2)
  apply hc.finite
  rw [isDiscrete_iff_nhdsNE]
  intro t h
  have hn := (local_sign V he (first_spec p h).2 (ht _ _ (first_spec p h).2)).1
  have hh : q t ∈ range (B.loop B.center_lt) := hr ▸ (show q t ∈ range p from h)
  rw [B.loop_range] at hh
  have hg := level_deriv B q t hh.1 (hd t h)
  have hv : Tendsto (fun u : I ↦ (u:ℝ)) (𝓝[≠] t) (𝓝[≠] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun hh ↦ hu (Subtype.ext hh)
  rw [inf_principal_eq_bot]
  filter_upwards [hv.eventually (hg.eventually_ne (c := 0) hn)] with u hu
  intro h'
  apply hu
  rw [comp_apply,run_eq]
  rw [mem_preimage,hr,B.loop_range] at h'
  exact h'.2

variable [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
  [IsRiemannianManifold J M]

include V in
/-- 第一条圈的参数原样保留，因而切向量的方向也保留。 -/
theorem center_axis (c : Seam.Loop M) :
    ∃ B : Ribbon M, B.axis 0 = run c.path ∧ B.cls = loopClass ℤ c.path ∧
      range c.path = range (B.loop B.center_lt) := by
  obtain ⟨S,_⟩ := one_system c
  let i : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
  have hi := AreaForm.band_sign (S.band i) V.orientable
  refine ⟨Ribbon.ofSystem S i hi,?_,Ribbon.ofSystem_cls S i hi,?_⟩
  · funext u
    exact (S.band i).center u
  change range i.val.path.toContinuousMap = _
  rw [← Ribbon.ofSystem_loop S i hi]
  rfl

include V in
theorem seam_diff (c : Seam.Loop M) (u : ℝ) :
    MDifferentiableAt L₁ J (run c.path) u := by
  obtain ⟨B,he,_⟩ := center_axis V c
  rw [← he]
  exact (B.axis_diff B.center_lt u).1

end Geometric
end BKP.Intersection
