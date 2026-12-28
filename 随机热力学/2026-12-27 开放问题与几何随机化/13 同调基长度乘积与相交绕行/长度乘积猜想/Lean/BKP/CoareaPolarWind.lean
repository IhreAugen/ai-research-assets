module

public import BKP.CoareaPolarLabels

/-!
# 赤道的像圈与单绕、双绕

弧长相位与原参数使用同一方向，但速度一般不同。用整周的参数插值构造
自由同伦，直接识别真实封帽的纬线投影在模二同调中的贡献。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}

open BKP.Coarea.Contour BKP.Rounding unitInterval

theorem run_twice {X : Type*} [MetricSpace X] {x : X} (q : Path x x) (t : I) :
    run q (2 * (t:ℝ)) = (q.trans q) t := by
  rw [Path.trans_apply]
  split
  · rename_i ht
    exact run_eq q ⟨2 * t, by constructor <;> linarith [t.property.1]⟩
  · rename_i ht
    have he : ((2 * (t:ℝ) : ℝ) : Circle) = ((2 * (t:ℝ)-1 : ℝ) : Circle) := by
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    exact (run_congr q he).trans (run_eq q ⟨2 * t-1,by constructor <;> linarith [t.property.2]⟩)

variable
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

variable (S)

def rimLoop (a : S.Side) : RingLoop M :=
  ⟨S.rim a (0,0),⟨⟨fun t : I ↦ S.rim a (t,0),by
    simp only [S.rim_axis]
    exact (run_continuous _).comp ((S.param_smooth _).continuous.comp continuous_subtypeVal)⟩,
    rfl,by simpa using S.rim_periodic a 0 0⟩⟩

theorem rim_winds (a : S.Side) (b : RingLoop M)
    (hb : ∀ t : I, run a.val.1.val.path (S.turns a.val.1 * t) = b.2 t) :
    winds (S.rimLoop a) b := by
  let f := fun z : I × I ↦ (1-(z.1:ℝ)) * S.arg a.val.1 z.2 + (z.1:ℝ) * z.2
  have hf : Continuous f := by
    have ha : Continuous (S.arg a.val.1) := (S.param_smooth _).continuous.div_const _
    unfold f
    fun_prop
  have he (t : I) : f (t,1) = f (t,0) + 1 := by
    have hi := S.arg_add a.val.1 0
    rw [zero_add] at hi
    simp [f,hi]
    ring
  left
  refine ⟨⟨fun z ↦ S.sheet a (f z,0),?_⟩,?_,?_,?_⟩
  · simp only [S.sheet_axis]
    exact (run_continuous _).comp (continuous_const.mul hf)
  · intro t
    change S.sheet a (f (0,t),0) = S.rim a (t,0)
    simp [f,S.rim_eq]
  · intro t
    change S.sheet a (f (1,t),0) = b.2 t
    simp [f,S.sheet_axis,hb t]
  · intro t
    change S.sheet a (f (t,0),0) = S.sheet a (f (t,1),0)
    rw [he]
    exact (S.sheet_periodic a 0 _).symm

namespace Labelling

variable {S} {k l : ℕ} (L : Labelling S k l)

theorem winds_plus (i : Fin k) : winds (S.rimLoop (L.plus i)) (L.alpha i) := by
  apply S.rim_winds
  intro t
  change run (L.dbl i).val.path (S.turns (L.dbl i) * t) = (L.dbl i).val.path t
  rw [S.turns_one _ (L.two i),one_mul,run_eq]

theorem winds_minus (i : Fin k) : winds (S.rimLoop (L.minus i)) (L.alpha i) := by
  apply S.rim_winds
  intro t
  change run (L.dbl i).val.path (S.turns (L.dbl i) * t) = (L.dbl i).val.path t
  rw [S.turns_one _ (L.two i),one_mul,run_eq]

theorem winds_single (i : Fin l) :
    winds (S.rimLoop (L.single i)) (double (L.zeta i)) := by
  apply S.rim_winds
  intro t
  change run (L.sgl i).val.path (S.turns (L.sgl i) * t) = _
  rw [S.turns_two _ (L.one i)]
  exact run_twice _ t

def rimImages : PoleImages L.alpha L.zeta where
  plus i := S.rimLoop (L.plus i)
  minus i := S.rimLoop (L.minus i)
  one i := S.rimLoop (L.single i)
  hplus := L.winds_plus
  hminus := L.winds_minus
  hone := L.winds_single

theorem rim_eq (i : Poles k l) : images L.rimImages i = S.rimLoop (L.sides i) := by
  rcases i with i | i | i <;> rfl

end Labelling
end BKP.Tube.System
