module
public import BKP.CoareaPolar
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# 极点以外的局部极坐标

角度以一周为单位。局部反演在任意正半径处成立，参数不选固定割线。
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Real ContDiff
namespace BKP.Coarea.Polar
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma polar_linear {r t : ℝ} (hr : 0 < r) :
    ∃ L : Point ≃L[ℝ] Point, HasFDerivAt (fun z : Point => pol z.1 z.2)
      (L : Point →L[ℝ] Point) (r,t) := by
  let F := fun z : Point => pol z.1 z.2
  let A := fderiv ℝ F (r,t)
  have hi : Function.Injective A := injective_deriv_pol hr
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs),
    (contDiff_pol.differentiable (by simp) _).hasFDerivAt⟩

theorem regular_on (r t : ℝ) (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph Point Point, (r,t) ∈ e.source ∧
      (e : Point → Point) = (fun z => pol z.1 z.2) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let F := fun z : Point => pol z.1 z.2
  obtain ⟨L,hd⟩ := polar_linear (t := t) hr
  have hs := contDiff_pol.contDiffAt.hasStrictFDerivAt hd (by simp)
  let f := hs.toOpenPartialHomeomorph F
  let e := f.restrOpen {z : Point | 0 < z.1} (isOpen_lt continuous_const continuous_fst)
  have hm : (r,t) ∈ f.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e,⟨hm,hr⟩,rfl,?_⟩
  intro p hp
  have hp' : 0 < (e.symm p).1 := (e.map_target hp).2
  obtain ⟨A,hA⟩ := polar_linear (t := (e.symm p).2) hp'
  exact (e.contDiffAt_symm hp hA contDiff_pol.contDiffAt).contDiffWithinAt

theorem regular_near (r t : ℝ) (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph Point Point, (r,t) ∈ e.source ∧
      (e : Point → Point) = (fun z => pol z.1 z.2) ∧
      ∀ᶠ p in 𝓝 (pol r t), ContDiffAt ℝ ∞ e.symm p := by
  obtain ⟨e,h₁,h₂,h₃⟩ := regular_on r t hr
  have hm : pol r t ∈ e.target := by simpa only [h₂] using e.map_source h₁
  refine ⟨e,h₁,h₂,?_⟩
  filter_upwards [e.open_target.mem_nhds hm] with p hp
  exact h₃.contDiffAt (e.open_target.mem_nhds hp)

theorem regular (r t : ℝ) (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph Point Point, (r,t) ∈ e.source ∧
      (e : Point → Point) = (fun z => pol z.1 z.2) ∧
      ContDiffAt ℝ ∞ e.symm (pol r t) := by
  obtain ⟨e,h₁,h₂,h₃⟩ := regular_near r t hr
  exact ⟨e,h₁,h₂,h₃.self_of_nhds⟩

end BKP.Coarea.Polar
