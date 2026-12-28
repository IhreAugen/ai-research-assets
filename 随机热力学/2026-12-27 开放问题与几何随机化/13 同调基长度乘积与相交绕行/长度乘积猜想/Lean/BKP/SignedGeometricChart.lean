module

public import BKP.SignedGeometricSum

/-!
# 以通常正向坐标中的二阶行列式核对唯一交点

定向密度只贡献正数倍。任意一个表示交点的参数对即可，
闭参数区间的两个端点有相同速度。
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

open Rounding Ribbon AreaForm

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {x y : M}

variable [IsManifold J ∞ M] (V : SignedVolume M)
  [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
  [IsRiemannianManifold J M]

variable (c d : Seam.Loop M)

include V in
/-- 速度的周期性由曲线的周期性及链式法则给出。 -/
theorem vel_add_one (t : ℝ) :
    velocity c.path (t + 1) = velocity c.path t := by
  let f : ℝ → ℝ := fun s ↦ s+1
  have hf : HasDerivAt f 1 t := (hasDerivAt_id' t).add_const 1
  have he : run c.path ∘ f = run c.path := by
    funext u
    apply run_congr
    simp [f]
  have hm := mfderiv_comp t (seam_diff V c (f t))
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt)
  have hu := congr($hm ((NormedSpace.fromTangentSpace t).symm 1))
  rw [he,mfderiv_eq_fderiv,hf.hasFDerivAt.fderiv] at hu
  change velocity c.path t =
    (mfderiv L₁ J (run c.path) (f t)) ((NormedSpace.fromTangentSpace (f t)).symm ((1:ℝ) • (1:ℝ))) at hu
  rw [one_smul] at hu
  exact hu.symm

include V in
theorem vel_cyclic (u : I) :
    velocity c.path (cyclic u) = velocity c.path u := by
  by_cases hu : u = 1
  · subst u
    simpa [cyclic] using (vel_add_one V c 0).symm
  simp [cyclic,hu]

include V in
theorem vel_first (u : I) :
    velocity c.path (first c.path (c.path u)) = velocity c.path u := by
  have hu := first_spec c.path (mem_range_self u)
  have he := c.simple ⟨bot_le,hu.1⟩ ⟨bot_le,cyclic_lt u⟩
    (hu.2.trans (eval_cyclic c.path u).symm)
  rw [he,vel_cyclic V]

theorem determinant_eq_at {u s v t : I} (hc : c.path u = c.path s) (hd : d.path v = d.path t) :
    determinant V c.path d.path u v = determinant V c.path d.path s t := by
  unfold determinant
  rw [← vel_first V c u,← vel_first V d v,hc,hd,vel_first V,vel_first V]

theorem transverse_unique {u t : I} (he : c.path u = d.path t)
    (hone : Seam.carrier c ∩ Seam.carrier d = {c.path u})
    (hne : determinant V c.path d.path u t ≠ 0) : Transverse V c.path d.path := by
  intro u' t' hh
  have hx : c.path u' ∈ Seam.carrier c ∩ Seam.carrier d :=
    ⟨mem_range_self _,⟨t',hh.symm⟩⟩
  rw [hone,Set.mem_singleton_iff] at hx
  rw [determinant_eq_at V c d hx (hh.symm.trans (hx.trans he))]
  exact hne

theorem unique_sign [CompactSpace M] [Nonempty M] {u t : I} (he : c.path u = d.path t)
    (hone : Seam.carrier c ∩ Seam.carrier d = {c.path u})
    (hne : determinant V c.path d.path u t ≠ 0) :
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) =
      sgn (determinant V c.path d.path u t) := by
  have h := transverse_unique V c d he hone hne
  have hh := (eval_cyclic c.path u).trans (he.trans (eval_cyclic d.path t).symm)
  rw [← determinant_eq_at V c d (eval_cyclic c.path u) (eval_cyclic d.path t)]
  exact form_unique V c d h (cyclic_lt _) (cyclic_lt _) hh (by rw [eval_cyclic,hone])

/-- 在任意坐标中展开交替二形式，保留密度的符号。 -/
theorem flat_det (W : Volume.Flat) (v w : Point) :
    W ![v,w] = W axes * (v.1 * w.2 - v.2 * w.1) := by
  have hw : ![axes 1,w] = update (![axes 1,axes 0] : Fin 2 → Point) 1
      (w.1 • axes 0 + w.2 • axes 1) := by
    funext i
    fin_cases i <;> ext <;> simp [axes]
  have he : W ![axes 1,axes 0] = -W axes := by
    have h₁ : ![axes 1,axes 0] = axes ∘ Equiv.swap (0:Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h₁]
    exact W.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
  have h₀ : W ![axes 1,axes 1] = 0 :=
    W.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  have hs : W ![axes 1,w] = -(W axes * w.1) := by
    rw [hw,W.map_update_add,W.map_update_smul,W.map_update_smul]
    have h₁ : update (![axes 1,axes 0] : Fin 2 → Point) 1 (axes 0) = ![axes 1,axes 0] := by
      funext i
      fin_cases i <;> simp
    have h₂ : update (![axes 1,axes 0] : Fin 2 → Point) 1 (axes 1) = ![axes 1,axes 1] := by
      funext i
      fin_cases i <;> simp
    rw [h₁,h₂,he,h₀,smul_eq_mul,smul_eq_mul]
    ring
  have hv : ![v,w] = update (![axes 0,w] : Fin 2 → Point) 0
      (v.1 • axes 0 + v.2 • axes 1) := by
    funext i
    fin_cases i <;> ext <;> simp [axes]
  have h₁ : update (![axes 0,w] : Fin 2 → Point) 0 (axes 0) = ![axes 0,w] := by
    funext i
    fin_cases i <;> simp
  have h₂ : update (![axes 0,w] : Fin 2 → Point) 0 (axes 1) = ![axes 1,w] := by
    funext i
    fin_cases i <;> simp
  rw [hv,W.map_update_add,W.map_update_smul,W.map_update_smul,h₁,h₂,
    flat_formula,hs,smul_eq_mul,smul_eq_mul]
  ring

omit [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
/-- $v,w$ 为两条曲线在局部参数图中的速度。 -/
theorem chart_det (p : Path x x) (q : Path y y) (u t : I)
    (E : Point → M) (z v w : Point) (he : E z = p u)
    (hv : (mfderiv P J E z v : Plane) = velocity p u)
    (hw : (mfderiv P J E z w : Plane) = velocity q t) :
    determinant V p q u t = density V.vol E z * (v.1 * w.2 - v.2 * w.1) := by
  change area V (p u) (velocity p u) (velocity q t) = _
  rw [← hv,← hw,← he]
  have h₀ : ![mfderiv P J E z v,mfderiv P J E z w] =
      (fun i ↦ mfderiv P J E z (![v,w] i)) := by
    funext i
    fin_cases i <;> rfl
  unfold area
  rw [h₀]
  exact flat_det (Volume.inPlane V.vol E z) v w

/-- 唯一几何交点，任意正向局部参数图，两个端点和内点一视同仁。 -/
theorem unique_chart [CompactSpace M] [Nonempty M] {u t : I}
    (he : c.path u = d.path t) (hone : Seam.carrier c ∩ Seam.carrier d = {c.path u})
    (E : Point → M) (z v w : Point) (hz : E z = c.path u) (hp : 0 < density V.vol E z)
    (hv : (mfderiv P J E z v : Plane) = velocity c.path u)
    (hw : (mfderiv P J E z w : Plane) = velocity d.path t)
    (hn : v.1 * w.2 - v.2 * w.1 ≠ 0) :
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) =
      if 0 < v.1 * w.2 - v.2 * w.1 then 1 else -1 := by
  have hd := chart_det V c.path d.path u t E z v w hz hv hw
  rw [unique_sign V c d he hone (hd.symm ▸ mul_ne_zero hp.ne' hn),hd,sgn_mul hp.ne' hn]
  simp [sgn,hp]

end Geometric
end BKP.Intersection
