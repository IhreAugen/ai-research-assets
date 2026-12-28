module

public import BKP.IntersectionForm
public import BKP.FullTarget
public import BKP.TubeBase
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# 连续体积形式排除单侧管状邻域

沿一条正则带的中线对连续二形式求值。其值连续且处处非零，故胶合映射不得翻转法向。
证明使用实际切丛的连续交替形式，对基曲线的简单性和测地性均没有要求。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


open scoped ContDiff Bundle
open Manifold Bundle
namespace AreaForm

local notation "P" => ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)
local notation "J₀" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]


/-- 模型平面上的两个坐标方向。 -/
def axes : Fin 2 → P := ![(1,0),(0,1)]

theorem axes_independent : LinearIndependent ℝ axes := by
  rw [linearIndependent_fin2]
  constructor
  · simp [axes]
  · intro a h
    simpa [axes] using congrArg Prod.fst h

/-- 取定向的二形式在管状图两个坐标导数上的值。 -/
def density (vol : ∀ x : M, TangentSpace J₀ x [⋀^Fin 2]→L[ℝ] ℝ)
    (U : P → M) (z : P) : ℝ :=
  vol (U z) (fun i => mfderiv J J₀ U z (axes i))

omit [IsManifold J₀ ∞ M] in
theorem density_ne {vol : ∀ x : M, TangentSpace J₀ x [⋀^Fin 2]→L[ℝ] ℝ}
    (hn : ∀ x, vol x ≠ 0) {U : P → M} {z : P}
    (hi : Function.Injective (mfderiv J J₀ U z)) : density vol U z ≠ 0 := by
  let D : P →ₗ[ℝ] TangentSpace J₀ (U z) := (mfderiv J J₀ U z).toLinearMap
  have hl := axes_independent.map' D (LinearMap.ker_eq_bot.mpr hi)
  have hd : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace J₀ (U z)) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ Plane
    simp [Plane]
  let B := basisOfLinearIndependentOfCardEqFinrank hl hd
  have hB := ((vol (U z)).toAlternatingMap.map_basis_ne_zero_iff B).mpr
    (fun h => hn (U z) (ContinuousAlternatingMap.toAlternatingMap_injective h))
  rw [show ⇑B = D ∘ axes from coe_basisOfLinearIndependentOfCardEqFinrank hl hd] at hB
  exact hB

set_option backward.isDefEq.respectTransparency false in
theorem density_continuousAt {vol : ∀ x : M, TangentSpace J₀ x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : Continuous (fun x => TotalSpace.mk' (Plane [⋀^Fin 2]→L[ℝ] ℝ)
      (E := fun y : M => TangentSpace J₀ y [⋀^Fin 2]→L[ℝ] Bundle.Trivial M ℝ y)
      x (vol x)))
    {U : P → M} {z : P} (h : ContMDiffAt J J₀ 1 U z) :
    ContinuousAt (density vol U) z := by
  have hvol := (contMDiff_zero_iff («I» := J₀)
    (I' := (J₀).prod 𝓘(ℝ, Plane [⋀^Fin 2]→L[ℝ] ℝ))).mpr hw
  have hs := (hvol (U z)).comp z (h.of_le (show (0 : ℕ∞ω) ≤ 1 by simp))
  let w : Fin 2 → ∀ y : P, TangentSpace J₀ (U y) :=
    fun i y => mfderiv J J₀ U y (axes i)
  have hv : ∀ i, ContMDiffAt J ((J₀).prod J₀) 0
      (fun y => TotalSpace.mk' Plane (E := fun x : M => TangentSpace J₀ x) (U y) (w i y)) z := by
    intro i
    let s : P → TangentBundle J P := fun y => ⟨y,axes i⟩
    have hs' : ContMDiff J ((J).prod J) 0 s := by
      apply contMDiff_zero_iff.mpr
      exact (tangentBundleModelSpaceHomeomorph J).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (h.contMDiffAt_tangentMap (X := s z) (m := 0) (by simp)).comp z (hs' z)
  have ht := ContMDiffAt.continuousAlternatingMap_bundle_apply
    (IB := J₀) (IM := J) (F₁ := Plane) (F₂ := ℝ)
    (E₁ := fun x : M => TangentSpace J₀ x) (E₂ := Bundle.Trivial M ℝ)
    (b := U) (v := w) (ϕ := fun t => vol (U t)) hs hv
  exact ((FiberBundle.continuousAt_totalSpace ℝ _).mp ht.continuousAt).2


omit [IsManifold J₀ ∞ M] in
theorem density_congr (vol : ∀ x : M, TangentSpace J₀ x [⋀^Fin 2]→L[ℝ] ℝ)
    {U V : P → M} {z : P} (h : U =ᶠ[𝓝 z] V) :
    density vol U z = density vol V z := by
  unfold density
  rw [h.mfderiv_eq,h.eq_of_nhds]
  rfl

omit [IsManifold J₀ ∞ M] in
theorem density_comp (vol : ∀ x : M, TangentSpace J₀ x [⋀^Fin 2]→L[ℝ] ℝ)
    {U : P → M} {f : P → P} {z : P} {D : P →L[ℝ] P} {a : ℝ}
    (hu : ContMDiffAt J J₀ 1 U (f z)) (h : HasFDerivAt f D z)
    (h₀ : D (axes 0) = axes 0) (h₁ : D (axes 1) = a • axes 1) :
    density vol (U ∘ f) z = a * density vol U (f z) := by
  let L : P →ₗ[ℝ] TangentSpace J₀ (U (f z)) := (mfderiv J J₀ U (f z)).toLinearMap
  let v := fun i => L (axes i)
  have hv : (fun i => L (D (axes i))) = Function.update v 1 (a • v 1) := by
    funext i
    fin_cases i <;> simp [v,h₀,h₁]
  unfold density
  rw [mfderiv_comp z (hu.mdifferentiableAt one_ne_zero) h.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,h.fderiv]
  change vol (U (f z)) (fun i => L (D (axes i))) = a * vol (U (f z)) v
  rw [hv,ContinuousAlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]

variable {c : Seam.Loop M} (B : Tube.Band c)

omit [IsManifold J₀ ∞ M] in
/-- 胶合的一阶变换律，仅用中心点附近的周期等式。 -/
theorem seam_density (vol : ∀ x : M, TangentSpace J₀ x [⋀^Fin 2]→L[ℝ] ℝ) :
    density vol B.U (1,0) = B.sign * density vol B.U (0,0) := by
  let f : P → P := fun z => z + (1,0)
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap (B.sign • ContinuousLinearMap.id ℝ ℝ)
  have hf : f 0 = (1,0) := by simp [f]
  have hD : D 0 = 0 := map_zero D
  have he : B.U ∘ f =ᶠ[𝓝 (0:P)] B.U ∘ D := by
    filter_upwards [B.periodic_near 0] with z hz
    change B.U (z.1 + 1,z.2 + 0) = B.U (z.1,B.sign * z.2)
    rwa [add_zero]
  have h₁ := density_comp (U := B.U) (f := f) (a := 1) (z := 0) vol
    (by rw [hf]; exact B.smooth 1) ((hasFDerivAt_id 0).add_const (1,0))
    rfl (by simp)
  have h₂ := density_comp (U := B.U) (f := D) (a := B.sign) (z := 0) vol
    (by rw [hD]; exact B.smooth 0) D.hasFDerivAt
    (by change ((1:ℝ),B.sign * 0) = (1,0); simp)
    (by change ((0:ℝ),B.sign * 1) = (B.sign * 0,B.sign * 1); simp)
  rw [one_mul,hf] at h₁
  rw [hD] at h₂
  exact h₁.symm.trans ((density_congr vol he).trans h₂)


/-- 可定向曲面上，一圈后的横向坐标符号必为正。
不需嵌入的管状邻域，事实上只用了中线上的一阶正则性。 -/
theorem band_sign (ho : SurfaceOrientable M) : B.sign = 1 := by
  obtain ⟨vol,hn,hc⟩ := ho
  let d : ℝ → ℝ := fun t => density vol B.U (t,0)
  have hne (t : ℝ) : d t ≠ 0 := density_ne hn (B.injective t)
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun t =>
    (density_continuousAt hc (B.smooth t)).comp (f := fun u : ℝ => (u,(0:ℝ)))
      (show ContinuousAt (fun u : ℝ => (u,(0:ℝ))) t by fun_prop)
  have hz : (0:ℝ) ∉ range d := fun ⟨t,ht⟩ => hne t ht
  rcases B.signs with he | he
  · exact he
  have h : d 1 = B.sign * d 0 := seam_density B vol
  rw [he,neg_one_mul] at h
  exfalso
  apply hz
  rcases le_total (d 0) 0 with hn | hp
  · exact intermediate_value_univ 0 1 hd ⟨hn,by linarith⟩
  · exact intermediate_value_univ 1 0 hd ⟨by linarith,hp⟩

include B

/-- 取半个管宽，同时得到一条离开中线的闭路和连到它的自由同伦。 -/
theorem band_pushoff (ho : SurfaceOrientable M) :
    ∃ H : C(I × I,M), (∀ s, H (s,0) = c.path s) ∧
    (∀ s, H (s,1) ∉ Seam.carrier c) ∧ ∀ t, H (0,t) = H (1,t) := by
  let f : I × I → P := fun z => (z.1,B.width / 2 * z.2)
  have hw (t : I) : |B.width / 2 * (t:ℝ)| < B.width := by
    rw [abs_of_nonneg (mul_nonneg (half_pos B.pos).le t.property.1)]
    exact (mul_le_of_le_one_right (half_pos B.pos).le t.property.2).trans_lt
      (half_lt_self B.pos)
  have hc : Continuous (B.U ∘ f) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (B.diffeo (f z) (hw z.2)).1.continuousAt.comp (f := f)
      (show ContinuousAt f z by unfold f; fun_prop)
  refine ⟨⟨B.U ∘ f,hc⟩,?_,?_,?_⟩
  · intro s
    change B.U (s,B.width / 2 * (0:ℝ)) = c.path s
    rw [mul_zero,B.zero]
  · intro s
    exact B.avoid s _ (mul_ne_zero (half_pos B.pos).ne' one_ne_zero) (hw 1)
  · intro t
    have he := B.period 0 _ (hw t)
    rw [zero_add,band_sign B ho,one_mul] at he
    exact he.symm

/-- 无论选哪一组局部侧别，定向曲面中的嵌入带自交为零。 -/
theorem band_parity (ho : SurfaceOrientable M) {ι : Type*} (S : Sides (Seam.carrier c) ι) :
    S.parity (Seam.cls c) = 0 := by
  obtain ⟨H,hb,ha,hc⟩ := band_pushoff B ho
  exact S.two_sided c.path H hb ha hc

end AreaForm

end BKP.Intersection
