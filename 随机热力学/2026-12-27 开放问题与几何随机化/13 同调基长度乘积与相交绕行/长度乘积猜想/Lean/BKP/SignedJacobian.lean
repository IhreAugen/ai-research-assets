module
public import BKP.SignedPotential

/-!
# 有向横截速度与面积形式

二形式测量两条切向量的行列式。将第二个向量分解为管带的切向与法向分量，
便得到行列式等于管带的定向密度乘横截速度。交换两条曲线只改变符号。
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

/-- 选定一个连续处处非零的二形式。 -/
structure SignedVolume (M : Type*) [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] where
  vol : Volume.TopForm M
  ne : ∀ x, vol x ≠ 0
  cont : Continuous (Volume.sectionOf vol)

variable [IsManifold J ∞ M]

theorem SignedVolume.orientable (V : SignedVolume M) : SurfaceOrientable M :=
  ⟨V.vol,V.ne,V.cont⟩

def SignedVolume.choose (ho : SurfaceOrientable M) : SignedVolume M :=
  ⟨ho.choose,ho.choose_spec.1,ho.choose_spec.2⟩

namespace Ribbon
open AreaForm
variable (B C : Ribbon M) (V : SignedVolume M) {r s : ℝ}

def jac (z : Point) := AreaForm.density V.vol B.U z

def face := sgn (B.jac V (0,0))

theorem jac_ne {z : Point} (hz : |z.2| < B.width) : B.jac V z ≠ 0 :=
  density_ne V.ne (B.regular z hz).injective

theorem face_at {z : Point} (hz : |z.2| < B.width) : sgn (B.jac V z) = B.face V := by
  let D : Set Point := univ ×ˢ Ioo (-B.width) B.width
  have hc : IsPreconnected D := isPreconnected_univ.prod isPreconnected_Ioo
  have he (p : Point) : p ∈ D ↔ |p.2| < B.width := by simp [D,abs_lt]
  have ht : ContinuousOn (B.jac V) D := fun p hp =>
    (density_continuousAt V.cont
      ((B.regular p ((he _).mp hp)).1.of_le (by simp))).continuousWithinAt
  have hm : (0:ℝ) ∉ B.jac V '' D := by
    rintro ⟨p,hp,hp'⟩
    exact B.jac_ne V ((he p).mp hp) hp'
  have h₀ : ((0,0) : Point) ∈ D := (he _).mpr B.center_lt
  have h₁ := (he z).mpr hz
  unfold face sgn
  split <;> split
  · rfl
  · next hp hn =>
      exact (hm (hc.intermediate_value h₀ h₁ ht ⟨le_of_not_gt hn,hp.le⟩)).elim
  · next hn hp =>
      exact (hm (hc.intermediate_value h₁ h₀ ht ⟨le_of_not_gt hn,hp.le⟩)).elim
  · rfl

theorem face_unit : B.face V = 1 ∨ B.face V = -1 := by
  unfold face sgn
  split <;> simp

theorem flat_formula (W : Volume.Flat) (v : Point) :
    W ![axes 0,v] = W axes * v.2 := by
  have he : ![axes 0,v] = update axes 1 (v.1 • axes 0 + v.2 • axes 1) := by
    funext i
    fin_cases i <;> simp [axes]
  have h₀ : W (update axes 1 (axes 0)) = 0 :=
    W.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  rw [he,W.map_update_add,W.map_update_smul,W.map_update_smul,h₀,update_eq_self,
    smul_eq_mul,smul_eq_mul,mul_zero,zero_add,mul_comm]

/-- 用模型向量作显式坐标，允许沿同一个几何交点比较两组切向量。 -/
def area (x : M) (v w : Plane) := V.vol x ![v,w]

theorem area_swap (x : M) (v w : Plane) : area V x v w = -area V x w v := by
  have he : ![v,w] = ![w,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    funext i
    fin_cases i <;> simp
  unfold area
  rw [he]
  exact (V.vol x).toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)

def tangent (z : Point) : Plane := mfderiv P J B.U z (axes 0)
def vertical (x : M) (v : Plane) : ℝ := mfderiv J L₁ B.level x v

omit [IsManifold J ∞ M] in
theorem vertical_image {z : Point} (hz : |z.2| < B.width) (v : Point) :
    B.vertical (B.U z) (mfderiv P J B.U z v) = v.2 := by
  have hg := (B.level_smooth (B.mem_zone z hz)).mdifferentiableAt (by simp)
  have hf := (B.regular z hz).1.mdifferentiableAt (by simp)
  have h := mfderiv_comp z hg hf
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [(B.level_near z hz).mfderiv_eq,mfderiv_eq_fderiv,h₂.fderiv] at h
  exact (congr($h v)).symm

omit [IsManifold J ∞ M] in
theorem axis_diff (hr : |r| < B.width) (t : ℝ) :
    MDifferentiableAt L₁ J (B.axis r) t ∧
      (mfderiv L₁ J (B.axis r) t ((NormedSpace.fromTangentSpace t).symm 1) : Plane) =
        B.tangent (t,r) := by
  let G : ℝ → Point := fun s => (s,r)
  have hg : HasDerivAt G (1,0) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hu : MDifferentiableAt P J B.U (G t) :=
    (B.regular (t,r) hr).1.mdifferentiableAt (by simp)
  have hg' := mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt
  refine ⟨hu.comp t hg',?_⟩
  change (mfderiv L₁ J (B.U ∘ G) t ((NormedSpace.fromTangentSpace t).symm 1) : Plane) = _
  rw [mfderiv_comp t hu hg',mfderiv_eq_fderiv,hg.hasFDerivAt.fderiv]
  change (mfderiv P J B.U (G t) ((1:ℝ) • ((1,0):Point)) : Plane) = _
  rw [one_smul]
  rfl

omit [IsManifold J ∞ M] in
theorem derivative (hs : |s| < C.width) (t : ℝ) (hx : C.axis s t ∈ B.zone) :
    HasDerivAt (B.level ∘ C.axis s) (B.vertical (C.axis s t) (C.tangent (t,s))) t := by
  obtain ⟨hf,he⟩ := C.axis_diff hs t
  have hg := (B.level_smooth hx).mdifferentiableAt (by simp)
  have hd := mdifferentiableAt_iff_differentiableAt.mp (hg.comp t hf)
  have h := mfderiv_comp t hg hf
  rw [mfderiv_eq_fderiv,hd.hasDerivAt.hasFDerivAt.fderiv] at h
  have h' := congr($h ((NormedSpace.fromTangentSpace t).symm 1))
  change (1:ℝ) • deriv (B.level ∘ C.axis s) t =
    B.vertical (C.axis s t) (mfderiv L₁ J (C.axis s) t ((NormedSpace.fromTangentSpace t).symm 1)) at h'
  rw [one_smul,he] at h'
  exact h' ▸ hd.hasDerivAt

theorem at_tangent {z : Point} (hz : |z.2| < B.width) (w : Plane) :
    area V (B.U z) (B.tangent z) w = B.jac V z * B.vertical (B.U z) w := by
  let D : Point →ₗ[ℝ] Plane := (mfderiv P J B.U z).toLinearMap
  have hfin : Module.finrank ℝ Point = Module.finrank ℝ Plane := by simp [Point,Plane]
  have hD : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) hfin).mp
      (B.regular z hz).injective
  obtain ⟨v,rfl⟩ := hD w
  have he : B.vertical (B.U z) (D v) = v.2 := B.vertical_image hz v
  rw [he]
  have ht : (fun i => D (![axes 0,v] i)) = ![B.tangent z,D v] := by
    funext i
    fin_cases i <;> rfl
  unfold area
  rw [← ht]
  exact flat_formula (Volume.inPlane V.vol B.U z) v

/-- 横截性自动双向成立，且经定向密度校准的两读数恰相反。 -/
theorem swap_at_crossing {z w : Point} (hz : |z.2| < B.width) (hw : |w.2| < C.width)
    (he : B.U z = C.U w) (hn : B.vertical (C.U w) (C.tangent w) ≠ 0) :
    C.vertical (B.U z) (B.tangent z) ≠ 0 ∧
    B.face V * sgn (B.vertical (C.U w) (C.tangent w)) =
      -C.face V * sgn (C.vertical (B.U z) (B.tangent z)) := by
  have h₁ := B.at_tangent V hz (C.tangent w)
  have h₂ := C.at_tangent V hw (B.tangent z)
  have h : B.jac V z * B.vertical (C.U w) (C.tangent w) =
      -(C.jac V w * C.vertical (B.U z) (B.tangent z)) := by
    rw [he] at h₁
    rw [he,← h₁,← h₂,area_swap]
  have h₃ : C.vertical (B.U z) (B.tangent z) ≠ 0 := by
    intro hh
    rw [hh,mul_zero,neg_zero] at h
    exact mul_ne_zero (B.jac_ne V hz) hn h
  refine ⟨h₃,?_⟩
  have h₄ := congrArg sgn h
  rw [sgn_mul (B.jac_ne V hz) hn,sgn_neg (mul_ne_zero (C.jac_ne V hw) h₃),
    sgn_mul (C.jac_ne V hw) h₃,B.face_at V hz,C.face_at V hw,← neg_mul] at h₄
  exact h₄

end Ribbon
end BKP.Intersection
