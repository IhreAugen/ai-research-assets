module

public import BKP.SignedGeometricChart
public import BKP.IntersectionTimePath

/-!
# 光滑横截交数唯一决定整数交形式

每个管带内的小平移都是同调等价的光滑简单闭曲线。
对任意两条带，沿第一条选取一维正则值即可同时做到横截。
由于带的中心类生成整数同调，所有横截点的符号和唯一决定整个双线性形式。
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

variable (B C : Ribbon M) {r s : ℝ}

omit [IsManifold J ∞ M] [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
theorem axis_run (hr : |r| < B.width) : B.axis r = run (B.loop hr) := by
  funext t
  let u : I := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have he : run (B.loop hr) t = run (B.loop hr) u := by
    apply run_congr
    change _ = ((Int.fract t : ℝ) : Rounding.Circle)
    rw [Int.fract,AddCircle.coe_sub,Tube.coe_int,sub_zero]
  rw [he,run_eq]
  exact (B.fract hr t).symm

omit [IsManifold J ∞ M] [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
theorem axis_smooth (hr : |r| < B.width) :
    ContMDiff L₁ J ∞ (B.axis r) := by
  intro t
  apply (B.regular (t,r) hr).1.comp (f := fun u : ℝ ↦ (u,r))
  exact contMDiffAt_iff_contDiffAt.mpr (by fun_prop)

omit [IsManifold J ∞ M] [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
theorem axis_immersed (hr : |r| < B.width) (t : ℝ) :
    ImmersedAt (B.axis r) t := by
  obtain ⟨_,e,he,hU,hi⟩ := B.regular (t,r) hr
  let g : ℝ → Point := fun u ↦ (u,r)
  have hg : Continuous g := by unfold g; fun_prop
  have hu : ContMDiffAt J L₁ ∞ (Prod.fst ∘ e.symm) (B.axis r t) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff (n := ∞)).contMDiffAt.comp _ hi
  apply Parameter.immersed_of_inverse (axis_smooth B hr t) hu
  filter_upwards [hg.continuousAt.eventually (hU.and (e.open_source.eventually_mem he))] with v hv
  change (e.symm (B.U (g v))).1 = v
  rw [hv.1,e.left_inv hv.2]

def parallel (hr : |r| < B.width) : Seam.Loop M where
  base := B.U (0,r)
  path := B.loop hr
  simple := (B.simple hr).mono (fun _ h ↦ h.2)
  regular := by
    intro t
    change ImmersedAt (run (B.loop hr)) t
    rw [← axis_run]
    exact axis_immersed B hr t
  finite := by
    have hg := axis_smooth B hr
    rw [Tube.length_of_integral (B.loop hr) (γ := B.axis r) (fun _ ↦ rfl)
      (hg.of_le (by simp)) (Parameter.velocity_continuous hg)]
    exact ENNReal.ofReal_ne_top

theorem vel_parallel (hr : |r| < B.width) (t : ℝ) :
    velocity (parallel B hr).path t = B.tangent (t,r) := by
  change velocity (B.loop hr) t = _
  unfold velocity
  rw [← axis_run]
  exact (B.axis_diff hr t).2

/-- 一条圈沿第一条带平移到正则值，两条同调类均保持不变。 -/
theorem representatives :
    ∃ c d : Seam.Loop M, loopClass ℤ c.path = B.cls ∧ loopClass ℤ d.path = C.cls ∧
      Transverse V c.path d.path := by
  obtain ⟨r,_,hr,hw⟩ := B.regular_shift C C.center_lt
  refine ⟨parallel B hr,parallel C C.center_lt,B.homology hr,rfl,?_⟩
  intro u t he
  have he' : C.axis 0 t = B.U (u,r) := he.symm
  have h₁ : C.axis 0 t ∈ B.zone := he'.symm ▸ B.mem_zone (u,r) hr
  have h₂ : (B.level ∘ C.axis 0) t = r := by rw [comp_apply,he',B.level_at _ hr]
  obtain ⟨a,ha,hn⟩ := hw t h₁ h₂
  have hh := ha.unique (B.derivative C C.center_lt t h₁)
  rw [he'] at hh
  unfold determinant
  rw [vel_parallel,vel_parallel]
  change area V (B.U (u,r)) (B.tangent (u,r)) (C.tangent (t,0)) ≠ 0
  rw [B.at_tangent V (z := (u,r)) hr]
  exact mul_ne_zero (B.jac_ne V hr) (fun h ↦ hn (hh.trans h))

omit [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
/-- 这里的横截条件等价于通常的两个切向量线性无关。 -/
theorem determinant_ne_iff (p : Path x x) (q : Path y y) (u t : I) :
    determinant V p q u t ≠ 0 ↔
      LinearIndependent ℝ (![velocity p u,velocity q t] : Fin 2 → Plane) := by
  let w : Fin 2 → TangentSpace J (p u) := ![velocity p u,velocity q t]
  change (V.vol (p u)) w ≠ 0 ↔ LinearIndependent ℝ w
  constructor
  · intro hn
    exact of_not_not fun h ↦ hn ((V.vol (p u)).toAlternatingMap.map_linearDependent w h)
  intro hl
  have hd : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace J (p u)) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ Plane
    simp [Plane]
  let D := basisOfLinearIndependentOfCardEqFinrank hl hd
  have hD := ((V.vol (p u)).toAlternatingMap.map_basis_ne_zero_iff D).mpr
    (fun h ↦ V.ne _ (ContinuousAlternatingMap.toAlternatingMap_injective h))
  rw [show ⇑D = w from coe_basisOfLinearIndependentOfCardEqFinrank hl hd] at hD
  exact hD

omit [RiemannianBundle (fun z : M ↦ TangentSpace J z)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun z : M ↦ TangentSpace J z)]
    [IsRiemannianManifold J M] in
theorem transverse_iff (p : Path x x) (q : Path y y) :
    Transverse V p q ↔ ∀ u t : I, p u = q t →
      LinearIndependent ℝ (![velocity p u,velocity q t] : Fin 2 → Plane) := by
  simp only [Transverse,determinant_ne_iff]

variable [CompactSpace M] [Nonempty M]

/-- 成对横截简单圈按正交点数减负交点数计算。 -/
theorem count_pos_neg (c d : Seam.Loop M) (h : Transverse V c.path d.path) :
    let S := (points_finite V c d h).toFinset
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) =
      ((S.filter fun z ↦ signAt V c d z = 1).card : ℤ) -
      (S.filter fun z ↦ signAt V c d z = -1).card := by
  intro S
  rw [form_points V c d h]
  have he (z : M) : signAt V c d z = (if signAt V c d z = 1 then 1 else 0) -
      (if signAt V c d z = -1 then 1 else 0) := by
    unfold signAt sgn
    split <;> norm_num
  rw [Finset.sum_congr rfl (fun z _ ↦ he z),Finset.sum_sub_distrib,
    ← Finset.sum_filter,← Finset.sum_filter]
  simp [S]

/-- 在所有光滑简单横截圈上，按先后两个切向为正向时取 +1。 -/
def CountsCrossings (w : LinearMap.BilinForm ℤ (H1 ℤ M)) : Prop :=
  ∀ (c d : Seam.Loop M) (h : Transverse V c.path d.path),
    w (loopClass ℤ c.path) (loopClass ℤ d.path) =
      ∑ z ∈ (points_finite V c d h).toFinset, signAt V c d z

/-- 通常横截点的符号和在整个整数同调模上刻画交形式。 -/
theorem characterization (w : LinearMap.BilinForm ℤ (H1 ℤ M)) :
    CountsCrossings V w ↔ w = V.form := by
  constructor
  · intro hw
    have he (B C : Ribbon M) : w B.cls C.cls = V.form B.cls C.cls := by
      obtain ⟨c,d,hc,hd,ht⟩ := representatives V B C
      rw [← hc,← hd,hw c d ht,form_points V c d ht]
    apply LinearMap.ext
    intro z
    apply V.ext
    intro C
    have hv : w.flip C.cls = V.form.flip C.cls := V.ext (fun B ↦ he B C)
    exact DFunLike.congr_fun hv z
  rintro rfl c d h
  exact form_points V c d h

theorem unique_extension : ∃! w, CountsCrossings V w :=
  ⟨V.form,(characterization V _).mpr rfl,fun _ hw ↦ (characterization V _).mp hw⟩

end Geometric
end BKP.Intersection
