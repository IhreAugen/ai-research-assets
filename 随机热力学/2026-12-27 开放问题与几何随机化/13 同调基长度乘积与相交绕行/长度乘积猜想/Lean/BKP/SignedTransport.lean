module
public import BKP.SignedRead

/-!
# 保持面积元的局部微分同胚下搬运有向管带

只要求中心圈位于定义域中。先在一个周期上缩窄管带，随后搬运；
沿任意连续闭路，新的势同旧势逐点局部相等。因此无须横截性。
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

namespace Ribbon
variable (B : Ribbon M)

theorem narrow {A : Set M} (hA : IsOpen A) (h : range (B.loop B.center_lt) ⊆ A) :
    ∃ d : ℝ, 0 < d ∧ d ≤ B.width ∧ ∀ z : Point, |z.2| < d → B.U z ∈ A := by
  have he : Icc (0:ℝ) 1 ×ˢ {(0:ℝ)} ⊆ interior (B.U ⁻¹' A) := by
    rintro ⟨s,r⟩ ⟨_,hr⟩
    change r = 0 at hr
    subst r
    exact mem_interior_iff_mem_nhds.mpr
      ((B.regular (s,0) B.center_lt).1.continuousAt.preimage_mem_nhds
        (hA.mem_nhds (h (B.loop_mem B.center_lt s))))
  obtain ⟨a,b,_,hb,ha,h₀,hab⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior he
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hb.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  refine ⟨min d B.width,lt_min hd B.pos,min_le_right _ _,?_⟩
  rintro ⟨s,r⟩ hr
  change |r| < min d B.width at hr
  rw [← B.fract (lt_min_iff.mp hr).2]
  have ht : Int.fract s ∈ a := ha ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hu : r ∈ b := hd' (by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact (lt_min_iff.mp hr).1)
  exact show (Int.fract s,r) ∈ B.U ⁻¹' A from interior_subset (hab ⟨ht,hu⟩)

end Ribbon

variable [IsManifold J ∞ M] {N : Type*} [MetricSpace N] [ChartedSpace Plane N] [IsManifold J ∞ N]
  {V : SignedVolume M} {W : SignedVolume N}

/-- 在开子集 U 上将嵌入 j 实现为保持给定连续面积元的微分同胚。 -/
structure SignedChart (V : SignedVolume M) (W : SignedVolume N)
    (U : Set M) (j : C(↥U,N)) where
  e : OpenPartialHomeomorph M N
  source : U ⊆ e.source
  agree : ∀ x : ↥U, e x.val = j x
  smooth : ContMDiffOn J J ∞ e e.source
  inverse : ContMDiffOn J J ∞ e.symm e.target
  vol : ∀ x ∈ e.source, ∀ v : Fin 2 → TangentSpace J x,
    W.vol (e x) (fun i => mfderiv J J e x (v i)) = V.vol x v

namespace SignedChart
variable {U : Set M} {j : C(↥U,N)} (D : SignedChart V W U j)
  (B : Ribbon M) {d : ℝ}

theorem regular {z : Point} (hz : |z.2| < B.width) (hu : B.U z ∈ D.e.source) :
    DiffeoAt (D.e ∘ B.U) z := by
  obtain ⟨h,m,hm,he,hi⟩ := B.regular z hz
  refine ⟨(D.smooth.contMDiffAt (D.e.open_source.mem_nhds hu)).comp z h,
    m.trans D.e,⟨hm,show m z ∈ D.e.source by rw [← he.eq_of_nhds]; exact hu⟩,?_,?_⟩
  · exact he.fun_comp D.e
  have h' := D.inverse.contMDiffAt (D.e.open_target.mem_nhds (D.e.map_source hu))
  have hi' : ContMDiffAt J P ∞ m.symm (D.e.symm (D.e (B.U z))) := by
    rw [D.e.left_inv hu]
    exact hi
  exact hi'.comp _ h'

/-- 缩窄后再搬运，不作任意延拓。 -/
def move (hd : 0 < d) (hb : d ≤ B.width)
    (hs : ∀ z : Point, |z.2| < d → B.U z ∈ D.e.source) : Ribbon N where
  U := D.e ∘ B.U
  width := d
  pos := hd
  period r hr t := congrArg D.e (B.period r (hr.trans_le hb) t)
  regular z hz := D.regular B (hz.trans_le hb) (hs z hz)
  inj z w hz hw ht he := B.inj z w (hz.trans_le hb) (hw.trans_le hb) ht
    (D.e.injOn (hs z hz) (hs w hw) he)

variable (hd : 0 < d) (hb : d ≤ B.width)
    (hs : ∀ z : Point, |z.2| < d → B.U z ∈ D.e.source)

theorem face_eq : (D.move B hd hb hs).face W = B.face V := by
  have h₀ := hs (0,0) (by simpa using hd)
  have hf := (D.smooth.contMDiffAt
    (D.e.open_source.mem_nhds h₀)).mdifferentiableAt (by simp)
  apply congrArg Ribbon.sgn
  change AreaForm.density W.vol (D.e ∘ B.U) (0,0) = AreaForm.density V.vol B.U (0,0)
  unfold AreaForm.density
  rw [mfderiv_comp _ hf ((B.regular (0,0) B.center_lt).1.mdifferentiableAt (by simp))]
  exact D.vol _ h₀ (fun i => mfderiv P J B.U (0,0) (AreaForm.axes i))

theorem loop_iff {x : M} (hx : x ∈ D.e.source) :
    let C := D.move B hd hb hs
    D.e x ∈ range (C.loop C.center_lt) ↔ x ∈ range (B.loop B.center_lt) := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,D.e.injOn (hs (t,0) (by simpa using hd)) hx ht⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,rfl⟩

theorem level_near {x : M} (hx : x ∈ range (B.loop B.center_lt)) :
    let C := D.move B hd hb hs
    x ∈ B.zone ∧ D.e x ∈ C.zone ∧ ∀ᶠ y in 𝓝 x, C.level (D.e y) = B.level y := by
  let C := D.move B hd hb hs
  obtain ⟨t,rfl⟩ := hx
  refine ⟨B.mem_zone (t,0) B.center_lt,C.mem_zone (t,0) C.center_lt,?_⟩
  have hh : {z : Point | |z.2| < d} ∈ 𝓝 ((t:ℝ),0) :=
    (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (C.center_lt)
  filter_upwards [(B.regular (t,0) B.center_lt).image_mem hh] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact (C.level_at z hz).trans (B.level_at z (lt_of_lt_of_le hz hb)).symm

/-- 闭路可有任意多的相切、自交和停顿。 -/
theorem row_map {x : ↥U} (p : Path x x) :
    (D.move B hd hb hs).row W (loopClass ℤ (p.map j.continuous)) =
      B.row V (loopClass ℤ (p.map continuous_subtypeVal)) := by
  let C := D.move B hd hb hs
  have he := D.face_eq B hd hb hs
  change C.face W = B.face V at he
  rw [← one_mul (C.row W _),← one_mul (B.row V _)]
  apply Potential.integral_linear (C.potential C.center_lt (C.face W))
    (B.potential B.center_lt (B.face V)) (p.map j.continuous) (p.map continuous_subtypeVal)
    1 1 (fun _ => 0) rfl
  intro t
  by_cases ht : (p t).val ∈ range (B.loop B.center_lt)
  · obtain ⟨h₁,h₂,hg⟩ := D.level_near B hd hb hs ht
    rw [D.agree] at h₂
    refine ⟨true,h₂,true,h₁,?_⟩
    filter_upwards [(p.map continuous_subtypeVal).continuous.continuousAt.eventually hg] with s hs'
    change C.level (D.e (p s).val) = B.level (p s).val at hs'
    change 1 * C.step 0 (C.face W) (j (p s)) - 1 * B.step 0 (B.face V) (p s).val = 0
    rw [← D.agree,he,Ribbon.step,Ribbon.step,hs',sub_self]
  have hn : j (p t) ∉ range (C.loop C.center_lt) := by
    rw [← D.agree]
    exact fun h => ht ((D.loop_iff B hd hb hs (D.source (p t).property)).mp h)
  refine ⟨false,hn,false,ht,Eventually.of_forall fun _ => ?_⟩
  exact sub_self _

end SignedChart
end BKP.Intersection
