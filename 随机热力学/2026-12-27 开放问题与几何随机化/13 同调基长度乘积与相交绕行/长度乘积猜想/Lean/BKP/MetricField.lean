module
public import BKP.Energy
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# 坐标中的度量张量

从切丛给出的光滑内积取局部平凡化，使欧氏坐标中的能量和流形中的实际速度
平方一致。只把系数光滑延拓到整个坐标平面，不要求延拓处仍有非退化性。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Velocity BKP.Endpoint Manifold Bundle
namespace BKP.Diagonal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local notation "J₀" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

/-- 用截断函数把局部系数延拓。支撑完全落在已知光滑的区域内。 -/
theorem extend_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Plane → F} {a : Plane}
    (h : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x) :
    ∃ f : Plane → F, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 a] g := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  let b : ContDiffBump a := ⟨r/4,r/2,by positivity,by linarith⟩
  let f (x : Plane) := b x • g x
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : dist x a < r
    · exact b.contDiffAt.smul (hb hx)
    have ht : b.rOut < dist x a := by change r/2 < _; linarith
    apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds ht)] with u hu
    change b.rOut < dist u a at hu
    simp [f,b.zero_of_le_dist hu.le]
  refine ⟨f,hf,?_⟩
  filter_upwards [b.eventuallyEq_one] with x hx
  change b x • g x = g x
  rw [show b x = 1 from hx,one_smul]

lemma form_invertible (L : Form Plane) (h : ∀ v : Plane, v ≠ 0 → 0 < L v v) :
    L.IsInvertible := by
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have he : L v = 0 := hv
    have hp := h v hn
    rw [he] at hp
    exact lt_irrefl _ hp
  have he : Module.finrank ℝ Plane = Module.finrank ℝ (Endpoint.Dual Plane) :=
    (InnerProductSpace.toDual ℝ Plane).toLinearEquiv.finrank_eq
  have hl : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- 在同一组局部平凡化中写出张量，而非在每个点另取一个标架。 -/
theorem coordinate_tensor (x : M) :
    ∃ g : M → Form Plane, ∀ᶠ y in 𝓝 x,
      ContMDiffAt J₀ 𝓘(ℝ,Form Plane) ∞ g y ∧
        ∀ v w : Plane, g y v w =
          ⟪(trivializationAt Plane (TangentSpace J₀) x).symmL ℝ y v,
            (trivializationAt Plane (TangentSpace J₀) x).symmL ℝ y w⟫ := by
  obtain ⟨G,hG,hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := J₀) (n := ∞) (F := Plane) (E := fun x : M => TangentSpace J₀ x)
  let e := trivializationAt Plane (TangentSpace J₀) x
  let H := trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (fun y : M => TangentSpace J₀ y →L[ℝ] TangentSpace J₀ y →L[ℝ] ℝ) x
  let g : M → Form Plane := fun y => (H ⟨y,G y⟩).2
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hH : x ∈ H.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine ⟨g,?_⟩
  filter_upwards [e.open_baseSet.mem_nhds he,H.open_baseSet.mem_nhds hH] with y hy hy'
  refine ⟨(H.contMDiffAt_section_iff (IB := J₀) (s := G) hy').mp (hG y),?_⟩
  intro v w
  change (H ⟨y,G y⟩).2 v w = ⟪e.symmL ℝ y v,e.symmL ℝ y w⟫
  rw [e.symmL_apply hy,e.symmL_apply hy,hinner]
  unfold H
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates Plane (TangentSpace J₀) (Plane →L[ℝ] ℝ)
    (fun y : M => TangentSpace J₀ y →L[ℝ] ℝ) x y x y (G y) v w = _
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp [e]

set_option maxHeartbeats 650000 in
theorem chart_tensor (x : M) :
    ∃ m : Endpoint.Tensor Plane, ∀ᶠ y in 𝓝 x,
      y ∈ (chartAt Plane x).source ∧ ∀ v w : Plane, m.g (extChartAt J₀ x y) v w =
        ⟪(trivializationAt Plane (TangentSpace J₀) x).symmL ℝ y v,
          (trivializationAt Plane (TangentSpace J₀) x).symmL ℝ y w⟫ := by
  obtain ⟨g,hg⟩ := coordinate_tensor x
  let e := extChartAt J₀ x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
    have h : e.symm (e x) = x := e.left_inv (by simp [e])
    simpa only [h] using hc.tendsto
  have hs : ∀ᶠ a in 𝓝 (e x), ContDiffAt ℝ ∞ (g ∘ e.symm) a := by
    filter_upwards [ht.eventually hg,extChartAt_target_mem_nhds («I» := J₀) x] with a ha ha'
    have hsm : ContMDiffAt J₀ J₀ ∞ e.symm a :=
      (contMDiffWithinAt_extChartAt_symm_range x ha').contMDiffAt (by
        rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
    exact contMDiffAt_iff_contDiffAt.mp (ha.1.comp _ hsm)
  obtain ⟨f,hf,he⟩ := extend_field hs
  refine ⟨⟨f,hf⟩,?_⟩
  have hc : ContinuousAt e x := continuousAt_extChartAt x
  filter_upwards [hc.eventually he,hg,chart_source_mem_nhds Plane x] with y hy hgy hsrc
  have hey : y ∈ e.source := by rwa [show e.source = _ from extChartAt_source J₀ x]
  refine ⟨hsrc,?_⟩
  change ∀ v w : Plane, f (e y) v w = _
  rw [hy,Function.comp_apply,e.left_inv hey]
  exact hgy.2

/-- 用于把新构造的曲线从坐标平面送回曲面。 -/
def Pull (x : M) (m : Endpoint.Tensor Plane) (a : Plane) : Prop :=
  a ∈ (extChartAt J₀ x).target ∧
  ∀ v : Plane, m.g a v v =
    ‖mfderivWithin J₀ J₀ (extChartAt J₀ x).symm (range J₀) a v‖ ^ 2

/-- 用于把任意竞争曲线送进坐标平面。 -/
def Push (x : M) (m : Endpoint.Tensor Plane) (y : M) : Prop :=
  y ∈ (chartAt Plane x).source ∧
  ∀ v : TangentSpace J₀ y, m.g (extChartAt J₀ x y)
    (mfderiv J₀ J₀ (extChartAt J₀ x) y v)
    (mfderiv J₀ J₀ (extChartAt J₀ x) y v) = ‖v‖ ^ 2

set_option maxHeartbeats 850000 in
/-- 同一度量张量控制两个方向。还记录精确的 Cauchy–Schwarz 不等式。 -/
theorem metric_field (x : M) :
    ∃ m : Endpoint.Tensor Plane,
      (∀ᶠ y in 𝓝 x, Push x m y) ∧
      ∀ᶠ a in 𝓝 (extChartAt J₀ x x), Pull x m a ∧
        ((m.g a).IsInvertible ∧ ∀ v w, m.g a v w = m.g a w v) ∧
        ∀ v w : Plane, (m.g a v w)^2 ≤ m.g a v v * m.g a w w := by
  obtain ⟨m,hg⟩ := chart_tensor x
  let f := extChartAt J₀ x
  let e := trivializationAt Plane (TangentSpace J₀) x
  refine ⟨m,?_,?_⟩
  · filter_upwards [hg] with y hy
    have hb : y ∈ e.baseSet := by
      rw [show e.baseSet = _ from TangentBundle.trivializationAt_baseSet x]
      exact hy.1
    refine ⟨hy.1,?_⟩
    intro v
    have he : e.symmL ℝ y (e.continuousLinearMapAt ℝ y v) = v := by
      rw [e.symmL_apply hb,← e.coe_continuousLinearEquivAt_eq hb,
        ← e.continuousLinearEquivAt_symm_apply ℝ y hb]
      exact (e.continuousLinearEquivAt ℝ y hb).symm_apply_apply v
    rw [hy.2,← TangentBundle.continuousLinearMapAt_trivializationAt («I» := J₀) hy.1]
    exact (congrArg (fun u : TangentSpace J₀ y => ⟪u,u⟫) he).trans
      (real_inner_self_eq_norm_sq v)
  have ht : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    have hc : ContinuousAt f.symm (f x) := continuousAt_extChartAt_symm x
    have h : f.symm (f x) = x := f.left_inv (by simp [f])
    simpa only [h] using hc.tendsto
  filter_upwards [ht.eventually hg,extChartAt_target_mem_nhds («I» := J₀) x] with a ha ha'
  let y := f.symm a
  have hsrc : y ∈ (chartAt Plane x).source := ha.1
  have hb : y ∈ e.baseSet := by
    rw [show e.baseSet = _ from TangentBundle.trivializationAt_baseSet x]
    exact hsrc
  have hback : extChartAt J₀ x y = a := f.right_inv ha'
  have htens (v w : Plane) : m.g a v w = ⟪e.symmL ℝ y v,e.symmL ℝ y w⟫ := by
    exact (congrArg (fun u => m.g u v w) hback.symm).trans (ha.2 _ _)
  refine ⟨⟨ha',?_⟩,⟨?_,?_⟩,?_⟩
  · intro v
    rw [htens,real_inner_self_eq_norm_sq]
    unfold e
    rw [TangentBundle.symmL_trivializationAt («I» := J₀) hsrc,hback]
    rfl
  · apply form_invertible
    intro v hv
    rw [htens,real_inner_self_eq_norm_sq,e.symmL_apply hb,
      ← e.continuousLinearEquivAt_symm_apply ℝ y hb]
    exact sq_pos_of_pos (norm_pos_iff.mpr
      ((map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ y hb).symm.injective).mpr hv))
  · intro v w
    rw [htens,htens,real_inner_comm]
  intro v w
  rw [htens,htens,htens,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

end BKP.Diagonal
