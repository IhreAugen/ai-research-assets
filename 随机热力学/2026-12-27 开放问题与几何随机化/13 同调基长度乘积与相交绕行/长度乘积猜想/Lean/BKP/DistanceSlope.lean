module
public import BKP.SignedEdgeScalar
public import BKP.ScalarBracket

/-!
# 黎曼距离的微分界

任给切向量，取直线的坐标逆像实现它。对沿曲线的距离商取极限，
由三角不等式恢复距离函数可微点处的单位斜率界。
-/

@[expose] public noncomputable section
namespace BKP.GeodesicODE
open Set Filter Manifold Bundle Function unitInterval
open scoped ContDiff Bundle Topology RealInnerProductSpace
local notation "J" => 𝓘(ℝ, Plane)
local notation "R₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]

/-- 采用图心的模型空间表示切向量。 -/
theorem realize (x : M) (v : Plane) :
    ∃ u : ℝ → M, u 0 = x ∧ MDifferentiableAt R₁ J u 0 ∧
      (mfderiv R₁ J u 0 1 : Plane) = v := by
  let C := extChartAt J x
  let q : ℝ → Plane := fun s => C x + s • v
  let u := C.symm ∘ q
  have q0 : q 0 = C x := by simp [q]
  have qd : HasDerivAt q v 0 := by
    simpa [q] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (C x))
  have hx : C x ∈ C.target := C.map_source (mem_extChartAt_source x)
  have he : u 0 = x := by rw [show u 0 = C.symm (q 0) by rfl,q0,C.left_inv (mem_extChartAt_source x)]
  have hc : MDifferentiableAt J J C.symm (q 0) := by
    rw [q0]
    apply (mdifferentiableWithinAt_extChartAt_symm hx).mdifferentiableAt
    simp
  have hd : MDifferentiableAt R₁ J u 0 :=
    hc.comp _ (mdifferentiableAt_iff_differentiableAt.mpr qd.differentiableAt)
  refine ⟨u,he,hd,?_⟩
  have heq : C ∘ u =ᶠ[𝓝 0] q := by
    filter_upwards [qd.continuousAt.eventually
      (show ∀ᶠ z in 𝓝 (q 0), z ∈ C.target from q0.symm ▸ extChartAt_target_mem_nhds («I» := J) x)]
      with s hs
    exact C.right_inv hs
  have ha : MDifferentiableAt J J C (u 0) := by
    rw [he]
    exact mdifferentiableAt_extChartAt (mem_chart_source Plane x)
  have eq := mfderiv_comp 0 ha hd
  have idd : ∀ w : Plane, (mfderiv J J C (u 0) w : Plane) = w := by
    rw [he]
    intro w
    rw [show C = extChartAt J x from rfl,mfderiv_extChartAt_self]
    rfl
  rw [← idd (mfderiv R₁ J u 0 1)]
  change (mfderiv J J C (u 0) ∘L mfderiv R₁ J u 0) 1 = _
  rw [← eq,mfderiv_eq_fderiv,heq.fderiv_eq]
  exact qd.deriv

omit [IsManifold J ∞ M] in
/-- 沿曲线求导。右侧取值为实数，不改变标量模型。 -/
theorem derivative {u : ℝ → M} {s : ℝ} {f : M → ℝ}
    (hu : MDifferentiableAt R₁ J u s) (hf : MDifferentiableAt J R₁ f (u s)) :
    HasDerivAt (f ∘ u) (mvfderiv J f (u s) (mfderiv R₁ J u s 1)) s := by
  have h := (mdifferentiableAt_iff_differentiableAt.mp (hf.comp s hu)).hasDerivAt
  have he := congrArg (fun k => k (1 : TangentSpace R₁ s)) (mfderiv_comp s hf hu)
  rw [mfderiv_eq_fderiv] at he
  have e : deriv (f ∘ u) s = mvfderiv J f (u s) (mfderiv R₁ J u s 1) := he
  exact e ▸ h

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem along {u : ℝ → M} {s : ℝ} {f : M → ℝ} {a : ℝ}
    (hu : MDifferentiableAt R₁ J u s) (hf : MDifferentiableAt J R₁ f (u s))
    (hl : ∀ y z, f z - f y ≤ a * dist y z) :
    mvfderiv J f (u s) (mfderiv R₁ J u s 1) ≤ a * ‖mfderiv R₁ J u s 1‖ := by
  have h := (derivative hu hf).tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
  refine le_of_tendsto_of_tendsto h ((Tube.velocity_limit hu).const_mul a) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hl _ _) (sub_nonneg.mpr (le_of_lt ht))

theorem bound {f : M → ℝ} {a : ℝ} {x : M}
    (hf : MDifferentiableAt J R₁ f x)
    (hl : ∀ y z, f z - f y ≤ a * dist y z) (v : TangentSpace J x) :
    mvfderiv J f x v ≤ a * ‖v‖ := by
  obtain ⟨u,h0,hd,hv⟩ := realize x v
  have h := along hd (h0.symm ▸ hf) hl
  let h' (z : M) (w : Plane) : Prop :=
    mvfderiv J f z w ≤ a * ‖(show TangentSpace J z from w)‖
  change h' (u 0) (mfderiv R₁ J u 0 1) at h
  rw [hv,h0] at h
  exact h

/-- 若一个范数至多 a 的线性泛函沿长度 a 的向量 v 取等，
则它恰为与 v 作内积。把上界写成对 t 的非负二次式即可。 -/
theorem saturated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E →L[ℝ] ℝ) {a : ℝ} {v : E}
    (hF : ∀ w, F w ≤ a * ‖w‖) (hv : ‖v‖ = a) (he : F v = a^2)
    (w : E) : ⟪v,w⟫ = F w := by
  have hh : ∀ t : ℝ, 0 ≤ ‖w‖^2 * (t*t) + (2 * (⟪v,w⟫ - F w)) * t + 0 := by
    intro t
    have h : 2 * F (v + t • w) ≤ a^2 + ‖v + t • w‖^2 := by
      nlinarith [hF (v + t • w),sq_nonneg (a - ‖v + t • w‖)]
    rw [map_add,he,map_smul,smul_eq_mul,norm_add_sq_real,hv,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    linarith
  have d := discrim_le_zero hh
  simp only [discrim,mul_zero,sub_zero] at d
  nlinarith [sq_nonneg (⟪v,w⟫ - F w)]

end BKP.GeodesicODE
