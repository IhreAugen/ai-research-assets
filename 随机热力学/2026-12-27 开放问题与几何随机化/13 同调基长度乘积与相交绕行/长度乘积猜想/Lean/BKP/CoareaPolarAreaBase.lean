module

public import BKP.CoareaPolarBody

/-!
# 剪开前后底面面积的比较

用同一局部参数图在拼接前后测量，不需指定剖分。二维正定形式逐向量受 k 倍
控制时，其面积密度也受 k 倍控制。开覆盖可数化后按首次覆盖分割。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Coarea

/-- 使用 G 的一个坐标向量及其 G-正交方向比较两个行列式。 -/
theorem Form.density_mono {G H : Form} (hg : G.positive) (hh : H.positive)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ u v, H.square u v ≤ k * G.square u v) :
    Real.sqrt H.det ≤ k * Real.sqrt G.det := by
  have hz := zz_pos hg
  have hz' := zz_pos hh
  have hhg : H.zz ≤ k * G.zz := by simpa [square] using h 0 1
  have he := h G.zz (-G.az)
  rw [show G.square G.zz (-G.az) = G.zz * G.det by unfold square det; ring] at he
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow,Real.sq_sqrt (det_pos hg).le]
  apply le_of_mul_le_mul_right _ (pow_pos hz 2)
  calc
    H.det * G.zz ^ 2 =
        H.zz * H.square G.zz (-G.az) - (H.az * G.zz - G.az * H.zz) ^ 2 := by
      unfold square det
      ring
    _ ≤ H.zz * H.square G.zz (-G.az) := sub_le_self _ (sq_nonneg _)
    _ ≤ k * G.zz * (k * (G.zz * G.det)) :=
      mul_le_mul hhg he (hh _ _ (Or.inl hz.ne')).le (by positivity)
    _ = _ := by ring

local notation "J" => 𝓘(ℝ, Plane)

variable {M N : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]
  [MetricSpace N] [ChartedSpace Plane N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : N ↦ TangentSpace J x)]
  [IsRiemannianManifold J N]

theorem Patch.area_of_chart (C : Patch M) {s : Set Point} (hm : MeasurableSet s)
    (hs : s ⊆ C.e.source) :
    μHE[2] (C.e '' s) = ∫⁻ p in s, ENNReal.ofReal (Real.sqrt (C.form p).det) ∂plane := by
  simpa only [setLIntegral_const, one_mul, mul_one] using
    C.surface_integral hm hs (w := fun _ ↦ 1) measurable_const

theorem Patch.area_le (C : Patch M) (D : Patch N) {s : Set Point} (hm : MeasurableSet s)
    (hC : s ⊆ C.e.source) (hD : s ⊆ D.e.source) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ p ∈ s, ∀ v : Point, (D.form p).square v.1 v.2 ≤ k * (C.form p).square v.1 v.2) :
    μHE[2] (D.e '' s) ≤ ENNReal.ofReal k * μHE[2] (C.e '' s) := by
  rw [D.area_of_chart hm hD, C.area_of_chart hm hC,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hm
  intro p hp
  rw [← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal (Form.density_mono (C.positive (hC hp)) (D.positive (hD hp))
    hk (fun u v ↦ h p hp (u,v)))

end BKP.Coarea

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
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

variable [Nonempty M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace S.Capped] [BorelSpace S.Capped]

namespace Comparison

variable (G : S.Comparison) (h : PathConnectedSpace S.Capped)

theorem chart_image_measurable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : s ⊆ e.source) (hm : MeasurableSet s) :
    MeasurableSet (e '' s) := by
  by_cases h : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨x,_⟩ := h
  let d := e.target.piecewise e.symm (fun _ ↦ x)
  have hd : Measurable d :=
    e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have he : e '' s = e.target ∩ d ⁻¹' s := by
    rw [e.image_eq_target_inter_inv_preimage hs]
    ext y
    by_cases hy : y ∈ e.target <;> simp [d,hy]
  rw [he]
  exact e.open_target.measurableSet.inter (hd hm)

theorem body_chart (C : Patch M) {s : Set M} (hm : MeasurableSet s)
    (ht : s ⊆ C.e.target) (hs : s ⊆ S.fromSurface.source) :
    letI := G.metric h
    μHE[2] (S.fromSurface '' s) ≤ ENNReal.ofReal (21/20) * μHE[2] s ∧
      μHE[2] s ≤ ENNReal.ofReal (21/20) * μHE[2] (S.fromSurface '' s) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let U := C.e.symm '' s
  have hu : MeasurableSet U := chart_image_measurable C.e.symm ht hm
  have hi (p) (hp : p ∈ U) : p ∈ C.e.source ∧ C.e p ∈ S.fromSurface.source := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact ⟨C.e.map_target (ht hx),by rw [C.e.right_inv (ht hx)]; exact hs hx⟩
  have hs₁ : U ⊆ C.e.source := fun p hp ↦ (hi p hp).1
  have hs₂ : U ⊆ (G.lifted h C).e.source := fun p hp ↦ hi p hp
  have he : C.e '' U = s := by
    unfold U
    rw [image_image]
    exact EqOn.image_eq (f₂ := id) (fun x hx ↦ C.e.right_inv (ht hx)) |>.trans (image_id _)
  have he' : (G.lifted h C).e '' U = S.fromSurface '' s := by
    exact (image_comp S.fromSurface C.e U).trans (congrArg (fun s ↦ S.fromSurface '' s) he)
  rw [← he',← he]
  constructor
  · apply Patch.area_le C _ hu hs₁ hs₂ (by norm_num)
    exact fun p hp v ↦ (G.lifted_square h C (hi p hp).1 (hi p hp).2 v).2
  apply Patch.area_le _ _ hu hs₂ hs₁ (by norm_num)
  intro p hp v
  have hl := (G.lifted_square h C (hi p hp).1 (hi p hp).2 v).1
  apply hl.trans
  rw [← (G.lifted h C).square (hs₂ hp) v]
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

/-- 任意底面 Borel 子集的面积比较。 -/
theorem body_area (s : Set M) (hm : MeasurableSet s) (hs : s ⊆ S.fromSurface.source) :
    letI := G.metric h
    μHE[2] (S.fromSurface '' s) ≤ ENNReal.ofReal (21/20) * μHE[2] s ∧
      μHE[2] s ≤ ENNReal.ofReal (21/20) * μHE[2] (S.fromSurface '' s) := by
  let _ := G.metric h
  refine compare_on_cover S.fromSurface.injOn (fun _ he ↦ chart_image_measurable _ he) ?_ hm hs
  intro x hx
  obtain ⟨C,hx',_⟩ := Motion.smooth_chart x
  exact ⟨C.e.target ∩ S.fromSurface.source,C.e.open_target.inter S.fromSurface.open_source,
    ⟨hx',hx⟩,fun _ hm' hs' ↦ G.body_chart h C hm' (hs'.trans inter_subset_left)
      (hs'.trans inter_subset_right)⟩

theorem body_total :
    letI := G.metric h
    μHE[2] S.fromSurface.target ≤ ENNReal.ofReal (21/20) * μHE[2] (univ : Set M) := by
  let _ := G.metric h
  rw [← S.fromSurface.image_source_eq_target]
  exact (G.body_area h _ S.fromSurface.open_source.measurableSet Subset.rfl).1.trans
    (mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le)

end Comparison
end BKP.Tube.System
