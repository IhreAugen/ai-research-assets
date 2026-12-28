module

public import BKP.IntersectionVolume

/-!
# 可定向曲面的交替交形式

从距离平方的光滑性推出闭测地线按模一延拓仍是光滑浸入。取总长最短的模二基，
每一条都是简单闭测地线。在有管状图时，体积形式使其法向不翻转，
从而消去所有基向量的自交。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Segments Pair Singular Manifold Bundle
open scoped Topology

open scoped Bundle ContDiff

local notation "J₀" => 𝓘(ℝ, Plane)


section SmoothRun
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {D : X → E} {V : E → X} {x : X}

/-- 径向坐标把弧长时间的测地线变为直线。只需在中心使用光滑逆函数定理，
无须预设测地线满足光滑的常微分方程。 -/
theorem regular_run (h : SmoothSquare D V x) (hl : LocalLower D x)
    (hsm : ∀ᶠ z in 𝓝 (D x,D x), ContDiffAt ℝ ∞ (squareDistance V) z)
    {c : ClosedGeodesic X} {s : I} (hs : c.path s = x) :
    ContDiffAt ℝ ∞ (D ∘ run c s 1) 0 ∧
      ∃ v ≠ (0:E), HasDerivAt (D ∘ run c s 1) v 0 := by
  have h₀ : V (D x) = x := h.left.self_of_nhds
  obtain ⟨r,hr,hb⟩ := hl 2 one_lt_two
  have hlow : ∀ᶠ z in 𝓝 (D x), dist z (D x) ≤ 2 * dist (V z) (V (D x)) := by
    have hnb : Metric.ball x r ∈ 𝓝 (V (D x)) := by rw [h₀]; exact Metric.ball_mem_nhds x hr
    filter_upwards [h.back.preimage_mem_nhds hnb,h.right] with z hz he
    have hb' := hb (V z) x hz (by simpa)
    rw [he] at hb'
    rwa [h₀]
  obtain ⟨W,hW⟩ := adapted_map h.smooth hlow
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P : E → E := W ∘ radialMap V (D x)
  let Q := hW.localInverse P (ContinuousLinearEquiv.refl ℝ E) (D x)
  have hP : P (D x) = 0 := by simp [P,radialMap,momentum_self]
  have hQ : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) 0 := by
    rw [← hP]
    exact hW.to_localInverse.hasFDerivAt
  have hps : ∀ᶠ z in 𝓝 (D x), ContDiffAt ℝ ∞ P z := by
    have ht : Tendsto (fun z => (D x,z)) (𝓝 (D x)) (𝓝 (D x,D x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hsm] with z hz
    have hm : ContDiffAt ℝ ∞ (momentum V) (D x,z) :=
      (hz.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
    exact W.contDiff.contDiffAt.comp z (hm.comp z (contDiffAt_const.prodMk contDiffAt_id))
  have hqs : ContDiffAt ℝ ∞ Q 0 := by
    rw [← hP]
    exact (Rounding.inverse_regular hW hps).self_of_nhds.1
  obtain ⟨m,hm⟩ := h.linear_run hs
  let v := W m
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), D (run c s 1 t) = Q (t • v) := by
    filter_upwards [hm,(h.run_tendsto hs).eventually hW.eventually_left_inverse]
      with t ht ht'
    have hp : P (D (run c s 1 t)) = t • v := by
      simp only [P,Function.comp_apply,ht,map_smul,v]
    rw [← hp]
    exact ht'.symm
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hQ' : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) ((0 : ℝ) • v) := by simpa
  have hder := HasFDerivAt.comp_hasDerivAt (l := Q) (l' := ContinuousLinearMap.id ℝ E)
    (f := fun t : ℝ => t • v) 0 hQ' hv
  have hn : v ≠ 0 := by
    intro hn
    have ht := (run_continuous c s 1).continuousAt (x := (0:ℝ)) |>.tendsto
    rw [run_zero,hs] at ht
    obtain ⟨t,⟨h₁,h₂⟩,h₃,h₄⟩ := (((he.and (ht.eventually h.left)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      ((right_speed c s).and eventually_mem_nhdsWithin)).exists
    have hq : Q 0 = D x := by rw [← hP]; exact hW.localInverse_apply_image
    simp only [hn,smul_zero,hq] at h₁
    rw [h₁,h₀] at h₂
    rw [hs,← h₂,dist_self] at h₃
    exact (show 0 < t from h₄).ne h₃
  have hs' : ContDiffAt ℝ ∞ Q ((0:ℝ) • v) := by simpa
  exact ⟨(hs'.comp 0 (show ContDiffAt ℝ ∞ (fun t : ℝ => t • v) 0 by fun_prop)).congr_of_eventuallyEq he,
    v,hn,hder.congr_of_eventuallyEq he⟩

end SmoothRun

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]

set_option backward.isDefEq.respectTransparency false in
/-- 弧长参数在真实流形的任意中心点均是光滑浸入。 -/
theorem geodesic_immersed (c : ClosedGeodesic M) (s : I) :
    Rounding.ImmersedAt (run c s 1) 0 := by
  let x := c.path s
  have h := Diagonal.diagonal_smooth M
  let _ := continuous_tensor (M := M)
  let T := TangentSpace J₀ x
  let L := (trivializationAt Plane (fun x : M => TangentSpace J₀ x) x).continuousLinearMapAt ℝ x
  let f := extChartAt J₀ x
  let V := f.symm ∘ L
  let D := tangentCoordinates x
  have hc (z : M) : L (D z) = f z := center_id x (f z)
  have hl : Tendsto L (𝓝 (D x)) (𝓝 (f x)) := by
    have ht := L.continuous.continuousAt (x := D x) |>.tendsto
    rwa [hc] at ht
  let A : T × T → Plane × Plane := fun z => (L z.1,L z.2)
  have hA : ContDiff ℝ ∞ A :=
    (L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
  have hAt : Tendsto A (𝓝 (D x,D x)) (𝓝 (f x,f x)) := by
    have ht := hA.continuous.continuousAt (x := (D x,D x)) |>.tendsto
    change Tendsto A _ (𝓝 (L (D x),L (D x))) at ht
    rwa [hc] at ht
  have hs : ∀ᶠ z in 𝓝 (D x,D x), ContDiffAt ℝ ∞ (squareDistance V) z := by
    filter_upwards [hAt.eventually (h x)] with z hz
    exact hz.comp _ hA.contDiffAt
  have hV : SmoothSquare D V x := by
    refine ⟨?_,?_,?_,?_,hs.self_of_nhds.of_le (by norm_num)⟩
    · have hf : ContinuousAt f x := continuousAt_extChartAt x
      exact (atCenter x).continuous.continuousAt.comp hf
    · have hv : ContinuousAt f.symm (L (D x)) := by rw [hc]; exact continuousAt_extChartAt_symm x
      exact hv.comp L.continuous.continuousAt
    · filter_upwards [extChartAt_source_mem_nhds («I» := J₀) x] with z hz
      change f.symm (L (D z)) = z
      rw [hc,f.left_inv hz]
    · filter_upwards [hl.eventually (extChartAt_target_mem_nhds («I» := J₀) x)] with z hz
      change atCenter x (f (f.symm (L z))) = z
      rw [f.right_inv hz]
      exact center_id' x z
  obtain ⟨hs',v,hv,hd⟩ := regular_run hV (local_lower x) hs (c := c) (s := s) rfl
  have hL : L v ≠ 0 := by
    intro hh
    have h' : atCenter x (L v) = v := center_id' x v
    rw [hh,map_zero] at h'
    exact hv h'.symm
  have he : extChartAt J₀ x ∘ run c s 1 = L ∘ (D ∘ run c s 1) := by
    funext t
    exact (hc _).symm
  refine ⟨x,?_,?_,L v,hL,?_⟩
  · rw [run_zero]
    exact mem_extChartAt_source x
  · rw [he]
    exact L.contDiff.contDiffAt.comp 0 hs'
  · rw [he]
    exact L.hasFDerivAt.comp_hasDerivAt 0 hd

/-- 去掉弧长换算并任意平移时间，含接缝处的两侧。 -/
theorem geodesic_periodic (c : ClosedGeodesic M) (u : ℝ) :
    Rounding.ImmersedAt (Rounding.run c.path) u := by
  let z := AddCircle.equivIco (1:ℝ) 0 (u : AddCircle (1:ℝ))
  let s : I := ⟨z.val,z.property.1,by simpa using z.property.2.le⟩
  have hs : ((s : ℝ) : AddCircle (1:ℝ)) = (u : AddCircle (1:ℝ)) :=
    AddCircle.coe_equivIco (a := 0) (y := (u : AddCircle (1:ℝ)))
  let a : ℝ → ℝ := fun t => c.len * (t-u)
  have he : Rounding.run c.path = run c s 1 ∘ a := by
    funext t
    simp only [Rounding.run,Function.comp_apply,run,a,one_mul,
      mul_div_cancel_left₀ _ c.len_pos.ne',AddCircle.coe_add,hs,AddCircle.coe_sub,add_sub_cancel]
    rfl
  have hd : Rounding.ImmersedAt (run c s 1) (a u) := by
    rw [show a u = 0 from by simp [a]]
    exact geodesic_immersed c s
  rw [he]
  exact hd.comp (by unfold a; fun_prop)
    (by simpa only [mul_one] using ((hasDerivAt_id' u).sub_const u).const_mul c.len)
    c.len_pos.ne'

/-- 不改变曲线、参数、长度或基点。 -/
def geodesicLoop (c : ClosedGeodesic M) (hc : Pair.Simple c) : Seam.Loop M where
  base := c.base
  path := c.path
  simple := hc
  regular := geodesic_periodic c
  finite := c.rectifiable

/-- 一组真实的简单闭测地线基。 -/
structure GeodesicBasis (X : Type*) [MetricSpace X] where
  n : ℕ
  basis : Module.Basis (Fin n) F₂ (H1 F₂ X)
  loop : Fin n → ClosedGeodesic X
  cls : ∀ i, Pair.Cls (loop i) = basis i
  simple : ∀ i, Pair.Simple (loop i)

omit [IsManifold J₀ ∞ M] [IsContMDiffRiemannianBundle J₀ ∞ Plane
  (fun x : M => TangentSpace J₀ x)] in
theorem geodesic_basis [CompactSpace M] [Nonempty M] : Nonempty (GeodesicBasis M) := by
  obtain ⟨B,c,hc,_,hopt⟩ := surface_shortest_sum (M := M)
  exact ⟨⟨_,B,c,hc,fun i => (simple_of_halves (c i)
    (sum_basis_halves riemannian_intrinsic B c hc hopt i)).mono (fun _ hu => hu.2)⟩⟩

/-- 对有限图版接口，图分解及实管状图兼备时，不再需要另设双侧条件。 -/
def pairing_of_bands [CompactSpace M] [Nonempty M] (ho : SurfaceOrientable M)
    (r : GraphResolution.GeometricResolution M)
    (bands : ∀ c : Seam.Loop M, Nonempty (Tube.Band c)) : Pair.Intersection M := by
  let D := surfaceData (Diagonal.diagonal_C2 M) r
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  let B := Classical.choice (geodesic_basis (M := M))
  refine ⟨D.form,D.nonsingular,D.self_zero_of_basis B.basis B.loop B.cls B.simple ?_,
    D.geodesic_disjoint⟩
  intro c hc
  obtain ⟨T⟩ := bands (geodesicLoop c hc)
  exact AreaForm.band_parity T ho (FlatLoop.ofGeodesic c hc (D.geodesic_flat c hc)).sides

end BKP.Intersection
