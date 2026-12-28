module

public import BKP.SignedGeometric
public import BKP.GenusRankBridge
public import BKP.Original

/-!
# 从割圈数到原猜想 3.9，直接读出正交点的局部定向

把单交定理中的单位速坐标微分，换回一周期参数的真实速度。
以原曲面上的光滑嵌入圆及连通补集定义亏格，避免额外假定同调的秩。
-/

@[expose] public noncomputable section
namespace BKP.Original
open Set Filter Function Manifold Bundle unitInterval Intersection
open Intersection.Geometric Simplex.MathlibHomology CanonicalSurface
open scoped ContDiff Bundle Topology
local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 960000
attribute [local instance] GeodesicODE.cOne

section Tangent
variable {M : Type} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

omit [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    [IsRiemannianManifold J M] in
/-- 对中心切空间坐标求导，得到原曲线的一周期速度。 -/
theorem at_center {u : ℝ → M} {s : ℝ} {x : M} (h : u s = x)
    (hd : MDifferentiableAt L₁ J u s) :
    HasDerivAt (Pair.tangentCoordinates x ∘ u)
      (show TangentSpace J x from (mfderiv L₁ J u s 1 : Plane)) s := by
  subst x
  have hmem : u s ∈ (chartAt Plane (u s)).source := mem_chart_source _ _
  have hC := mdifferentiableAt_extChartAt («I» := J) hmem
  have ht := (mdifferentiableAt_iff_differentiableAt.mp (hC.comp s hd)).hasDerivAt
  have hE := VelocityField.coords (u s) hmem hd
  have hv := (Pair.atCenter (u s)).hasFDerivAt.comp_hasDerivAt s ht
  rw [deriv,← hE] at hv
  let e := trivializationAt Plane (TangentSpace J) (u s)
  have hx : u s ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  unfold Pair.atCenter at hv
  rw [e.symmL_continuousLinearMapAt hx] at hv
  exact hv

/-- 调整弧长参数时的正比例常数。 -/
theorem velocity_unit (c : ClosedGeodesic M) {s : I} {x : M} (hs : c.path s = x)
    {v : TangentSpace J x}
    (hv : HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0) :
    velocity c.path s = ((c.len • v : TangentSpace J x) : Plane) := by
  have hh : Rounding.run c.path s = x := (Rounding.run_eq _ _).trans hs
  have h := at_center hh ((GeodesicODE.smooth c s).mdifferentiableAt (by simp))
  let f : ℝ → ℝ := fun t => (s:ℝ) + 1*t/c.len
  have hd : HasDerivAt f (1 / c.len) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).const_mul (1:ℝ)).div_const c.len).const_add (s:ℝ)
  have hf : f 0 = (s:ℝ) := by simp [f]
  have hh' := h.scomp_of_eq 0 hd hf.symm
  have he := hv.unique hh'
  change (velocity c.path s : TangentSpace J x) = c.len • v
  rw [he,smul_smul,mul_one_div,div_self c.len_pos.ne',one_smul]
  rfl

/-- 在单位速坐标下看到的横截，等价地由参数曲线的有向面积非零检测。 -/
theorem determinant_of_units (V : SignedVolume M) (c d : ClosedGeodesic M)
    {s t : I} {x : M} (hs : c.path s = x) (ht : d.path t = x)
    {v w : TangentSpace J x}
    (hv : HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0)
    (hw : HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run d t 1) w 0)
    (hi : LinearIndependent ℝ ![v,w]) :
    determinant V c.path d.path s t ≠ 0 := by
  rw [determinant_ne_iff,velocity_unit c hs hv,velocity_unit d ht hw]
  let a : Fin 2 → ℝˣ := ![Units.mk0 c.len c.len_pos.ne',Units.mk0 d.len d.len_pos.ne']
  have e : a • ![v,w] = ![c.len • v,d.len • w] := by
    ext i
    fin_cases i <;> rfl
  have h := hi.units_smul a
  rw [e] at h
  exact h

/-- 组合单交、真实有向交数、单位切方向和正局部行列式。 -/
theorem positive_meeting [CompactSpace M] [Nonempty M]
    (V : SignedVolume M) (c d : ClosedGeodesic M)
    (hc : Pair.Simple c) (hd : Pair.Simple d)
    {s t : I} {x : M} (hx : range c.path ∩ range d.path = {x})
    (hs : c.path s = x) (ht : d.path t = x)
    {v w : TangentSpace J x}
    (hv : HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0)
    (hw : HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run d t 1) w 0)
    (hi : LinearIndependent ℝ ![v,w])
    (h : V.form (Singular.loopClass ℤ c.path) (Singular.loopClass ℤ d.path) = 1) :
    Transverse V c.path d.path ∧ 0 < determinant V c.path d.path s t := by
  have hn := determinant_of_units V c d hs ht hv hw hi
  have he := hs.trans ht.symm
  have hu : Seam.carrier (geodesicLoop c hc) ∩ Seam.carrier (geodesicLoop d hd) =
      {c.path s} := hx.trans (congrArg (fun z => ({z} : Set M)) hs.symm)
  have hsig := unique_sign V (geodesicLoop c hc) (geodesicLoop d hd) he hu hn
  change V.form (Singular.loopClass ℤ c.path) (Singular.loopClass ℤ d.path) =
    Ribbon.sgn (determinant V c.path d.path s t) at hsig
  refine ⟨transverse_unique V (geodesicLoop c hc) (geodesicLoop d hd) he hu hn,?_⟩
  by_contra hle
  rw [h,Ribbon.sgn,ite_eq_right hle] at hsig
  norm_num at hsig

end Tangent

section Crossing
variable {M : Type} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [ConnectedSpace M]

open scoped Classical

/-- 以光滑简单横截圈的符号和定义的双线性形式，系数为整数。 -/
def Counts (V : SignedVolume M) (B : LinearMap.BilinForm ℤ (H ℤ M)) : Prop :=
  ∀ (c d : Seam.Loop M) (h : Transverse V c.path d.path),
    B (loop ℤ c.path) (loop ℤ d.path) =
      ∑ z ∈ (points_finite V c d h).toFinset, signAt V c d z

theorem counts_iff (V : SignedVolume M) (B : LinearMap.BilinForm ℤ (H ℤ M)) :
    Counts V B ↔ B = intersection V := by
  constructor
  · intro h
    let e := Simplex.mathlibEquiv ℤ M
    let W := B.comp e.toLinearMap e.toLinearMap
    have hw : CountsCrossings V W := by
      intro c d ht
      change B (Simplex.mathlibEquiv ℤ M (Singular.loopClass ℤ c.path))
        (Simplex.mathlibEquiv ℤ M (Singular.loopClass ℤ d.path)) = _
      rw [Simplex.mathlibEquiv_loop,Simplex.mathlibEquiv_loop]
      exact h c d ht
    have he := (characterization V W).mp hw
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change B u v = V.form (e.symm u) (e.symm v)
    rw [← he]
    change B u v = B (e (e.symm u)) (e (e.symm v))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · rintro rfl c d ht
    rw [intersection_loops]
    exact form_points V c d ht

theorem usual_intersection (V : SignedVolume M) : ∃! B, Counts V B :=
  ⟨intersection V,(counts_iff V _).mpr rfl,fun B h => (counts_iff V B).mp h⟩

end Crossing


/-- 猜想 3.9 的几何版本。假设中完全不出现 Betti 数或“存在交形式”。
    结论中的 B 由有向交点符号和唯一确定。 -/
def GeometricPair (C : ℝ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)],
    Orientable M → ∀ g : ℕ, 0 < g → IsGreatest (Genus.circleCounts M) g →
    letI := metric M
    letI := metric_is M
    Nonempty (SignedVolume M) ∧
    ∀ V : SignedVolume M, (∃! B, Counts V B) ∧
    ∃ (c d : ClosedGeodesic M) (s t : I),
      Equation c ∧ Equation d ∧ Pair.Simple c ∧ Pair.Simple d ∧
      c.path s = d.path t ∧ range c.path ∩ range d.path = {c.path s} ∧
      Transverse V c.path d.path ∧ 0 < determinant V c.path d.path s t ∧
      (∀ B, Counts V B → B (loop ℤ c.path) (loop ℤ d.path) = 1) ∧
      c.path.length.toReal * d.path.length.toReal ≤
        (C * Real.log (2*(g:ℝ)))^2 * (area M / g)

theorem geometric_pair : GeometricPair 131 := by
  intro M _ _ _ _ _ _ _ _ ho g hg hg'
  have hr := (Genus.betti_iff ho g).mpr hg'
  let _ := metric M
  let _ := metric_is M
  refine ⟨⟨SignedVolume.choose ((orientable_iff M).mp ho)⟩,?_⟩
  intro V
  obtain ⟨c,d,x,s,t,v,w,hc,hd,hx,hs,ht,hv,hw,_,_,hi,_,hz,_,hl⟩ :=
    bkp_unit_pair V hg ((betti_eq M).symm.trans hr)
  obtain ⟨htr,hpos⟩ := positive_meeting V c d hc hd hx hs ht hv hw hi hz
  refine ⟨usual_intersection V,c,d,s,t,equation c,equation d,hc,hd,hs.trans ht.symm,
    ?_,htr,hpos,?_,hl⟩
  · rw [hs,hx]
  · intro B hB
    rw [(counts_iff V B).mp hB,intersection_loops]
    exact hz

theorem geometric_3_9 : ∃ C : ℝ, 0 < C ∧ GeometricPair C :=
  ⟨131,by norm_num,geometric_pair⟩


/-- 展开稿定理 1 的整合版本。所有断言使用同一族闭测地线，
并将每个长度还原为该闭路上按参数累积的长度。 -/
theorem geometric_product (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
    {b : ℕ} (hr : betti M = b) (hb : 0 < b) :
    letI := metric M
    Statement.AreaFormula M (area M) ∧
    ∃ γ : Fin b → ClosedGeodesic M,
      (∀ i, Equation (γ i) ∧ 0 < (γ i).path.length ∧ (γ i).path.length < ⊤ ∧
        (γ i).path.length = partitionLength M (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) M),
        ∀ i, B i = loop (ZMod 2) (γ i).path) ∧
      (Orientable M → ∃ B : Module.Basis (Fin b) ℤ (H ℤ M),
        ∀ i, B i = loop ℤ (γ i).path) ∧
      let P := ∏ i, (γ i).path.length.toReal
      P ^ ((b:ℝ)⁻¹) ≤ 64 * L b * Real.sqrt (area M / b) ∧
      P ≤ (64 * L b)^b * (area M / b)^((b:ℝ)/2) ∧
      (2 ≤ b → P ≤ (185 * Real.log b)^b * (area M / b)^((b:ℝ)/2)) := by
  let _ := metric M
  let _ := metric_is M
  obtain ⟨γ,hF,hZ,hℓ⟩ := length_product M ((betti_eq M).symm.trans hr) hb
  refine ⟨Statement.area_formula M,γ,?_,move_basis hF,fun ho => move_basis (hZ ho),?_,hℓ,?_⟩
  · intro i
    exact ⟨equation _,(γ i).positive,lt_top_iff_ne_top.mpr (γ i).rectifiable,
      length_check M (γ i).path⟩
  · have hP : 0 ≤ ∏ i, (γ i).len := Finset.prod_nonneg (fun i _ => (γ i).len_pos.le)
    have hA : 0 ≤ surfaceArea M / b := div_nonneg surfaceArea_pos.le (by positivity)
    apply le_of_pow_le_pow_left₀ hb.ne' (mul_nonneg (mul_nonneg (by norm_num) (L_pos hb).le)
      (Real.sqrt_nonneg _))
    change ((∏ i, (γ i).len) ^ ((b:ℝ)⁻¹)) ^ b ≤ (64 * L b * Real.sqrt (surfaceArea M / b)) ^ b
    rw [Real.rpow_inv_natCast_pow hP hb.ne',mul_pow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast hA]
    rwa [one_div,inv_mul_eq_div]
  · intro h2
    refine hℓ.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
      (div_nonneg (surfaceArea_pos (M := M)).le (by positivity)) _))
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (L_pos hb).le) (log_conversion h2).le _

end BKP.Original
