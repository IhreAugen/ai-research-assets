module

public import BKP.IntersectionRays

/-!
# 距离平方的对角线正则性蕴含多边形局部平直化

在与切空间等距标定的中心坐标中，距离平方的第一个变量导数给出径向坐标图。
最短弧的距离等式通过离散变分变成精确的正比例关系。因而单张图同时把
所有出射最短弧送到射线，再用平面剪切得到曲线的局部双侧模型。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Segments Pair PlaneRays
open scoped Topology


namespace Normal

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : X → E} {V : E → X} {x y : X}

/-- 直接使用原参数。在一条最短弧上固定一个小正时间 s，比较时刻 t 与 s；
一阶作用量关系给出的比例精确等于 t/s。 -/
theorem ray_momentum (h : SmoothSquare D V x) {p : Path x y} (hp : Minimizing p) :
    ∃ m : E →L[ℝ] ℝ, ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t →
      radialMap V (D x) (D (p.extend t)) = t • m := by
  have h₀ : V (D x) = x := h.left.self_of_nhds
  have ht : Tendsto (fun z => (D x,D z)) (𝓝 x) (𝓝 (D x,D x)) :=
    tendsto_const_nhds.prodMk_nhds h.chart.tendsto
  have good : ∀ᶠ z in 𝓝 x, V (D z) = z ∧
      DifferentiableAt ℝ (squareDistance V) (D x,D z) := by
    filter_upwards [h.left,ht.eventually (h.smooth.eventually (by norm_num))] with z hz hd
    exact ⟨hz,hd.differentiableAt (by norm_num)⟩
  have hp' : Tendsto p.extend (𝓝 0) (𝓝 x) := by
    simpa only [p.extend_zero] using (p.continuous_extend.continuousAt (x := 0)).tendsto
  have hg := hp'.eventually good
  obtain ⟨s,⟨⟨hsV,hsD⟩,hs₁⟩,hs₀⟩ :=
    (((hg.and (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and eventually_mem_nhdsWithin).exists
  have hs : 0 < s := hs₀
  refine ⟨s⁻¹ • radialMap V (D x) (D (p.extend s)),?_⟩
  filter_upwards [hg,eventually_lt_nhds hs] with t ht ht' ht₀
  have hsI : s ∈ I := ⟨hs.le,hs₁.le⟩
  have htI : t ∈ I := ⟨ht₀,(ht'.trans hs₁).le⟩
  have hrat : t/s ∈ I := ⟨div_nonneg ht₀ hs.le,(div_le_one hs).mpr ht'.le⟩
  rw [smul_smul,← div_eq_mul_inv]
  apply Radial.momentum_ratio hrat _ _ ht.2 hsD
  · rw [h₀,ht.1,hsV,p.extend_apply htI,p.extend_apply hsI,hp.source,hp.source]
    change dist x y*t = t/s * (dist x y*s)
    field_simp
  rw [h₀,ht.1,hsV,p.extend_apply htI,p.extend_apply hsI,hp,hp.source,
    Subtype.dist_eq,Real.dist_eq]
  change dist x y * |t-s| = (1-t/s)*(dist x y*s)
  rw [abs_of_neg (sub_neg.mpr ht')]
  field_simp
  ring

variable [FiniteDimensional ℝ E]

/-- 将径向映射的导数在中心化为恒等，从逆函数定理取得真实的开局部同胚。
最短弧的线性公式对所有方向共用同一张图。 -/
theorem rayChart (e : OpenPartialHomeomorph X E) (he : x ∈ e.source)
    (h : SmoothSquare e V x) (hl : LocalLower e x) (L : E ≃L[ℝ] P) :
    Nonempty (RayChart x) := by
  have h₀ : V (e x) = x := h.left.self_of_nhds
  obtain ⟨r,hr,hb⟩ := hl 2 one_lt_two
  have hlow : ∀ᶠ z in 𝓝 (e x), dist z (e x) ≤ 2 * dist (V z) (V (e x)) := by
    have hnb : Metric.ball x r ∈ 𝓝 (V (e x)) := by rw [h₀]; exact Metric.ball_mem_nhds x hr
    filter_upwards [h.back.preimage_mem_nhds hnb,h.right] with z hz he'
    have hb' := hb (V z) x hz (by simpa)
    rw [he'] at hb'
    rwa [h₀]
  obtain ⟨W,hW⟩ := adapted_map h.smooth hlow
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R := hW.toOpenPartialHomeomorph (W ∘ radialMap V (e x))
  let N := (e.trans R).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hN (z : X) : N z = L (W (radialMap V (e x) (e z))) := rfl
  refine ⟨N,⟨⟨he,hW.mem_toOpenPartialHomeomorph_source⟩,Set.mem_univ _⟩,?_,?_⟩
  · rw [hN,radialMap,momentum_self,map_zero,map_zero]
  intro y p hp _
  obtain ⟨m,hm⟩ := ray_momentum h hp
  refine ⟨L (W m),?_⟩
  filter_upwards [hm] with t ht ht₀
  rw [hN,ht ht₀,map_smul,map_smul]

end Normal


section Surface

open scoped Bundle ContDiff
open Manifold Bundle

local notation "J₀" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]

/-- 原平面坐标到中心切平面的线性同胚。 -/
def centerEquiv (x : M) : Plane ≃L[ℝ] TangentSpace J₀ x where
  toFun := atCenter x
  invFun := (trivializationAt Plane (fun y : M => TangentSpace J₀ y) x).continuousLinearMapAt ℝ x
  left_inv := center_id x
  right_inv := center_id' x
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (atCenter x).continuous
  continuous_invFun := ((trivializationAt Plane (fun y : M => TangentSpace J₀ y) x).continuousLinearMapAt ℝ x).continuous

def planarEquiv : Plane ≃L[ℝ] P :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]

set_option backward.isDefEq.respectTransparency false in
/-- 对角线附近距离平方的 C² 正则性足以构造每个点的统一径向图。 -/
theorem rayCharts_of_diagonal (h : DiagonalC2 M) (x : M) : Nonempty (RayChart x) := by
  let e := (chartAt Plane x).trans (centerEquiv x).toHomeomorph.toOpenPartialHomeomorph
  have hx : x ∈ e.source := ⟨mem_chart_source Plane x,Set.mem_univ _⟩
  have he : (e : M → TangentSpace J₀ x) = tangentCoordinates x := by
    funext z
    rfl
  obtain ⟨V,hV⟩ := h.in_tangent_chart x
  let L := (centerEquiv x).symm.trans planarEquiv
  apply Normal.rayChart (V := V) e hx _ _ L
  · rwa [he]
  rw [he]
  let _ := continuous_tensor (M := M)
  exact local_lower x

/-- 包含非光滑顶点的简单多边形也局部平直。 -/
theorem flatPolygons_of_diagonal (h : DiagonalC2 M) : GraphResolution.FlatPolygons M :=
  flatPolygons_of_rayCharts (rayCharts_of_diagonal h)

/-- 特别地，简单闭测地线的像在每一点都能化为横轴。没有全局双侧假设。 -/
theorem geodesic_flat (h : DiagonalC2 M) (γ : ClosedGeodesic M) (hγ : Pair.Simple γ) :
    LocallyFlat (Set.range γ.path) :=
  flatPolygons_of_diagonal h ⟨γ.base,γ.path,hγ,GraphResolution.geodesic_polygonal γ⟩

theorem geodesic_flat_of_halves (h : DiagonalC2 M) (γ : ClosedGeodesic M)
    (hh : ∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) :
    LocallyFlat (Set.range γ.path) :=
  geodesic_flat h γ ((simple_of_halves γ hh).mono (fun _ hu => hu.2))

/-- 直接接入正则水平计数，水平分支仍然只要求连续。 -/
theorem evenHits_of_diagonal (h : DiagonalC2 M) {γ : ClosedGeodesic M}
    {f : M → ℝ} {t : ℝ} (D : Ball.LevelCurves f t)
    (hh : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (hf : Continuous f) (hr : Ball.RegularOn (Ball.trace γ f) t (Icc 0 2)) : D.EvenHits γ :=
  (geodesic_flat_of_halves h γ hh).evenHits D hh hf hr

/-- 从图分解到交替型，局部平直化现在已由对角线条件推出。 -/
def pairing_of_diagonal (h : DiagonalC2 M) (r : GraphResolution.GeometricResolution M)
    (hm : GraphResolution.MovePolygons M)
    (hor : ∀ c ∈ GraphResolution.polygons M, c.TwoSided) : Pair.Intersection M :=
  GraphResolution.pairing r (flatPolygons_of_diagonal h) hm hor

end Surface

end BKP.Intersection
