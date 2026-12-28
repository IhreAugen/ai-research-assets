module

public import BKP.GeometricConjecture

/-!
# 以 Mathlib 对速度的积分读取长度乘积

不用任何关于曲线族或距离的外部桥接假设。先证明任意子区间上的速度积分，
再把同一族曲线的同调类、参数曲线和曲线长度同时读回。
-/

@[expose] public noncomputable section
namespace BKP.Original
open Manifold Bundle MeasureTheory Set Filter Function unitInterval CovariantDerivative
open CanonicalSurface Simplex.MathlibHomology
open scoped ContDiff Bundle Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 90000
local notation "J" => 𝓘(ℝ, Plane)
local notation "R₁" => 𝓘(ℝ, ℝ)
attribute [local instance] GeodesicODE.cOne

section Curve
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 区间方向反过来时 Mathlib 的长度积分以空集为定义域，两边均为零。 -/
theorem pathELength_run (c : ClosedGeodesic M) (a b : ℝ) :
    pathELength J (Rounding.run c.path) a b =
      c.path.length * ENNReal.ofReal (b - a) := by
  have h (t : ℝ) : ‖mfderiv R₁ J (Rounding.run c.path) t 1‖ₑ = c.path.length := by
    rw [← ofReal_norm,GeodesicODE.speed,ClosedGeodesic.len,ENNReal.ofReal_toReal c.rectifiable]
  simp only [pathELength_eq_lintegral_mfderiv_Icc,h,setLIntegral_const,Real.volume_Icc]

theorem pathELength_period (c : ClosedGeodesic M) (a : ℝ) :
    pathELength J (Rounding.run c.path) a (a + 1) = c.path.length := by
  rw [pathELength_run,add_sub_cancel_left,ENNReal.ofReal_one,mul_one]

/-- 实数速度积分按定向区间约定。 -/
theorem integral_speed (c : ClosedGeodesic M) (a b : ℝ) :
    (∫ t in a..b, ‖mfderiv R₁ J (Rounding.run c.path) t 1‖) =
      (b - a) * c.path.length.toReal := by
  simp only [GeodesicODE.speed,intervalIntegral.integral_const,smul_eq_mul,ClosedGeodesic.len]

end Curve

section Segment
variable {M : Type*} [MetricSpace M]

/-- 任意集合上的相似性逐项传到分割和，再传到它们的上确界。 -/
theorem variation_piece (f : ℝ → M) {D : Set ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) = k * |x-y|) :
    eVariationOn f D = ENNReal.ofReal k * eVariationOn id D := by
  unfold eVariationOn
  rw [ENNReal.mul_iSup]
  apply iSup_congr
  rintro ⟨n,u,_,hu⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [edist_dist,edist_dist,h _ (hu _) _ (hu _),ENNReal.ofReal_mul hk]
  simp only [id_eq,Real.dist_eq]

/-- 可跨过周期接缝，允许走任意多个周期或不足一圈。 -/
theorem variation_run (c : ClosedGeodesic M) (a b : ℝ) :
    eVariationOn (Rounding.run c.path) (Icc a b) =
      c.path.length * ENNReal.ofReal (b - a) := by
  rw [← eVariationOn_id_Icc]
  by_cases hab : a ≤ b
  · choose U hU he using GeodesicODE.local_metric c
    let W (r : ℝ) : Set (Icc a b) := Subtype.val ⁻¹' interior (U r)
    have hW (r : ℝ) : IsOpen (W r) := isOpen_interior.preimage continuous_subtypeVal
    have hcover : univ ⊆ ⋃ r, W r :=
      fun x _ => mem_iUnion.mpr ⟨x.val,mem_interior_iff_mem_nhds.mpr (hU x)⟩
    obtain ⟨t,ht,hm,⟨n,hn⟩,hw⟩ :=
      exists_monotone_Icc_subset_open_cover_Icc hab hW hcover
    let s : ℕ → ℝ := fun i => t i
    have hs : Monotone s := fun _ _ h => hm h
    have H (f : ℝ → M) :
        ∑ i ∈ Finset.range n, eVariationOn f (Icc (s i) (s (i+1))) =
          eVariationOn f (Icc a b) := by
      rw [eVariationOn.sum' f hs,show s 0 = a from ht,show s n = b from hn n le_rfl]
    have D : ∑ i ∈ Finset.range n, eVariationOn id (Icc (s i) (s (i+1))) =
        eVariationOn id (Icc a b) := by
      rw [eVariationOn.sum' id hs,show s 0 = a from ht,show s n = b from hn n le_rfl]
    rw [← H,← D,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨r,hsub⟩ := hw i
    have hS : Icc (s i) (s (i+1)) ⊆ U r := by
      intro x hx
      let y : Icc a b := ⟨x,(t i).property.1.trans hx.1,hx.2.trans (t (i+1)).property.2⟩
      exact interior_subset (show x ∈ interior (U r) from hsub (show y ∈ Icc (t i) (t (i+1)) from hx))
    have hlen : ENNReal.ofReal c.len = c.path.length := ENNReal.ofReal_toReal c.rectifiable
    exact (variation_piece _ c.len_pos.le (fun x hx y hy => he r x (hS hx) y (hS hy))).trans
      (congrArg (· * eVariationOn id (Icc (s i) (s (i+1)))) hlen)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    have hlen : ENNReal.ofReal c.len = c.path.length := ENNReal.ofReal_toReal c.rectifiable
    exact (variation_piece (D := ∅) (Rounding.run c.path) c.len_pos.le (fun _ hx => False.elim hx)).trans
      (congrArg (· * eVariationOn id ∅) hlen)

variable [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem variation_eq_speed (c : ClosedGeodesic M) (a b : ℝ) :
    eVariationOn (Rounding.run c.path) (Icc a b) =
      pathELength J (Rounding.run c.path) a b := by
  rw [variation_run,pathELength_run]

/-- 只用实轴上的曲线、原路径与 Levi-Civita 联络描述测地性。
给出局部速度延拓，并验证任意这样的可微延拓。每一段的分割长度等于速度积分。 -/
def PeriodicGeodesic {x : M} (p : Path x x) (u : ℝ → M) : Prop :=
  Function.Periodic u 1 ∧ (∀ s : I, u s = p s) ∧ ContMDiff R₁ J ∞ u ∧
  0 < pathELength J u 0 1 ∧ pathELength J u 0 1 < ⊤ ∧
  pathELength J u 0 1 = p.length ∧
  (∀ a b, eVariationOn u (Icc a b) = pathELength J u a b) ∧
  (∀ t : ℝ, ‖mfderiv R₁ J u t 1‖ = (pathELength J u 0 1).toReal) ∧
  (∀ a : ℝ, (∫ t in a..a+1, ‖mfderiv R₁ J u t 1‖) = (pathELength J u 0 1).toReal) ∧
  ∀ t : ℝ,
    (∃ X : ∀ z : M, TangentSpace J z,
      ContMDiffAt J (ModelWithCorners.prod J J) ∞ (fun z => (X z : TangentBundle J M)) (u t) ∧
      ∀ᶠ s in 𝓝 t, X (u s) = mfderiv R₁ J u s 1) ∧
    (∀ X : ∀ z : M, TangentSpace J z,
      MDifferentiableAt J (ModelWithCorners.prod J J) (fun z => (X z : TangentBundle J M)) (u t) →
      (∀ᶠ s in 𝓝 t, X (u s) = mfderiv R₁ J u s 1) →
      leviCivitaConnection J M X (u t) (mfderiv R₁ J u t 1) = 0)

theorem periodic_run (c : ClosedGeodesic M) :
    PeriodicGeodesic c.path (Rounding.run c.path) := by
  obtain ⟨hper,hp,hs,_,hv,h⟩ := equation c
  unfold PeriodicGeodesic
  rw [show pathELength J (Rounding.run c.path) 0 1 = c.path.length by
    simpa only [zero_add] using pathELength_period c 0]
  refine ⟨hper,hp,hs,c.positive,lt_top_iff_ne_top.mpr c.rectifiable,rfl,variation_eq_speed c,hv,?_,?_⟩
  · intro a
    rw [integral_speed,add_sub_cancel_left,one_mul]
  · intro t
    obtain ⟨X,hX,hx,_⟩ := h t
    exact ⟨⟨X,hX,hx⟩,fun _ hd he => GeodesicODE.zero_acceleration c t hd he⟩

end Segment

section Readoff
open Intersection Intersection.Geometric
variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

/-- 同一批曲线。自变量中没有度量距离或关于同调的额外见证。
结论直接使用 Mathlib 的速度积分和闭路代表，不出现自定义闭测地线类型。 -/
theorem product_by_speed {b : ℕ} (hr : betti M = b) (hb : 0 < b) :
    letI := metric M
    Statement.AreaFormula M (area M) ∧
    ∃ (x : Fin b → M) (p : ∀ i, Path (x i) (x i)) (u : Fin b → ℝ → M),
      (∀ i, PeriodicGeodesic (p i) (u i) ∧
        pathELength J (u i) 0 1 = partitionLength M (p i)) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) M),
        ∀ i, B i = loop (ZMod 2) (p i)) ∧
      (Orientable M → ∃ B : Module.Basis (Fin b) ℤ (H ℤ M),
        ∀ i, B i = loop ℤ (p i)) ∧
      let P := ∏ i, (pathELength J (u i) 0 1).toReal
      P = (∏ i, ∫ t in (0:ℝ)..1, ‖mfderiv R₁ J (u i) t 1‖) ∧
      P ^ ((b:ℝ)⁻¹) ≤ 64 * L b * Real.sqrt (area M / b) ∧
      P ≤ (64 * L b)^b * (area M / b)^((b:ℝ)/2) ∧
      (2 ≤ b → P ≤ (185 * Real.log b)^b * (area M / b)^((b:ℝ)/2)) := by
  let _ := metric M
  let _ := metric_is M
  obtain ⟨hA,c,hc,hF,hZ,h⟩ := geometric_product M hr hb
  have he (i : Fin b) : pathELength J (Rounding.run (c i).path) 0 1 = (c i).path.length := by
    simpa only [zero_add] using pathELength_period (c i) 0
  refine ⟨hA,fun i => (c i).base,fun i => (c i).path,fun i => Rounding.run (c i).path,
    fun i => ⟨periodic_run _,(he i).trans (hc i).2.2.2⟩,hF,hZ,?_,?_⟩
  · simp only [he,integral_speed,sub_zero,one_mul]
  · simpa only [he] using h

/-- 直接以几何亏格和两条周期曲线的速度积分表述猜想 3.9。 -/
theorem pair_by_speed (ho : Orientable M) {g : ℕ} (hg : 0 < g)
    (hr : IsGreatest (Genus.circleCounts M) g) :
    letI := metric M
    letI := metric_is M
    Nonempty (SignedVolume M) ∧
    ∀ V : SignedVolume M, (∃! B, Counts V B) ∧
    ∃ (x y : M) (p : Path x x) (q : Path y y) (u v : ℝ → M) (s t : I),
      PeriodicGeodesic p u ∧ PeriodicGeodesic q v ∧
      InjOn p (Ico 0 1) ∧ InjOn q (Ico 0 1) ∧
      p s = q t ∧ range p ∩ range q = {p s} ∧
      Transverse V p q ∧ 0 < determinant V p q s t ∧
      (∀ B, Counts V B → B (loop ℤ p) (loop ℤ q) = 1) ∧
      (pathELength J u 0 1).toReal * (pathELength J v 0 1).toReal ≤
        (131 * Real.log (2*(g:ℝ)))^2 * (area M / g) := by
  let _ := metric M
  let _ := metric_is M
  obtain ⟨hv,H⟩ := geometric_pair M ho g hg hr
  refine ⟨hv,?_⟩
  intro V
  obtain ⟨hb,c,d,s,t,_,_,hc,hd,he,hi,ht,hp,hz,hl⟩ := H V
  refine ⟨hb,c.base,d.base,c.path,d.path,Rounding.run c.path,Rounding.run d.path,s,t,
    periodic_run c,periodic_run d,hc,hd,he,hi,ht,hp,hz,?_⟩
  simpa only [pathELength_run,sub_zero,ENNReal.ofReal_one,mul_one] using hl

end Readoff

end BKP.Original
