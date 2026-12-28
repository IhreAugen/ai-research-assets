import BKP.PeriodLength

/-!
# 按原文逐项核对乘积、相交和几何定义

不导入项目总入口和审计脚本。直接写出环境、闭路、基和乘积。
在本目录执行 lake env lean Verify.lean。
-/

open BKP BKP.Singular Manifold Bundle MeasureTheory Set unitInterval
open scoped ContDiff Bundle ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

example {b : ℕ} (rank : Module.finrank (ZMod 2) (H1 (ZMod 2) X) = b)
    (hb : 2 ≤ b) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    ∃ (x : Fin b → X) (γ : ∀ i, Path (x i) (x i)),
      (∀ i, 0 < (γ i).length ∧ (γ i).length < ⊤ ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I,
          let u := min |(s : ℝ) - t| (1 - |(s : ℝ) - t|)
          u < δ → dist (γ i s) (γ i t) = (γ i).length.toReal * u) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i)) ∧
      (∏ i, (γ i).length.toReal) ≤ (185 * Real.log b) ^ b *
        ((Real.pi / 4) * (μH[2] (univ : Set X)).toReal / b) ^ ((b : ℝ) / 2) := by
  obtain ⟨c,hc,hℓ⟩ := bkp_product (X := X) rank hb
  exact ⟨fun i => (c i).base,fun i => (c i).path,
    fun i => ⟨(c i).positive,lt_top_iff_ne_top.mpr (c i).rectifiable,(c i).localMin⟩,hc,hℓ⟩

example (ho : SurfaceOrientable X) {g : ℕ} (hg : 0 < g)
    (hr : Module.finrank (ZMod 2) (H1 (ZMod 2) X) = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧
      Intersection.surfaceForm X (loopClass F₂ c.path) (loopClass F₂ d.path) = 1 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) := by
  obtain ⟨c,d,x,_,_,_,_,hc,hd,hj,hx,_,_,_,_,_,_,_,hl,_⟩ := bkp_pair ho hg hr
  exact ⟨c,d,x,hc,hd,hx,hj,hl⟩

#print axioms BKP.surface_mod_two
#print axioms BKP.bkp_product
#print axioms BKP.bkp_pair

/- 对可定向曲面，先选闭测地线，再分别检验两种基，最后对同一批闭路计长。 -/
example (ho : SurfaceOrientable X) {b : ℕ}
    (rank : Module.finrank (ZMod 2) (H1 (ZMod 2) X) = b) (hb : 0 < b) :
    ∃ γ : Fin b → ClosedGeodesic X,
      (∃ B : Module.Basis (Fin b) ℤ (H1 ℤ X), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) X),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).path.length.toReal) ≤ (64 * L b)^b *
        (surfaceArea X / b)^((b:ℝ)/2) :=
  product_integral ho rank hb

example (V : Intersection.SignedVolume X) {g : ℕ} (hg : 0 < g)
    (hr : modTwoRank X = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X), Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea X / g) :=
  bkp_signed_pair V hg (by unfold surfaceGenus; omega)

#print axioms BKP.surface_integer
#print axioms BKP.surface_full
#print axioms BKP.product_integral
#print axioms BKP.bkp_signed_pair


/- 另写出不预设距离的版本。H 使用 Mathlib 的范畴论奇异同调函子。
   先选几何对象，再选择基。保留任意分块的面积积分等式和周期接缝。 -/
section ClassicalSurface
open BKP.CanonicalSurface BKP.Simplex.MathlibHomology BKP.Coarea BKP.Density
open AlgebraicTopology CategoryTheory
local notation "J" => 𝓘(ℝ, Plane)
variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

example {b : ℕ} (hb : 2 ≤ b)
    (hr : Module.finrank (ZMod 2) ↥(((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) = b) :
    letI := metric M
    ∃ (A : ℝ) (x : Fin b → M) (p : ∀ i, Path (x i) (x i)), 0 < A ∧
      (∃ (n : ℕ) (C : Fin n → Patch M) (u : Fin n → Set Point), Cells C u) ∧
      (∀ (n : ℕ) (C : Fin n → Patch M) (u : Fin n → Set Point), Cells C u →
        (∀ i, IntegrableOn (jacobian (C i)) (u i) plane) ∧
        A = ∑ i, ∫ z in u i, Real.sqrt (Matrix.gram ℝ (columns (C i) z)).det ∂plane) ∧
      (∀ i, 0 < (p i).length ∧ (p i).length < ⊤ ∧
        (∀ t, Rounding.ImmersedAt (Rounding.run (p i)) t) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I,
          let u := min |(s:ℝ) - t| (1 - |(s:ℝ) - t|)
          u < δ → dist (p i s) (p i t) = (p i).length.toReal * u) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) M),
        ∀ i, B i = Simplex.MathlibHomology.loop (ZMod 2) (p i)) ∧
      (Orientable M → ∃ B : Module.Basis (Fin b) ℤ (H ℤ M),
        ∀ i, B i = Simplex.MathlibHomology.loop ℤ (p i)) ∧
      (∏ i, (p i).length.toReal) ≤ (185 * Real.log b)^b * (A / b)^((b:ℝ)/2) := by
  let _ := metric M
  obtain ⟨A,x,p,⟨ha,⟨n,C,s,_,hs⟩,hi⟩,hp,hF,hZ,_,hl⟩ := Statement.product M hr (by omega)
  refine ⟨A,x,p,ha,⟨n,C,s,hs⟩,hi,?_,hF,hZ,?_⟩
  · intro i
    rw [length_check]
    exact hp i
  · simp only [length_check]
    exact hl hb

end ClassicalSurface

/- 直接读出同一对曲线的唯一交点、两个单位切向量、横截性和整数交数。 -/
example (V : Intersection.SignedVolume X) {g : ℕ} (hg : 0 < g) (hr : modTwoRank X = 2*g) :
    ∃ (c d : ClosedGeodesic X) (x : X) (s t : I)
      (v w : TangentSpace 𝓘(ℝ, Plane) x),
      Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧ c.path s = x ∧ d.path t = x ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run c s 1) v 0 ∧
      HasDerivAt (Pair.tangentCoordinates x ∘ Pair.run d t 1) w 0 ∧
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ LinearIndependent ℝ ![v,w] ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) = 1 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g:ℝ)))^2 * (surfaceArea X / g) := by
  obtain ⟨c,d,x,s,t,v,w,hc,hd,hx,hs,ht,hv,hw,nv,nw,hi,_,hz,_,hl⟩ :=
    bkp_unit_pair V hg hr
  exact ⟨c,d,x,s,t,v,w,hc,hd,hx,hs,ht,hv,hw,nv,nw,hi,hz,hl⟩

#print axioms BKP.Simplex.mathlibNatIso
#print axioms BKP.Statement.product
#print axioms BKP.Statement.pair
#print axioms BKP.bkp_unit_pair

/- 从原猜想的量词进入，直接取存在常数或其否定。 -/
example : (∃ C : ℝ, 0 < C ∧
    Original.LengthProduct (fun b => 2 ≤ b) (fun b => Real.log b) C) :=
  ⟨185,by norm_num,Original.log_bound⟩

example : ¬ ∃ C : ℝ, 0 < C ∧
    Original.LengthProduct (fun _ => True) (fun b => Real.log b) C :=
  Original.printed_false

example : ∃ C : ℝ, 0 < C ∧ Original.IntersectingPair C := Original.conjecture_3_9

#print axioms BKP.Original.all_ranks
#print axioms BKP.Original.exact_range
#print axioms BKP.Original.conjecture_3_9
#print axioms BKP.ExampleProjective.not_log_product
#print axioms BKP.GeodesicODE.geodesic_equation

/- 用几何定义指定亏格，按通常有向交数解读同一对闭测地线。 -/
section Geometric
open BKP.CanonicalSurface BKP.Simplex.MathlibHomology BKP.Intersection.Geometric
variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]

example (ho : Orientable M) (g : ℕ) :
    Module.finrank (ZMod 2) (H (ZMod 2) M) = 2*g ↔
    IsGreatest {n : ℕ | ∃ f : Fin n → AddCircle (1:ℝ) → M,
        (∀ i, Genus.SmoothEmbedding (f i)) ∧
        Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) ∧
        IsConnected (⋃ i, range (f i))ᶜ} g :=
  Genus.betti_iff ho g

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]

example (ho : Orientable M) {g : ℕ} (hg : 0 < g)
    (h : IsGreatest (Genus.circleCounts M) g) :
    letI := metric M
    letI := metric_is M
    ∀ V : Intersection.SignedVolume M, ∃ (c d : ClosedGeodesic M) (s t : I),
      Original.Equation c ∧ Original.Equation d ∧ Pair.Simple c ∧ Pair.Simple d ∧
      c.path s = d.path t ∧ range c.path ∩ range d.path = {c.path s} ∧
      Transverse V c.path d.path ∧ 0 < determinant V c.path d.path s t ∧
      intersection V (loop ℤ c.path) (loop ℤ d.path) = 1 ∧
      c.path.length.toReal * d.path.length.toReal ≤
        (131 * Real.log (2*(g:ℝ)))^2 * (area M / g) := by
  let _ := metric M
  let _ := metric_is M
  intro V
  obtain ⟨_,c,d,s,t,ec,ed,hc,hd,he,hx,ht,hp,hs,hl⟩ :=
    (Original.geometric_pair M ho g hg h).2 V
  exact ⟨c,d,s,t,ec,ed,hc,hd,he,hx,ht,hp,hs _ ((Original.counts_iff V _).mpr rfl),hl⟩
/- 不使用项目的闭测地线类型，显式核对乘积中的每个因子。
对区间 [0,1] 使用实值积分。这里没有传入距离、面积或速度积分的正性。 -/
example {b : ℕ} (hr : betti M = b) (hb : 2 ≤ b) :
    letI := metric M
    ∃ (x : Fin b → M) (p : ∀ i, Path (x i) (x i)) (u : Fin b → ℝ → M),
      (∀ i, Original.PeriodicGeodesic (p i) (u i) ∧
        pathELength 𝓘(ℝ, Plane) (u i) 0 1 = partitionLength M (p i)) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) M),
        ∀ i, B i = loop (ZMod 2) (p i)) ∧
      (Orientable M → ∃ B : Module.Basis (Fin b) ℤ (H ℤ M),
        ∀ i, B i = loop ℤ (p i)) ∧
      (∏ i, ∫ t in (0:ℝ)..1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (u i) t 1‖) ≤
        (185 * Real.log b)^b * (area M / b)^((b:ℝ)/2) := by
  let _ := metric M
  obtain ⟨_,x,p,u,hp,hF,hZ,he,_,_,hl⟩ := Original.product_by_speed M hr (by omega)
  refine ⟨x,p,u,hp,hF,hZ,?_⟩
  rw [← he]
  exact hl hb
end Geometric

#print axioms BKP.Genus.betti_iff
#print axioms BKP.Original.usual_intersection
#print axioms BKP.Original.geometric_3_9
#print axioms BKP.Original.geometric_product

#print axioms BKP.Original.product_by_speed
#print axioms BKP.Original.pair_by_speed
