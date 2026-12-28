module

public import BKP.SurfaceBounds

/-!
# 仅从拓扑、光滑图册与黎曼张量得到闭测地线长度乘积

本文件的输入中没有距离。紧 Hausdorff 空间为 T₃，因而可把黎曼路径长度的下确界
用作扩展距离，且保持原拓扑。连通性使所有距离有限。第二次构造也按定义保留拓扑，
所以原空间的紧性、连通性、图册和奇异同调均无须搬运。所得度量只在结论中局部启用。
-/

@[expose] public noncomputable section

namespace BKP.CanonicalSurface

open Set MeasureTheory Manifold Bundle Singular
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)


section Distance

variable (M : Type*) [t : TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [smooth : IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- 光滑张量连续。这一层只使用流形拓扑。 -/
theorem tensor_continuous :
    IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J x) := by
  obtain ⟨g,hg,he⟩ := smooth.exists_contMDiff
  exact ⟨g,hg.continuous,he⟩

/-- 连通空间不可能含有彼此相距无穷的两点。这里先使用扩展距离，
无需先选定另一种度量，也不必额外要求道路连通性。 -/
theorem finite_distance (x y : M) : riemannianEDist J x y ≠ ⊤ := by
  let _ := tensor_continuous M
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric J M
  exact isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y)

/-- 从光滑张量规定的路径积分构造通常的实值距离。 -/
abbrev metric : MetricSpace M :=
  letI := tensor_continuous M
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric J M
  EMetricSpace.toMetricSpace (finite_distance M)

/-- 新度量携带的拓扑与初始拓扑按定义相同。 -/
theorem topology_eq :
    (metric M).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t := rfl

theorem edist_eq (x y : M) :
    letI := metric M
    edist x y = riemannianEDist J x y := rfl

theorem dist_eq (x y : M) :
    letI := metric M
    dist x y = (riemannianEDist J x y).toReal := rfl

/-- 与给定张量相容由定义得到。 -/
theorem metric_is :
    letI := metric M
    IsRiemannianManifold J M := by
  let _ := metric M
  exact ⟨fun _ _ => rfl⟩

end Distance

/-- 采用处处非零的连续二形式刻画可定向性，定义中只有原拓扑和光滑结构。 -/
def Orientable (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] : Prop :=
  ∃ vol : ∀ x : M, TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ x, vol x ≠ 0) ∧
    Continuous (fun x => TotalSpace.mk' (Plane [⋀^Fin 2]→L[ℝ] ℝ)
      (E := fun y : M => TangentSpace J y [⋀^Fin 2]→L[ℝ] Bundle.Trivial M ℝ y)
      x (vol x))

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

theorem orientable_iff :
    letI := metric M
    Orientable M ↔ SurfaceOrientable M := Iff.rfl

/-- 面积使用原拓扑的 Borel σ 代数和上述路径距离的二维 Hausdorff 测度。
取实数前排除无穷大，故不会把无穷面积误读成零。 -/
theorem area_check :
    letI := metric M
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    0 < μH[2] (univ : Set M) ∧ μH[2] (univ : Set M) < ⊤ ∧
      surfaceArea M = Real.pi / 4 * (μH[2] (univ : Set M)).toReal := by
  let _ := metric M
  let _ := metric_is M
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact ⟨open_area_pos isOpen_univ Set.univ_nonempty,finite_area,rfl⟩

/-- 主结论。M 从始至终是原空间，b 是其模二第一 Betti 数。
闭测地线使用黎曼路径距离的局部极小性质，包含跨过周期接缝的短弧。
在可定向情形，整数基与模二基使用同一组闭测地线。 -/
theorem length_product {b : ℕ} (hr : modTwoRank M = b) (hb : 0 < b) :
    letI := metric M
    ∃ γ : Fin b → ClosedGeodesic M,
      (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ M), ∀ i, B i = loopClass F₂ (γ i).path) ∧
      (Orientable M →
        ∃ B : Module.Basis (Fin b) ℤ (H1 ℤ M), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (64 * L b)^b * (surfaceArea M / b)^((b : ℝ)/2) := by
  let _ := metric M
  let _ := metric_is M
  by_cases ho : Orientable M
  · obtain ⟨γ,hZ,hF,hℓ⟩ := product_integral ((orientable_iff M).mp ho) hr hb
    exact ⟨γ,hF,fun _ => hZ,hℓ⟩
  · obtain ⟨γ,hF,hℓ⟩ := product_mod_two hr hb
    exact ⟨γ,hF,fun h => (ho h).elim,hℓ⟩

/-- 猜想 1.6、3.2 的自然对数界。正秩的上一个结论在 b = 1 也有效，
但自然对数版本必须排除这个情形，因为 ln 1 = 0。
这里即使在可定向情形也不另选一组曲线。 -/
theorem log_product (hb : 2 ≤ modTwoRank M) :
    letI := metric M
    let b := modTwoRank M
    ∃ γ : Fin b → ClosedGeodesic M,
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H1 (ZMod 2) M),
        ∀ i, B i = loopClass (ZMod 2) (γ i).path) ∧
      (Orientable M →
        ∃ B : Module.Basis (Fin b) ℤ (H1 ℤ M), ∀ i, B i = loopClass ℤ (γ i).path) ∧
      (∏ i, (γ i).len) ≤ (185 * Real.log b)^b * (surfaceArea M / b)^((b : ℝ)/2) := by
  let _ := metric M
  let _ := metric_is M
  have hp : 0 < modTwoRank M := by omega
  obtain ⟨γ,hF,hZ,hℓ⟩ := length_product M rfl hp
  refine ⟨γ,hF,hZ,hℓ.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (L_pos hp).le) (log_conversion hb).le _
  exact Real.rpow_nonneg (div_nonneg surfaceArea_pos.le (by positivity)) _

/-- 可定向时 g 为模二第一 Betti 数的一半。 -/
theorem genus_check (ho : Orientable M) : modTwoRank M = 2 * surfaceGenus M := by
  let _ := metric M
  let _ := metric_is M
  exact twice_genus ((orientable_iff M).mp ho)

/-- 猜想 3.9。原拓扑上的可定向性已足够。用一组单交点闭测地线，
并记录按选定的定向计算的整数交数非零。 -/
theorem signed_pair (ho : Orientable M) {g : ℕ} (hg : 0 < g)
    (hr : surfaceGenus M = g) :
    letI := metric M
    letI := metric_is M
    let V := Intersection.SignedVolume.choose ((orientable_iff M).mp ho)
    ∃ (c d : ClosedGeodesic M) (x : M), Pair.Simple c ∧ Pair.Simple d ∧
      Set.range c.path ∩ Set.range d.path = {x} ∧
      V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 ∧
      c.len * d.len ≤ (131 * Real.log (2*(g : ℝ)))^2 * (surfaceArea M / g) := by
  let _ := metric M
  let _ := metric_is M
  exact bkp_signed_pair (Intersection.SignedVolume.choose ((orientable_iff M).mp ho)) hg hr

open unitInterval

/-- 对任意连续路径直接取有限顺序分割的长度和上确界。
分割可在任意两点间取，补上 0、1 不会使长度和变小。 -/
def partitionLength {x y : M} (p : Path x y) : ℝ≥0∞ :=
  ⨆ z : ℕ × {u : ℕ → I // Monotone u},
    ∑ i ∈ Finset.range z.1, riemannianEDist J (p (z.2.val (i+1))) (p (z.2.val i))

theorem length_check {x y : M} (p : Path x y) :
    letI := metric M
    p.length = partitionLength M p := by
  let _ := metric M
  rw [Path.length_eq_eVariationOn,eVariationOn,partitionLength]
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n,u,hu,_⟩
    exact le_iSup_of_le (⟨n,u,hu⟩ : ℕ × {u : ℕ → I // Monotone u}) le_rfl
  · refine iSup_le ?_
    rintro ⟨n,u,hu⟩
    exact le_iSup_of_le (⟨n,u,hu,fun _ => mem_univ _⟩ :
      ℕ × {u : ℕ → I // Monotone u ∧ ∀ i, u i ∈ univ}) le_rfl

/-- 由张量产生的路径距离定义的 π/4 归一化二维 Hausdorff 测度。 -/
def area :=
  letI := metric M
  surfaceArea M

/-- 完全展开闭测地线族的版本。输入和结论都只涉及原图册、张量、原空间上的
连续闭路和同调类。第三个条件明确包含跨过参数 0 的局部距离极小性。 -/
theorem path_product {b : ℕ} (hr : modTwoRank M = b) (hb : 0 < b) :
    ∃ (x : Fin b → M) (p : ∀ i, Path (x i) (x i)),
      (∀ i, 0 < partitionLength M (p i)) ∧
      (∀ i, partitionLength M (p i) < ⊤) ∧
      (∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, circleGap s t < δ →
        (riemannianEDist J (p i s) (p i t)).toReal =
          (partitionLength M (p i)).toReal * circleGap s t) ∧
      (∃ B : Module.Basis (Fin b) F₂ (H1 F₂ M), ∀ i, B i = loopClass F₂ (p i)) ∧
      (Orientable M →
        ∃ B : Module.Basis (Fin b) ℤ (H1 ℤ M), ∀ i, B i = loopClass ℤ (p i)) ∧
      (∏ i, (partitionLength M (p i)).toReal) ≤
        (64 * (Real.log (2 * (b:ℝ)) / Real.log 2))^b * (area M / b)^((b:ℝ)/2) := by
  let _ := metric M
  obtain ⟨γ,hF,hZ,hℓ⟩ := length_product M hr hb
  refine ⟨fun i => (γ i).base,fun i => (γ i).path,?_,?_,?_,hF,hZ,?_⟩
  · intro i
    rw [← length_check]
    exact (γ i).positive
  · intro i
    rw [← length_check]
    exact lt_top_iff_ne_top.mpr (γ i).rectifiable
  · intro i
    rw [← length_check]
    exact (γ i).localMin
  · simp only [← length_check]
    exact hℓ

end BKP.CanonicalSurface
