module

public import BKP.CoareaBoundaryFaces

/-!
# 树边界与缝的同调识别

局部输入只涉及有限个极点的位置及各自的一个实际源圈。
所有树边的投影闭路、原像单射性、长度估计、同调读数都用同一棵树。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Singular
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour BKP.Lattice
open scoped Topology Classical ContDiff Bundle ENNReal

namespace BKP.Coarea.Motion.Geometry

local notation "J" => 𝓘(ℝ, Plane)

variable {M S : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MetricSpace S] [ChartedSpace Plane S] [MeasurableSpace M]
  [IsManifold J ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  {m k l : ℕ} {T : Terminals M m} {ν : Measure M} {W : ℝ} {F : Finset M}
  {Z : Construction T ν W F} {ρ : M → S}
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  (G : Geometry Z) (D : PoleImages α ζ) (p n : Fin k → Fin m) (w : Fin l → M)
  (h : ContinuousOn ρ (F : Set M)ᶜ)
  (ht : range (points (T.p ∘ p) (T.p ∘ n) w) = (F : Set M))
  (P : ∀ i, Probe (points (T.p ∘ p) (T.p ∘ n) w) i ρ (images D i))

include ht P in
/-- 每条树边都满足原有的奇异填充接口。 -/
theorem fillings_of_probes : G.Fillings D p n w (.id S) h :=
  fun e ↦ filled_of_zero _ (tree_rims_sum G D p n w h ht P e)

/-- 实际的投影边界族。 -/
def from_probes : Projected Z p n D w (.id S) :=
  G.projected D p n w _ h (G.fillings_of_probes D p n w h ht P)

/-- 与投影相配的实际源圆。 -/
def sources_of_probes : Sources (G.from_probes D p n w h ht P) ρ :=
  G.sources D p n w _ h (G.fillings_of_probes D p n w h ht P)

include ht P in
/-- 投影边界总类只保留恰有一个极点落在域内的双侧缝。
两点都在内部时贡献相消，单侧缝小圈双绕时也相消。 -/
theorem seam_sum (e : Branch Z.a T.J) :
    ∑ i, cls (G.image h e i) =
    ∑ j, seamCode (Z.domain (depth e) (below e)) (T.p ∘ p) (T.p ∘ n) j • cls (α j) :=
  projected_domain D _ _ _ _ _ (G.fillings_of_probes D p n w h ht P e)

include ht P in
/-- 原树边代表与新增弦以同一种对偶行记号读出。 -/
theorem all_rows (e : Edge Z.a T.J k) :
    ∑ i, cls ((G.from_probes D p n w h ht P).component e i) =
      ∑ j, dualRow p n e j • cls (α j) :=
  (G.from_probes D p n w h ht P).marked_row e

end BKP.Coarea.Motion.Geometry
