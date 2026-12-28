module

public import BKP.CoareaPolarSphere
public import BKP.CoareaPolarStretch

/-!
# 任意闭帽内路径的长度至少为两端之间的短弧长

从赤道起点量球心角并乘以半径。三角不等式与局部点对比较给出这个
标量函数沿闭帽的局部伸缩上界。全程允许路径经过极点、重合及对跖点，
不假设路径光滑、无自交或与赤道横截。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter unitInterval
open BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Coarea.Polar

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  {C : Patch M} {R : ℝ}

def Lower (C : Patch M) (R : ℝ) : Prop :=
  ∀ p ∈ closedDisk 1, ∀ v : Point,
    factor R (rad p) ^ 2 * sq v ≤ (C.form p).square v.1 v.2

/-- 估算弦长时使用的球面距离函数。 -/
def gauge (C : Patch M) (R : ℝ) (u : Point) (x : M) : ℝ := R * theta u (C.e.symm x)

omit [RiemannianBundle (fun x : M ↦ TangentSpace J x)] in
theorem gauge_eq {p : Point} (hp : p ∈ C.e.source) (u : Point) :
    gauge C R u (C.e p) = R * theta u p := by rw [gauge, C.e.left_inv hp]

theorem Lower.gauge_stretch (h : Lower C R) (hR : 0 < R) (hc : Inside C 1)
    (u : Point) {p : Point} (hp : p ∈ closedDisk 1) : Stretch C (gauge C R u) p 1 := by
  intro c hc'
  have hc₀ := zero_lt_one.trans hc'
  have hn := C.e.open_source.mem_nhds (hc.sub hp)
  filter_upwards [near_chord hR hc' p, prod_mem_nhds hn hn] with z hz hs
  rw [gauge_eq hs.1, gauge_eq hs.2, Real.dist_eq, ← mul_sub, abs_mul,abs_of_pos hR,mul_one]
  apply (mul_le_mul_of_nonneg_left (triangle u z.1 z.2) hR.le).trans
  have hb := h p hp (z.1-z.2)
  have hh := (mul_nonneg (sq_nonneg _) (sq_nonneg' _)).trans hb
  apply le_of_sq_le_sq _ (by positivity)
  erw [mul_pow c, Real.sq_sqrt hh]
  rw [mul_pow c,mul_assoc] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem Lower.gauge_control (h : Lower C R) (hR : 0 < R) (hc : Inside C 1)
    (u : Point) {x : M} (hx : x ∈ C.e '' closedDisk 1) :
    ControlAt (gauge C R u) (fun _ ↦ 1) x := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact (h.gauge_stretch hR hc u hp).one (hc.sub hp)

/-- 任意曲面闭帽的精确路径比较，赤道相位按周计数。 -/
theorem Lower.short_arc (h : Lower C R) (hR : 0 < R) (hc : Inside C 1)
    {u v : I} {x y : M} (hx : C.e (pol 1 u) = x) (hy : C.e (pol 1 v) = y)
    (q : Path x y) (hq : range q ⊆ C.e '' closedDisk 1) :
    ENNReal.ofReal (shortArc (2 * π * R) u v) ≤ q.length := by
  subst x y
  let _ := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have ht := endpoint_le q (fun _ hz ↦ h.gauge_control hR hc (pol 1 u) (hq hz))
  rw [edist_dist,Real.dist_eq,gauge_eq (hc.mem_circle u),
    gauge_eq (hc.mem_circle v),theta_self,mul_zero,zero_sub,abs_neg,rim_distance] at ht
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ht

theorem Lower.short_arc_closure (h : Lower C R) (hR : 0 < R) (hc : Inside C 1)
    {u v : I} {x y : M} (hx : C.e (pol 1 u) = x) (hy : C.e (pol 1 v) = y)
    (q : Path x y) (hq : range q ⊆ closure (C.e '' disk 1)) :
    ENNReal.ofReal (shortArc (2 * π * R) u v) ≤ q.length :=
  h.short_arc hR hc hx hy q (hq.trans hc.closure_sub)

end BKP.Coarea.Polar
