import BKP.PeriodLength

/-!
# BKP 的单交推论与 Boulanger 的 KVol 下界问题

见 Boulanger, arXiv:2310.00130，Remark 1.0.1。这里直接给出实现下界的两条
光滑简单闭测地线。上确界只对这些测地线对取，故所得下界也适用于在所有
分段光滑闭曲线上取上确界的定义。下界不需要事先假设上确界有界。
本文件不形式化文献中的上界，也不声称逐个亏格的精确最优常数。

与 BKP 8d99744 配合使用。在已构建的 Lean 目录中执行 lake env lean ../../KVol/KVolLower.lean。
-/

noncomputable section

namespace BKP.Interaction

open Set Manifold Bundle
open BKP.Simplex.MathlibHomology BKP.CanonicalSurface BKP.Original
open BKP.Intersection BKP.Intersection.Geometric
open scoped ContDiff ENNReal
local notation "J" => 𝓘(ℝ, Plane)

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

/-- 面积已经包含在比值里面。 -/
def score {M : Type} [MetricSpace M] (A : ℝ)
    (B : LinearMap.BilinForm ℤ (H ℤ M)) (c d : ClosedGeodesic M) : ℝ :=
  A * |(B (loop ℤ c.path) (loop ℤ d.path) : ℝ)| /
    (c.path.length.toReal * d.path.length.toReal)

/-- 只在简单闭测地线对中取上确界。使用扩展非负实数以避免有界性预设。 -/
def simpleKVol {M : Type} [MetricSpace M] (A : ℝ)
    (B : LinearMap.BilinForm ℤ (H ℤ M)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ c d : ClosedGeodesic M, Pair.Simple c ∧ Pair.Simple d ∧
    r = ENNReal.ofReal (score A B c d)}

/-- 由正长度乘积的上界得到比值的下界。 -/
private theorem invert_product {g A x y : ℝ} (hg : 1 ≤ g) (hx : 0 < x) (hy : 0 < y)
    (h : x * y ≤ (131 * Real.log (2*g))^2 * (A / g)) :
    g / (131 * Real.log (2*g))^2 ≤ A / (x * y) := by
  have hg0 : 0 < g := by linarith
  have hl : 0 < Real.log (2*g) := Real.log_pos (by linarith)
  apply (div_le_div_iff₀ (by positivity : 0 < (131 * Real.log (2*g))^2) (mul_pos hx hy)).mpr
  calc
    _ ≤ g * ((131 * Real.log (2*g))^2 * (A / g)) := mul_le_mul_of_nonneg_left h hg0.le
    _ = A * (131 * Real.log (2*g))^2 := by field_simp

/-- 改成 Boulanger 采用的 log(g+1)。 -/
theorem log_bound_change {g : ℝ} (hg : 1 ≤ g) :
    g / (262 * Real.log (g+1))^2 ≤ g / (131 * Real.log (2*g))^2 := by
  have hg0 : 0 < g := by linarith
  have hl : 0 < Real.log (2*g) := Real.log_pos (by linarith)
  have h := Real.log_le_log (by positivity : 0 < 2*g)
    (show 2*g ≤ (g+1)^2 by nlinarith [sq_nonneg g])
  rw [Real.log_pow] at h
  push_cast at h
  exact div_le_div_of_nonneg_left hg0.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

/-- 几何亏格取能保持补集连通的最大割圈数。对任意定向和由有符号交点计数
确定的交形式，构造实际的曲线对，并验证两个对数规范下的下界。 -/
theorem boulanger_lower (ho : Orientable M) {g : ℕ} (hg : 0 < g)
    (hr : IsGreatest (Genus.circleCounts M) g) :
    letI := metric M
    letI := metric_is M
    Nonempty (SignedVolume M) ∧
    ∀ V : SignedVolume M, (∃! B, Counts V B) ∧
    ∀ B, Counts V B →
      (∃ c d : ClosedGeodesic M, Equation c ∧ Equation d ∧ Pair.Simple c ∧ Pair.Simple d ∧
          Transverse V c.path d.path ∧ (∃ z, range c.path ∩ range d.path = {z}) ∧
          B (loop ℤ c.path) (loop ℤ d.path) = 1 ∧
          (g:ℝ) / (131 * Real.log (2*(g:ℝ)))^2 ≤ score (area M) B c d) ∧
        ENNReal.ofReal ((g:ℝ) / (131 * Real.log (2*(g:ℝ)))^2) ≤ simpleKVol (area M) B ∧
        ENNReal.ofReal ((g:ℝ) / (262 * Real.log ((g:ℝ)+1))^2) ≤ simpleKVol (area M) B := by
  let _ := metric M
  let _ := metric_is M
  obtain ⟨hv,h⟩ := geometric_pair M ho g hg hr
  refine ⟨hv, fun V => ⟨(h V).1,?_⟩⟩
  intro B hB
  obtain ⟨c,d,s,t,ec,ed,hc,hd,_,hi,ht,_,hz,hℓ⟩ := (h V).2
  have h1 : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g from hg)
  have hb : (g:ℝ) / (131 * Real.log (2*(g:ℝ)))^2 ≤ score (area M) B c d := by
    simp only [score,hz B hB,Int.cast_one,abs_one,mul_one]
    exact invert_product h1 c.len_pos d.len_pos hℓ
  have hs : ENNReal.ofReal ((g:ℝ) / (131 * Real.log (2*(g:ℝ)))^2) ≤
      simpleKVol (area M) B := by
    exact (ENNReal.ofReal_le_ofReal hb).trans (le_sSup ⟨c,d,hc,hd,rfl⟩)
  exact ⟨⟨c,d,ec,ed,hc,hd,ht,⟨_,hi⟩,hz B hB,hb⟩,hs,
    (ENNReal.ofReal_le_ofReal (log_bound_change h1)).trans hs⟩

#print axioms log_bound_change
#print axioms boulanger_lower

end BKP.Interaction
