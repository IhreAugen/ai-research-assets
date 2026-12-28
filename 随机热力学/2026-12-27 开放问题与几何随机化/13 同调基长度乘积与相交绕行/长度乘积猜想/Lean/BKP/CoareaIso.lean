module

public import BKP.CoareaFrame
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 平面的等直径不等式

先将集合取闭凸包，直径不变。把横轴上的投影区间关于中点反射，
配对两条竖直弦。若把一条弦上的点与另一条弦上的点相减再除以二，
所得点一定落在半径为直径一半的圆盘中。因而圆盘上的相应弦长
至少等于这两条弦长的平均。逐弦积分即可得到面积上界。
-/

@[expose] public noncomputable section

open Set MeasureTheory Metric Bornology
open scoped ENNReal NNReal

namespace BKP.Coarea

namespace Isodiametric

/-- 两个非空紧集的半差落在一条弦中时，该弦至少有两集的平均长度。 -/
theorem chord {L R T : Set ℝ} (hL : IsCompact L) (hR : IsCompact R)
    (hl : L.Nonempty) (hr : R.Nonempty) (ht : Convex ℝ T)
    (hd : ∀ u ∈ L, ∀ v ∈ R, (u-v)/2 ∈ T) :
    volume L + volume R ≤ volume T + volume T := by
  obtain ⟨a, ha, ha'⟩ := hL.exists_isLeast hl
  obtain ⟨b, hb, hb'⟩ := hL.exists_isGreatest hl
  obtain ⟨c, hc, hc'⟩ := hR.exists_isLeast hr
  obtain ⟨d, hD, hd'⟩ := hR.exists_isGreatest hr
  have hs : L ⊆ Icc a b := fun _ hx ↦ ⟨ha' hx, hb' hx⟩
  have hp : R ⊆ Icc c d := fun _ hx ↦ ⟨hc' hx, hd' hx⟩
  have hq := ht.ordConnected.out (hd a ha d hD) (hd b hb c hc)
  refine (add_le_add (measure_mono hs) (measure_mono hp)).trans ?_
  refine le_trans ?_ (add_le_add (measure_mono hq) (measure_mono hq))
  have hab : 0 ≤ b - a := sub_nonneg.mpr (ha' hb)
  have hcd : 0 ≤ d - c := sub_nonneg.mpr (hc' hD)
  have hw : 0 ≤ (b - c)/2 - (a - d)/2 := by linarith
  rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add hab hcd,
    ← ENNReal.ofReal_add hw hw]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem compact_slice {K : Set Point} (hk : IsCompact K) (x : ℝ) :
    IsCompact (Prod.mk x ⁻¹' K) := by
  have h : Isometry (Prod.mk x : ℝ → Point) := by
    apply Isometry.of_dist_eq
    intro a b
    simp [Prod.dist_eq, dist_nonneg]
  exact h.isClosedEmbedding.isCompact_preimage hk

theorem convex_slice {D : Set Point} (hd : Convex ℝ D) (x : ℝ) :
    Convex ℝ (Prod.mk x ⁻¹' D) := by
  intro a ha b hb s t hs ht he
  have h := hd (show (x,a) ∈ D from ha) (show (x,b) ∈ D from hb) hs ht he
  have hi : s • (x,a) + t • (x,b) = (x, s • a + t • b) := by
    ext
    · change s * x + t * x = x
      rw [← add_mul, he, one_mul]
    · rfl
  rwa [hi] at h

theorem reflects {K : Set Point} (hk : IsCompact K) (hn : K.Nonempty) (hc : Convex ℝ K) :
    ∃ c : ℝ, ∀ x : ℝ, (Prod.mk x ⁻¹' K).Nonempty ↔ (Prod.mk (c-x) ⁻¹' K).Nonempty := by
  let P := Prod.fst '' K
  have hP := hk.image continuous_fst
  have hN := hn.image Prod.fst
  have hC : Convex ℝ P := hc.linear_image (LinearMap.fst ℝ ℝ ℝ)
  obtain ⟨a, ha, ha'⟩ := hP.exists_isLeast hN
  obtain ⟨b, hb, hb'⟩ := hP.exists_isGreatest hN
  have hm (x : ℝ) : (Prod.mk x ⁻¹' K).Nonempty ↔ x ∈ P := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x,y), hy, rfl⟩
    · rintro ⟨⟨z,y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  have hr (x : ℝ) (hx : x ∈ P) : a + b - x ∈ P :=
    hC.ordConnected.out ha hb ⟨by linarith [hb' hx], by linarith [ha' hx]⟩
  refine ⟨a+b, fun x ↦ ?_⟩
  rw [hm, hm]
  exact ⟨hr x, fun h ↦ by simpa using hr _ h⟩

/-- 比较两条反射配对的弦后，利用反射保持 Lebesgue 测度消去重复项。 -/
theorem compare {K D : Set Point} (hk : IsCompact K) (hd : MeasurableSet D)
    (hc : Convex ℝ D) (c : ℝ)
    (hr : ∀ x : ℝ, (Prod.mk x ⁻¹' K).Nonempty ↔ (Prod.mk (c-x) ⁻¹' K).Nonempty)
    (hs : ∀ x u v : ℝ, (x,u) ∈ K → (c-x,v) ∈ K → (x,(u-v)/2) ∈ D) :
    plane K ≤ plane D := by
  let l := fun x : ℝ ↦ volume (Prod.mk x ⁻¹' K)
  let d := fun x : ℝ ↦ volume (Prod.mk x ⁻¹' D)
  have hl : Measurable l := measurable_measure_prodMk_left hk.measurableSet
  have hm : Measurable d := measurable_measure_prodMk_left hd
  have hp (x : ℝ) : l x + l (c-x) ≤ d x + d x := by
    by_cases hx : (Prod.mk x ⁻¹' K).Nonempty
    · exact chord (compact_slice hk x) (compact_slice hk (c-x)) hx ((hr x).mp hx)
        (convex_slice hc x) (fun u hu v hv ↦ hs x u v hu hv)
    · have hy := mt (hr x).mpr hx
      simp [l, Set.not_nonempty_iff_eq_empty.mp hx, Set.not_nonempty_iff_eq_empty.mp hy]
  have hi : (∫⁻ x, l x + l (c-x)) ≤ ∫⁻ x, d x + d x := lintegral_mono hp
  rw [lintegral_add_left hl, lintegral_add_left hm,
    (volume.measurePreserving_sub_left c).lintegral_comp hl, ← two_mul, ← two_mul] at hi
  rw [plane, Measure.prod_apply hk.measurableSet, Measure.prod_apply hd]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp hi

/-- 分开处理点对距离与面积。线性等价 e 保体积，一般不保距离。 -/
def e : Flat ≃L[ℝ] Point :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.piFinTwo ℝ (fun _ ↦ ℝ))).toContinuousLinearEquiv

theorem volume_image (s : Set Flat) : plane (e '' s) = volume s := by
  have hp : MeasurePreserving e volume plane :=
    (volume_preserving_piFinTwo (fun _ ↦ ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← hp.measure_preimage_emb he (e '' s), Set.preimage_image_eq _ e.injective]

/-- 对紧凸集应用弦长比较，圆盘中心横坐标由投影区间确定。 -/
theorem compact_convex {K : Set Flat} (hk : IsCompact K) (hc : Convex ℝ K) :
    volume K ≤ ENNReal.ofReal (diam K / 2) ^ 2 * ENNReal.ofReal Real.pi := by
  by_cases hn : K.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  have hp := hk.image e.continuous
  have hq : Convex ℝ (e '' K) := hc.linear_image e.toLinearMap
  obtain ⟨c, hr⟩ := reflects hp (hn.image e) hq
  let z := e.symm (c/2,0)
  let B := closedBall z (diam K / 2)
  have hb : Convex ℝ (e '' B) := (convex_closedBall _ _).linear_image e.toLinearMap
  have hm : MeasurableSet (e '' B) :=
    ((isCompact_closedBall _ _).image e.continuous).measurableSet
  rw [← EuclideanSpace.volume_closedBall_fin_two z, ← volume_image, ← volume_image B]
  refine compare hp hm hb c hr ?_
  intro x u v hx hy
  obtain ⟨p, h₁, he₁⟩ := hx
  obtain ⟨q, h₂, he₂⟩ := hy
  refine ⟨z + (2 : ℝ)⁻¹ • (p-q), ?_, ?_⟩
  · rw [show B = closedBall z (diam K / 2) from rfl, mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
    linarith [dist_le_diam_of_mem hk.isBounded h₁ h₂]
  · rw [map_add, map_smul, map_sub, he₁, he₂, show e z = (c/2,0) from e.apply_symm_apply _]
    ext
    · change c/2 + (2 : ℝ)⁻¹ * (x - (c - x)) = x
      ring
    · change 0 + (2 : ℝ)⁻¹ * (u - v) = (u-v)/2
      ring

end Isodiametric

/-- 不对原集合施加可测性、凸性或连通性。右端使用扩展直径。 -/
theorem planar_isodiametric (s : Set Flat) :
    volume s ≤ ENNReal.ofReal (Real.pi / 4) * ediam s ^ (2 : ℕ) := by
  by_cases hs : IsBounded s
  swap
  · have hπ := ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi / 4)
    rw [ediam_of_unbounded hs, ENNReal.top_pow (by decide : 2 ≠ 0),
      ENNReal.mul_top hπ.ne']
    exact le_top
  have hc := (isBounded_convexHull.mpr hs).isCompact_closure
  have hi := Isodiametric.compact_convex hc (convex_convexHull ℝ s).closure
  rw [diam_closure, convexHull_diam] at hi
  refine (measure_mono ((subset_convexHull ℝ s).trans subset_closure)).trans (hi.trans ?_)
  rw [← ENNReal.ofReal_toReal hs.ediam_ne_top, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold diam
  ring

end BKP.Coarea
