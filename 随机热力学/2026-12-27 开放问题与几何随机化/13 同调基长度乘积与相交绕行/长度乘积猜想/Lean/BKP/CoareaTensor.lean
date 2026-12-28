module

public import BKP.CoareaCoordinates

/-!
# 连续正定张量的局部一致比较

在固定点 p 附近，所有切向量的长度同时可以用 p 处的矩阵
作任意精度的双向比较。先在已知紧的坐标单位球面上得到同一个邻域，
再由齐次性处理所有方向。这里不使用曲面距离的一阶展开。
-/

@[expose] public noncomputable section

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace BKP.Coarea

namespace Form

/-- 冻结后的坐标变换作为连续线性算子。 -/
def frameLinear (G : Form) : Point →L[ℝ] Flat :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    (G.matrix.mulVecLin.comp (LinearEquiv.piFinTwo ℝ (fun _ ↦ ℝ)).symm.toLinearMap)
    ).toContinuousLinearMap

theorem frameLinear_apply (G : Form) (w : Point) : G.frameLinear w = G.frame w := rfl

theorem norm_frame_sq {G : Form} (hG : G.positive) (w : Point) :
    ‖G.frameLinear w‖ ^ 2 = G.square w.1 w.2 := by
  have h := frame_dist_sq hG w 0
  simpa only [← frameLinear_apply, map_zero, dist_zero_right, Prod.fst_zero, Prod.snd_zero,
    sub_zero] using h

theorem norm_frame {G : Form} (hG : G.positive) (w : Point) :
    ‖G.frameLinear w‖ = Real.sqrt (G.square w.1 w.2) := by
  rw [← norm_frame_sq hG, Real.sqrt_sq (norm_nonneg _)]

theorem norm_frame_pos {G : Form} (hG : G.positive) {w : Point} (hw : w ≠ 0) :
    0 < ‖G.frameLinear w‖ := by
  rw [norm_frame hG]
  refine Real.sqrt_pos.mpr (hG w.1 w.2 ?_)
  by_contra! h
  exact hw (Prod.ext h.1 h.2)

end Form

namespace Tensor

/-- 仅在开坐标域内要求连续，允许域外任意可测延拓。 -/
structure Regular (T : Tensor) : Prop where
  opened : IsOpen T.V
  aa : ContinuousOn (fun p ↦ (T.G p).aa) T.V
  az : ContinuousOn (fun p ↦ (T.G p).az) T.V
  zz : ContinuousOn (fun p ↦ (T.G p).zz) T.V

namespace Regular

variable {T : Tensor} (hT : T.Regular)

include hT

theorem det : ContinuousOn (fun p ↦ (T.G p).det) T.V :=
  (hT.aa.mul hT.zz).sub (hT.az.pow 2)

theorem length_cont {p : Point} (hp : p ∈ T.V) (w : Point) :
    ContinuousAt (fun z : Point × Point ↦ ‖(T.G z.1).frameLinear z.2‖) (p,w) := by
  have hopen := hT.opened.mem_nhds hp
  have ha := (hT.aa.continuousAt hopen).comp (continuousAt_fst (p := (p,w)))
  have hb := (hT.az.continuousAt hopen).comp (continuousAt_fst (p := (p,w)))
  have hc := (hT.zz.continuousAt hopen).comp (continuousAt_fst (p := (p,w)))
  have hu : ContinuousAt (fun z : Point × Point ↦ z.2.1) (p,w) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hv : ContinuousAt (fun z : Point × Point ↦ z.2.2) (p,w) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have h : ContinuousAt (fun z : Point × Point ↦
      Real.sqrt ((T.G z.1).square z.2.1 z.2.2)) (p,w) :=
    (((ha.mul (hu.pow 2)).add (((continuousAt_const.mul hb).mul hu).mul hv)).add
      (hc.mul (hv.pow 2))).sqrt
  apply h.congr
  filter_upwards [(continuous_fst.continuousAt (x := (p,w))).preimage_mem_nhds hopen]
    with z hz
  exact (Form.norm_frame (T.pos z.1 hz) z.2).symm

theorem compare {p : Point} (hp : p ∈ T.V) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ q in 𝓝 p, ∀ w : Point,
      ‖(T.G q).frameLinear w‖ ≤ r * ‖(T.G p).frameLinear w‖ ∧
      ‖(T.G p).frameLinear w‖ ≤ r * ‖(T.G q).frameLinear w‖ := by
  let H (q w : Point) := ‖(T.G q).frameLinear w‖ < r * ‖(T.G p).frameLinear w‖ ∧
    ‖(T.G p).frameLinear w‖ < r * ‖(T.G q).frameLinear w‖
  have h : ∀ᶠ q in 𝓝 p, ∀ w ∈ sphere (0 : Point) 1, H q w := by
    apply (isCompact_sphere (0 : Point) 1).eventually_forall_of_forall_eventually
    intro w hw
    have hw' : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hpos := Form.norm_frame_pos (T.pos p hp) hw'
    have hlt := lt_mul_of_one_lt_left hpos hr
    have hu := hT.length_cont hp w
    have hv : ContinuousAt (fun z : Point × Point ↦ ‖(T.G p).frameLinear z.2‖) (p,w) :=
      ((T.G p).frameLinear.continuous.comp continuous_snd).norm.continuousAt
    exact (hu.eventually_lt (hv.const_mul r) hlt).and (hv.eventually_lt (hu.const_mul r) hlt)
  filter_upwards [h] with q hq w
  by_cases hw : w = 0
  · simp [hw]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hs : ‖w‖⁻¹ • w ∈ sphere (0 : Point) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hi := hq _ hs
  simp only [H, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at hi
  constructor
  · exact (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
      (hi.1.le.trans_eq (mul_left_comm _ _ _))
  · exact (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
      (hi.2.le.trans_eq (mul_left_comm _ _ _))

end Regular
end Tensor

end BKP.Coarea
