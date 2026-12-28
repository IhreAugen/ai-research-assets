module

public import BKP.CoareaPolarArea
public import BKP.CoareaBall
public import BKP.TreeProjection

/-!
# 从坐标点对界到曲面局部伸缩界

局部比较中先固定中心点处的度量二次型。将误差平均分配给点对估计和
度量冻结，得到任意略放大的 Lipschitz 常数。允许目标映射在其他点不连续。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter
open BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Coarea.Polar

local notation "J" => 𝓘(ℝ, Plane)

section Path

variable {M S : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- 用任意曲线像的 Hausdorff 测度控制目标端点距离。无需源路径单射。 -/
theorem endpoint_le {x y : M} {ρ : M → S} (q : Path x y)
    (h : ∀ z ∈ range q, ControlAt ρ (fun _ ↦ 1) z) :
    edist (ρ x) (ρ y) ≤ q.length := by
  by_cases hf : q.length = ⊤
  · exact hf.symm ▸ le_top
  have hc : ContinuousOn ρ (range q) := by
    intro z hz
    obtain ⟨V,K,ho,hv,hl,_⟩ := h z hz 2 (by norm_num)
    exact (hl.continuousOn.continuousAt (ho.mem_nhds hv)).continuousWithinAt
  have hi := interval_size (hc.comp_continuous q.continuous (fun s ↦ mem_range_self s))
    (show (0 : unitInterval) ≤ 1 from zero_le_one)
  rw [Function.comp_apply,Function.comp_apply,q.source,q.target,edist_comm] at hi
  have he : ρ ∘ q '' Icc 0 1 ⊆ ρ '' range q :=
    fun _ ⟨s,_,hs⟩ ↦ ⟨q s, mem_range_self s, hs⟩
  have hb := compact_image measurable_const (isCompact_range q.continuous) h
  apply (hi.trans (measure_mono he)).trans (hb.trans _)
  simpa [weighted] using image_le_length q hf

end Path

variable {M S : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [MetricSpace S] {C : Patch M} {ρ : M → S} {p : Point} {k : ℝ}

/-- 在点 p 处冻结内积，用这一固定内积作邻近点对的控制。 -/
def Stretch (C : Patch M) (ρ : M → S) (p : Point) (k : ℝ) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ᶠ z : Point × Point in 𝓝 (p,p),
    dist (ρ (C.e z.1)) (ρ (C.e z.2)) ≤ c * k *
      Real.sqrt ((C.form p).square (z.1.1 - z.2.1) (z.1.2 - z.2.2))

variable [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem Stretch.near (h : Stretch C ρ p k) (hp : p ∈ C.e.source) (hk : 0 < k)
    (K : ℝ≥0) (hK : k < K) :
    ∃ V : Set M, IsOpen V ∧ C.e p ∈ V ∧ LipschitzOnWith K ρ V := by
  let c := Real.sqrt (K / k)
  have hc : 1 < c := by
    have hu : 1 < (K : ℝ) / k := (lt_div_iff₀ hk).mpr (by simpa)
    simpa [c] using Real.sqrt_lt_sqrt zero_le_one hu
  have hc' : 0 < c := zero_lt_one.trans hc
  have he : c * k * c = K := by
    rw [mul_right_comm, ← pow_two, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hk.ne']
  obtain ⟨A,B,ha,ha',hb,hb',hl⟩ := mem_nhds_prod_iff'.mp (h c hc)
  obtain ⟨V,hv,hv',hs,hd⟩ := C.pullback.freezing p hp ⟨c,hc'.le⟩ hc
  let W := (A ∩ B) ∩ V
  have hsub : W ⊆ C.e.source := fun _ h ↦ hs h.2
  refine ⟨C.e '' W,C.e.isOpen_image_of_subset_source ((ha.inter hb).inter hv) hsub,
    ⟨p,⟨⟨ha',hb'⟩,hv'⟩,rfl⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv'',rfl⟩
  have hm := mul_le_mul_of_nonneg_left (hd u hu.2 v hv''.2).2 (mul_pos hc' hk).le
  have ht := (hl (a := (u,v)) ⟨hu.1.1,hv''.1.2⟩).trans hm
  erw [← mul_assoc, he] at ht
  exact ht

theorem Stretch.control {w : M → ℝ} (h : Stretch C ρ p (w (C.e p)))
    (hp : p ∈ C.e.source) (hc : ContinuousAt w (C.e p)) (hk : 0 < w (C.e p)) :
    ControlAt ρ (fun y ↦ ENNReal.ofReal (w y)) (C.e p) :=
  control_of_local hc hk (h.near hp hk)

theorem Stretch.one (h : Stretch C ρ p 1) (hp : p ∈ C.e.source) :
    ControlAt ρ (fun _ ↦ 1) (C.e p) := by
  simpa using h.control (w := fun _ ↦ 1) hp continuousAt_const zero_lt_one

end BKP.Coarea.Polar
