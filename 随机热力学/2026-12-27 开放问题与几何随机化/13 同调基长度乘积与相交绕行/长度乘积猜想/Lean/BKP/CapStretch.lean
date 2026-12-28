module

public import BKP.CapInward

/-!
# 全部推移曲线的共同长度界

在闭底面上用原曲面点对计算路径的变差。固定一个任意接近一的因子，
所有充分小的推移同时满足长度放大界。
-/

@[expose] public noncomputable section
namespace BKP.Tube.System
open Set Filter Function unitInterval Coarea Manifold Bundle Topology
open scoped Topology ContDiff Bundle Classical ENNReal
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

lemma slide_formula (a : S.Side) {x : ↥S.bottom} (hx : x.val ∈ (S.attach_chart a).target) :
    ∀ᶠ z : ℝ × ↥S.bottom in 𝓝 (0,x),
      S.projected z.1 z.2 = S.ann a (S.slide a z.1 ((S.attach_chart a).symm z.2.val)) ∧
      S.project z.2.val = S.ann a ((S.attach_chart a).symm z.2.val) := by
  let e := S.attach_chart a
  have hw : e.symm x.val ∈ S.patch a := e.map_target hx
  have hr : 1 ≤ rad (e.symm x.val) := (S.bottom_at a hw).mp (by
    change e (e.symm x.val) ∈ S.bottom
    rw [e.right_inv hx]
    exact x.property)
  have hv : ContinuousAt (fun z : ℝ × ↥S.bottom => z.2.val) (0,x) :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt
  have hc := continuousAt_fst.prodMk_nhds ((e.continuousAt_symm hx).comp_of_eq hv rfl)
  have hs := (S.slide_cont a 0 hr).comp_of_eq hc rfl
  have hm : S.slide a 0 (e.symm x.val) ∈ S.patch a := by rwa [S.slide_zero]
  filter_upwards [hs.eventually ((S.patch_open _).eventually_mem hm),
    hv.eventually (e.open_target.eventually_mem hx)] with z hz hz'
  constructor
  · rw [projected,S.move_chart z.1 a hz']
    exact S.project_attach a hz
  have ht := S.project_attach a (e.map_target hz')
  change S.project (e (e.symm z.2.val)) = _ at ht
  rwa [e.right_inv hz'] at ht

theorem local_motion (x : ↥S.bottom) {k : ℝ} (hk : 1 < k) :
    ∀ᶠ z : ℝ × ↥S.bottom × ↥S.bottom in 𝓝 (0,x,x),
      dist (S.projected z.1 z.2.1) (S.projected z.1 z.2.2) ≤
        k * dist (S.project z.2.1.val) (S.project z.2.2.val) := by
  have hv : Continuous (fun z : ℝ × ↥S.bottom × ↥S.bottom => (z.1,z.2.1)) := by fun_prop
  have hw : Continuous (fun z : ℝ × ↥S.bottom × ↥S.bottom => (z.1,z.2.2)) := by fun_prop
  by_cases he : x.val ∈ S.belt
  · obtain ⟨a,p,hp,eq⟩ := mem_iUnion.mp he
    let e := S.attach_chart a
    have hx : x.val ∈ e.target := ⟨p,S.margin_patch a hp,eq⟩
    have hm : e.symm x.val ∈ S.patch a := e.map_target hx
    have hr : 1 ≤ rad (e.symm x.val) := (S.bottom_at a hm).mp (by
      change e (e.symm x.val) ∈ S.bottom
      rw [e.right_inv hx]
      exact x.property)
    have hu : |S.height a (rad (e.symm x.val))| < S.width := by
      rw [abs_of_nonneg (by rw [← S.height_one a]; exact (S.height_mono _).monotone hr)]
      exact hm
    have hd := (S.ann_diffeo a (zero_lt_one.trans_le hr) hu).drift
      (S.field_diff a (zero_lt_one.trans_le hr)) hk
    have ha : ContinuousAt (fun z : ℝ × ↥S.bottom × ↥S.bottom =>
        (z.1,e.symm z.2.1.val,e.symm z.2.2.val)) (0,x,x) := by
      refine continuousAt_fst.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
      · exact (e.continuousAt_symm hx).comp_of_eq
          (show Continuous (fun z : ℝ × ↥S.bottom × ↥S.bottom => z.2.1.val) by fun_prop).continuousAt rfl
      exact (e.continuousAt_symm hx).comp_of_eq
        (show Continuous (fun z : ℝ × ↥S.bottom × ↥S.bottom => z.2.2.val) by fun_prop).continuousAt rfl
    have hf := S.slide_formula a (x := x) hx
    filter_upwards [ha.eventually hd,hv.continuousAt.eventually hf,hw.continuousAt.eventually hf]
      with z hz hz₁ hz₂
    rw [hz₁.1,hz₂.1,hz₁.2,hz₂.2]
    exact hz
  have hh : ∀ᶠ z : ℝ × ↥S.bottom in 𝓝 (0,x), S.projected z.1 z.2 = S.project z.2.val := by
    have hc : Continuous (fun z : ℝ × ↥S.bottom => z.2.val) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (S.belt_closed.isOpen_compl.eventually_mem he)] with z hz
    rw [projected,S.move_away _ hz]
  filter_upwards [hv.continuousAt.eventually hh,hw.continuousAt.eventually hh] with z h₁ h₂
  rw [h₁,h₂]
  exact le_mul_of_one_le_left dist_nonneg hk.le

variable [CompactSpace M]

/-- 同一个 u 适用于所有连接弧和闭路，路径可以任意多次返回赤道。 -/
theorem inward_bound {k : ℝ} (hk : 1 < k) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ hu : u ∈ Ioo 0 (S.width/2),
      ∀ {a b : ↥S.bottom} (q : Path a b), (q.map (S.inward hu).continuous).length ≤
        ENNReal.ofReal k * eVariationOn (fun t => S.project (q t).val) univ := by
  let : CompactSpace ↥S.bottom := isCompact_iff_compactSpace.mp S.bottom_closed.isCompact
  have hv := variation_uniform (zero_lt_one.trans hk).le (fun x : ↥S.bottom => S.project x.val)
    S.projected (fun x => S.local_motion x hk)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos S.pos)),
    mem_nhdsWithin_of_mem_nhds hv] with u hu hu' he
  have hx : u ∈ Ioo 0 (S.width/2) := ⟨hu,hu'⟩
  refine ⟨hx,?_⟩
  intro a b q
  have hh := he q.toContinuousMap
  change eVariationOn (fun t => S.projected u (q t)) univ ≤ _ at hh
  have heq : (fun t => S.projected u (q t)) = (fun t => (S.inward hx (q t)).val) :=
    funext (fun t => (S.inward_val hx (q t)).symm)
  rw [heq] at hh
  rw [Path.length_eq_eVariationOn]
  exact hh

end BKP.Tube.System
