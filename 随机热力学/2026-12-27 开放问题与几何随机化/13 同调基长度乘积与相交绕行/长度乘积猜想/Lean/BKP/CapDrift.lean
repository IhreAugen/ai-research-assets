module
public import BKP.CoareaPolarLipschitz

/-!
# 领圈内小推移的局部长度控制

在同一张图内同时比较 x、y 及其推移后的像。固定中心度量下，
坐标映射 x ↦ x + u V(x) 的长度放大倍数至多为 1 + |u| K。
允许原曲面上的参数化在远离中心的地方不是单射。
-/
@[expose] public noncomputable section
namespace BKP.Tube.DiffeoAt
open Set Filter Function Coarea Manifold Bundle
open scoped NNReal Topology ContDiff Bundle
local notation "J" => 𝓘(ℝ, Plane)

lemma linear_drift (L : Point →L[ℝ] Flat) (V : Point → Point) (u : ℝ)
    {D K : ℝ≥0} (hd : AntilipschitzWith D L)
    {W : Set Point} (hk : LipschitzOnWith K (L ∘ V) W)
    {x y : Point} (hx : x ∈ W) (hy : y ∈ W) :
    dist (L (x + u • V x)) (L (y + u • V y)) ≤
      (1 + |u| * K * D) * dist (L x) (L y) := by
  rw [map_add,map_add,map_smul,map_smul]
  have h := hk.dist_le_mul x hx y hy
  change dist (L (V x)) (L (V y)) ≤ _ at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (hd.le_mul_dist x y) K.coe_nonneg)
  apply (dist_add_add_le _ _ _ _).trans
  rw [dist_smul₀, Real.norm_eq_abs]
  have he := mul_le_mul_of_nonneg_left h' (abs_nonneg u)
  linarith

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] {U : Point → M} {p : Point}

theorem frame_bounds (h : DiffeoAt U p) {r : ℝ} (hr : 1 < r) :
    ∃ L : Point →L[ℝ] Flat, ∃ D, AntilipschitzWith D L ∧
      ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W, dist (U x) (U y) ≤ r * dist (L x) (L y) ∧
        dist (L x) (L y) ≤ r * dist (U x) (U y) := by
  obtain ⟨C,hp,he⟩ := h.patch
  let L := (C.form p).frameLinear
  have hi : Injective L := by
    intro v w hv
    by_contra hh
    have ht := Form.norm_frame_pos (C.tensor.pos p hp) (sub_ne_zero.mpr hh)
    change 0 < ‖L (v - w)‖ at ht
    simp [map_sub,hv] at ht
  obtain ⟨D,_,hD⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨W,ho,hw,_,hb⟩ :=
    C.pullback.freezing p hp ⟨r,(zero_lt_one.trans hr).le⟩ hr
  refine ⟨L,D,hD,_,inter_mem (ho.mem_nhds hw) he,?_⟩
  intro x hx y hy
  rw [show U x = C.e x from hx.2,show U y = C.e y from hy.2]
  have hd := hb x hx.1 y hy.1
  rw [← Form.frame_dist (C.tensor.pos p hp)] at hd
  exact hd

theorem drift (h : DiffeoAt U p) {V : Point → Point} (hv : ContDiffAt ℝ 1 V p)
    {k : ℝ} (hk : 1 < k) :
    ∀ᶠ z : ℝ × Point × Point in 𝓝 (0,p,p),
      dist (U (z.2.1 + z.1 • V z.2.1)) (U (z.2.2 + z.1 • V z.2.2)) ≤
        k * dist (U z.2.1) (U z.2.2) := by
  have ht : Tendsto (fun r : ℝ => r * r) (𝓝[>] (1:ℝ)) (𝓝 (1 * 1)) :=
    (continuous_id.mul continuous_id).continuousWithinAt
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds (show (1:ℝ)*1 < k by simpa using hk)))).exists
  have h₀ := (zero_lt_one.trans hr).le
  obtain ⟨L,D,hD,W,hw,hb⟩ := h.frame_bounds hr
  obtain ⟨K,A,ha,hK⟩ := (L.contDiff.contDiffAt.comp p hv).exists_lipschitzOnWith
  let m (u : ℝ) := 1 + |u| * K * D
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), r * (m u * r) < k := by
    have hcont : Continuous (fun u => r * (m u * r)) := by unfold m; fun_prop
    apply hcont.continuousAt.eventually (gt_mem_nhds _)
    simpa [m] using hr'
  let f (w : ℝ × Point) := w.2 + w.1 • V w.2
  have hf : ContinuousAt f (0,p) :=
    continuousAt_snd.add (continuousAt_fst.smul (hv.continuousAt.comp continuousAt_snd))
  have hf' : ∀ᶠ w in 𝓝 ((0 : ℝ),p), f w ∈ W := hf.eventually (by simpa [f] using hw)
  obtain ⟨E,hE,F,hF,hsub⟩ := mem_nhds_prod_iff.mp hf'
  have hvv := inter_mem (inter_mem hw ha) hF
  filter_upwards [prod_mem_nhds (inter_mem hE hsmall) (prod_mem_nhds hvv hvv)] with z hz
  rcases z with ⟨u,x,y⟩
  obtain ⟨⟨hu,hu'⟩,⟨⟨hx,hx'⟩,hx''⟩,⟨⟨hy,hy'⟩,hy''⟩⟩ := hz
  have h₁ : f (u,x) ∈ W := hsub (show (u,x) ∈ E ×ˢ F from ⟨hu,hx''⟩)
  have h₂ : f (u,y) ∈ W := hsub (show (u,y) ∈ E ×ˢ F from ⟨hu,hy''⟩)
  have hm : 0 ≤ m u := by unfold m; positivity
  refine (hb _ h₁ _ h₂).1.trans ?_
  calc
    _ ≤ r * (m u * dist (L x) (L y)) :=
      mul_le_mul_of_nonneg_left (linear_drift L V u hD hK hx' hy') h₀
    _ ≤ r * (m u * (r * dist (U x) (U y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb x hx y hy).2 hm) h₀
    _ = r * (m u * r) * dist (U x) (U y) := by ring
    _ ≤ k * dist (U x) (U y) :=
      mul_le_mul_of_nonneg_right (le_of_lt hu') dist_nonneg

end BKP.Tube.DiffeoAt
