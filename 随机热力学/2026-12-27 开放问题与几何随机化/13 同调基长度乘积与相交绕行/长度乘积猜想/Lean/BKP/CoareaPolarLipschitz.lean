module

public import BKP.CoareaPolarPush
public import BKP.CoareaPolarShortArc
public import BKP.TubeAnnulus

/-!
# 径向投影的局部长度估计

源图上的下界与目标领圈在赤道处的精确一阶度量结合。目标参数化只需局部可逆，
无须在整条领圈上单射。伸缩界在赤道上来自同一个跨界点对估计。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter BKP.Coarea
open BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical

namespace BKP.Tube.DiffeoAt

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  {U : Point → M} {p : Point}

theorem patch (h : DiffeoAt U p) :
    ∃ C : Patch M, p ∈ C.e.source ∧ U =ᶠ[𝓝 p] C.e := by
  obtain ⟨hs,e,he,heq,hi⟩ := h
  have hf : ContMDiffAt P J 1 e p :=
    (hs.of_le (by simp)).congr_of_eventuallyEq heq.symm
  have hb : ContMDiffAt J P 1 e.symm (e p) := heq.self_of_nhds ▸ hi.of_le (by simp)
  let W := {q : Point | ContMDiffAt P J 1 e q ∧ ContMDiffAt J P 1 e.symm (e q)}
  have hw : W ∈ 𝓝 p :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf).and
      (hf.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hb))
  refine ⟨⟨e.restr W,?_,?_⟩,⟨he,mem_interior_iff_mem_nhds.mpr hw⟩,heq⟩
  · intro z hz
    exact (show z ∈ W from interior_subset hz.2).1.contMDiffWithinAt
  · intro z hz
    have hz' : e.symm z ∈ W := interior_subset hz.2
    have hd := hz'.2
    rw [e.right_inv hz.1] at hd
    exact hd.contMDiffWithinAt

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]

set_option backward.isDefEq.respectTransparency false in
theorem freeze (h : DiffeoAt U p) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ z : Point × Point in 𝓝 (p,p),
      dist (U z.1) (U z.2) ≤ c * ‖mfderiv P J U p (z.1 - z.2)‖ := by
  obtain ⟨C,hp,he⟩ := h.patch
  obtain ⟨W,ho,hw,_,hd⟩ :=
    C.pullback.freezing p hp ⟨c,(zero_lt_one.trans hc).le⟩ hc
  have hs := ho.mem_nhds hw
  filter_upwards [prod_mem_nhds hs hs,prod_mem_nhds he he] with z hz hz'
  rw [show U z.1 = C.e z.1 from hz'.1,show U z.2 = C.e z.2 from hz'.2]
  have hn : ‖mfderiv P J U p (z.1-z.2)‖ = ‖mfderiv P J C.e p (z.1-z.2)‖ := by
    rw [he.mfderiv_eq]
    exact cast_norm he.self_of_nhds.symm _
  rw [hn,← Real.sqrt_sq (norm_nonneg _),C.square hp]
  exact (hd _ hz.1 _ hz.2).1

end BKP.Tube.DiffeoAt

namespace BKP.Coarea.Polar

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)

variable {M S : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [MetricSpace S] [ChartedSpace Plane S] [IsManifold J ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : S ↦ TangentSpace J x)]
  [IsRiemannianManifold J S]
  {C : Patch M} {p : Point} {ρ : M → S} {R : ℝ} {U : Point → S}

/-- U 只需在投影所得的单个赤道点附近是原曲面的坐标图。 -/
theorem Lower.push_stretch (h : Lower C R) (hp : 0 < rad p)
    (hp' : rad p ≤ 1) (hu : Tube.DiffeoAt U (push p))
    (hm : ∀ v : Point, ‖mfderiv P J U (push p) v‖ ^ 2 = R ^ 2 * sq v)
    (he : ∀ᶠ z in 𝓝 p, ρ (C.e z) = U (push z)) :
    Stretch C ρ p (weight (rad p)) := by
  intro c hc
  let b := Real.sqrt c
  have hb : 1 < b := by simpa [b] using Real.sqrt_lt_sqrt zero_le_one hc
  have hb₀ := zero_lt_one.trans hb
  have hbb : b ^ 2 = c := Real.sq_sqrt (zero_lt_one.trans hc).le
  have hfst : Tendsto Prod.fst (𝓝 (p,p)) (𝓝 p) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 (p,p)) (𝓝 p) := continuousAt_snd
  have hmap : Tendsto (fun z : Point × Point ↦ (push z.1,push z.2)) (𝓝 (p,p))
      (𝓝 (push p, push p)) :=
    ((continuousAt_push hp).tendsto.comp hfst).prodMk_nhds
      ((continuousAt_push hp).tendsto.comp hsnd)
  filter_upwards [hmap.eventually (hu.freeze hb),push_near hb hp, prod_mem_nhds he he]
    with z hdist hpush heq
  rw [show ρ (C.e z.1) = U (push z.1) from heq.1,
    show ρ (C.e z.2) = U (push z.2) from heq.2]
  apply hdist.trans
  have hs := h p hp' (z.1-z.2)
  have hh := (mul_nonneg (sq_nonneg _) (sq_nonneg' _)).trans hs
  have hw := weight_pos hp
  have hc₀ := zero_lt_one.trans hc
  apply le_of_sq_le_sq _ (by positivity)
  erw [mul_pow b, hm, mul_pow (c * _), Real.sq_sqrt hh]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpush (sq_nonneg _)) (sq_nonneg _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rw [show (c * weight (rad p)) ^ 2 * (factor R (rad p) ^ 2 * sq (z.1 - z.2)) =
    (c * (weight (rad p) * factor R (rad p))) ^ 2 * sq (z.1 - z.2) by ring,
    weight_scale hp hp',← hbb]
  exact le_of_eq (by ring)

/-- 底面部分无需球面因子，只用一个局部回投的拉回度量下界。 -/
theorem base_stretch (hu : Tube.DiffeoAt U p)
    (hm : ∀ v : Point, ‖mfderiv P J U p v‖ ^ 2 ≤ (C.form p).square v.1 v.2)
    (he : ∀ᶠ z in 𝓝 p, ρ (C.e z) = U z) : Stretch C ρ p 1 := by
  intro c hc
  filter_upwards [hu.freeze hc, prod_mem_nhds he he] with z hdist heq
  rw [show ρ (C.e z.1) = U z.1 from heq.1,show ρ (C.e z.2) = U z.2 from heq.2,mul_one]
  apply hdist.trans
  apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hc).le
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (hm _))).mpr (hm _)

end BKP.Coarea.Polar
