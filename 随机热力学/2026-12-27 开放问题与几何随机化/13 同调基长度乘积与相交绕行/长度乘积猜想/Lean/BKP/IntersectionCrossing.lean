module

public import BKP.ActualSeam
public import BKP.TubeRim
public import BKP.Area

/-!
# 实际管带中的法向横弧及其长度

沿半径从正值 u 线性走到 −u，端点正好是两侧边界匹配点向内推移后的像。
用中心点附近的光滑坐标证明实际弧长为 O(u)，对有限缝组可以统一选取 u。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical


local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  {u : ℝ}

/-- 在展开管带中选择的法向线段，保留原来的正负侧约定。 -/
def crossCoord (u : ℝ) (t : I) : ℝ := u * (1 - 2 * (t:ℝ))

lemma radial_bound (hu : 0 < u) (t : I) : |crossCoord u t| ≤ u := by
  rw [crossCoord,abs_mul,abs_of_pos hu]
  apply mul_le_of_le_one_right hu.le
  rw [abs_le]
  constructor <;> linarith [t.property.1,t.property.2]

lemma radial_dist (hu : 0 < u) (s t : I) :
    dist ((0:ℝ),crossCoord u s) ((0:ℝ),crossCoord u t) = 2*u * dist s t := by
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,Subtype.dist_eq,Real.dist_eq,
    show crossCoord u s - crossCoord u t = -(2*u) * ((s:ℝ) - (t:ℝ)) by unfold crossCoord; ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*u)]

lemma rim_front (i : ↥A) (u : ℝ) :
    S.rim (S.front i) (0,u) = (S.band i).U (0,u) := by
  simp [rim,turnMap,param,front,dir]

lemma rim_back (i : ↥A) (hi : (S.band i).sign = 1) (u : ℝ) :
    S.rim (S.back i hi) (0,u) = (S.band i).U (0,-u) := by
  simp [rim,turnMap,param,back,dir]

def normalArc (i : ↥A) (hi : (S.band i).sign = 1) (hu : u ∈ Ioo 0 S.width) :
    Path (S.rim (S.front i) (0,u)) (S.rim (S.back i hi) (0,u)) where
  toFun t := (S.band i).U (0,crossCoord u t)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : |crossCoord u t| < (S.band i).width := (radial_bound hu.1 t).trans_lt (hu.2.trans (S.small i))
    exact ((S.band i).diffeo (0,crossCoord u t) h).1.continuousAt.comp
      (f := fun t : I => ((0:ℝ),crossCoord u t)) (by unfold crossCoord; fun_prop)
  source' := by simp [crossCoord,S.rim_front]
  target' := by
    rw [S.rim_back]
    rw [show crossCoord u 1 = -u by simp [crossCoord]; ring]

lemma normalArc_apply (i : ↥A) (hi : (S.band i).sign = 1) (hu : u ∈ Ioo 0 S.width) (t : I) :
    (S.normalArc i hi hu) t = (S.band i).U (0,crossCoord u t) := rfl

lemma normalArc_zone (i : ↥A) (hi : (S.band i).sign = 1) (hu : u ∈ Ioo 0 S.width) :
    Set.range (S.normalArc i hi hu) ⊆ S.zone i := by
  rintro _ ⟨t,rfl⟩
  exact ⟨(0,crossCoord u t),(radial_bound hu.1 t).trans_lt hu.2,rfl⟩

/-- 参数原点附近管带的有限 Lipschitz 上界。这里只用一阶光滑性。 -/
theorem band_lipschitz (i : ↥A) :
    ∃ K : ℝ≥0, ∃ δ > 0, LipschitzOnWith K (S.band i).U (ball (0,0) δ) := by
  let U := (S.band i).U
  let x := U (0,0)
  let e := extChartAt J x
  have hs : x ∈ (chartAt Plane x).source := mem_chart_source _ _
  have hd : ContMDiffAt J J 1 e x := contMDiffAt_extChartAt' hs
  have hu : ContMDiffAt P J 1 U (0,0) := (S.band i).smooth 0
  have h : ContDiffAt ℝ 1 (e ∘ U) (0,0) := (hd.comp _ hu).contDiffAt
  obtain ⟨K,W,hW,hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨r,L,hr,hL,_⟩ := chart_patch x
  have he : e.source ∈ 𝓝 x := by simpa [e] using chart_source_mem_nhds Plane x
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (inter_mem
    (hu.continuousAt.preimage_mem_nhds he) (h.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (e x) hr))))
  refine ⟨L*K,δ,hδ,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  obtain ⟨hp₀,hp₁,hp₂⟩ := hsub hp
  obtain ⟨hq₀,hq₁,hq₂⟩ := hsub hq
  have h₀ := hL.dist_le_mul _ hp₂ _ hq₂
  change dist (e.symm (e (U p))) (e.symm (e (U q))) ≤ _ at h₀
  rw [e.left_inv hp₁,e.left_inv hq₁] at h₀
  rw [NNReal.coe_mul,mul_assoc]
  exact h₀.trans (mul_le_mul_of_nonneg_left (hK.dist_le_mul _ hp₀ _ hq₀) L.coe_nonneg)

/-- 每条缝的固定线性费用，端点间距仅作选取参数之用。 -/
theorem normalArc_bound (i : ↥A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ (hi : (S.band i).sign = 1)
      (hu : u ∈ Ioo 0 S.width), (S.normalArc i hi hu).length ≤ ENNReal.ofReal (K * u) := by
  obtain ⟨K,δ,hδ,hK⟩ := S.band_lipschitz i
  refine ⟨(K:ℝ)*2,by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with u hu' hi hu
  have hm (t : I) : ((0:ℝ),crossCoord u t) ∈ ball ((0:ℝ),(0:ℝ)) δ := by
    rw [mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,sub_zero]
    exact (radial_bound hu.1 t).trans_lt hu'
  apply Geodesic.Speed.length _ (mul_nonneg (by positivity) hu.1.le)
  intro s t
  apply (hK.dist_le_mul _ (hm s) _ (hm t)).trans
  rw [radial_dist hu.1]
  exact le_of_eq (by ring)

/-- 有限族共享同一个推移量，所有横弧都在指定的预算以内。 -/
theorem normalArc_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ hu : u ∈ Ioo 0 S.width,
      ∀ (i : ↥A) (hi : (S.band i).sign = 1),
        (S.normalArc i hi hu).length ≤ ENNReal.ofReal η := by
  have h (i : ↥A) : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ (hi : (S.band i).sign = 1)
      (hu : u ∈ Ioo 0 S.width), (S.normalArc i hi hu).length ≤ ENNReal.ofReal η := by
    obtain ⟨K,_,hK⟩ := S.normalArc_bound i
    have ht : Tendsto (fun u : ℝ => K*u) (𝓝[>] 0) (𝓝 (K * 0)) :=
      continuousWithinAt_const.mul continuousWithinAt_id
    filter_upwards [hK,ht.eventually (gt_mem_nhds (by simpa using hη : K * 0 < η))]
      with u hu he hi hw
    exact (hu hi hw).trans (ENNReal.ofReal_le_ofReal (le_of_lt he))
  filter_upwards [eventually_all.mpr h,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds S.pos)] with u hu h₀ h₁
  exact ⟨⟨h₀,h₁⟩, fun i hi => hu i hi _⟩

/-- 对任意趋于零的正推移族，法向横弧的实际长度趋于零。 -/
theorem normalArc_tendsto (i : ↥A) (hi : (S.band i).sign = 1)
    {α : Type*} {l : Filter α} {w : α → ℝ} (hw : ∀ a, w a ∈ Ioo 0 S.width)
    (ht : Tendsto w l (𝓝 0)) :
    Tendsto (fun a => (S.normalArc i hi (hw a)).length) l (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := S.normalArc_bound i
  have ht' : Tendsto w l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall (fun a => (hw a).1)⟩
  have hb : Tendsto (fun a => ENNReal.ofReal (K * w a)) l (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := K)).mul ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ≥0∞))) hb (Eventually.of_forall (fun _ => bot_le)) ?_
  exact (ht'.eventually hK).mono fun a ha => ha hi (hw a)

end BKP.Tube.System
