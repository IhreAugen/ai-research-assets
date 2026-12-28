module
public import BKP.TubePullback
public import BKP.TubeSmoothForm

/-!
# 拼接参考张量与构造光滑比较度量

帽内与原面的切向量长度平方分别连续。赤道上两者都是以弧长、单位法向为
正交标架的同一个二次型，故拼接给出连续正定张量。对其作单侧光滑上逼近。
-/

@[expose] public noncomputable section
open scoped Classical Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open Topology BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000

namespace System
variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [smooth : IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

def surfaceSq (p : TangentBundle J₀ M) := ‖p.snd‖^2

omit [IsRiemannianManifold J₀ M] in
lemma surfaceSq_cont : Continuous (surfaceSq (M := M)) := by
  let _ : IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J₀ x) := by
    obtain ⟨g,hg,h'⟩ := smooth.exists_contMDiff
    exact ⟨g,hg.continuous,h'⟩
  change Continuous (fun p : TangentBundle J₀ M => ‖p.snd‖^2)
  simp only [← real_inner_self_eq_norm_sq]
  exact Continuous.inner_bundle (F := Plane) (E := fun x : M => TangentSpace J₀ x)
    (b := fun p : TangentBundle J₀ M => p.proj) (v := fun p => p.snd) (w := fun p => p.snd)
    continuous_id continuous_id

def capSq (a : S.Side) (p : TangentBundle J₂ Point) :=
  S.conformal a p.proj ^ 2 * Polar.sq p.snd

omit [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M] smooth in
lemma capSq_cont (a : S.Side) : Continuous (S.capSq a) := by
  have h : Continuous (fun p : Point × Point => S.conformal a p.1 ^ 2 * Polar.sq p.2) := by
    have hd : ∀ p : Point × Point, 1 + Polar.sq p.1 ≠ 0 := by
      intro p
      unfold Polar.sq
      positivity
    unfold conformal Polar.sq
    fun_prop (disch := exact hd)
  have h' : Continuous (fun p : TangentBundle J₂ Point => (p.proj,(p.snd : Point))) :=
    (tangentBundleModelSpaceHomeomorph J₂).continuous
  have hc := h.comp h'
  exact hc

def annSq (a : S.Side) (p : TangentBundle J₂ Point) :=
  surfaceSq (tangentMap J₂ J₀ (S.ann a) p)

lemma capSq_annSq (h : S.Framed) (a : S.Side) (p : TangentBundle J₂ Point)
    (hr : rad p.proj = 1) : S.capSq a p = S.annSq a p :=
  (S.ann_match h a hr p.snd).symm

lemma annSq_cont (a : S.Side) (p : TangentBundle J₂ Point) (hr : rad p.proj = 1) :
    ContinuousAt (S.annSq a) p := by
  have hs := S.ann_diffeo a (p := p.proj) (by rw [hr]; norm_num)
    (by simpa [hr] using S.pos)
  exact surfaceSq_cont.continuousAt.comp
    (hs.1.continuousAt_tangentMap (x₀ := p) (by simp))

def stitchedSq (a : S.Side) (p : TangentBundle J₂ Point) : ℝ :=
  if rad p.proj ≤ 1 then S.capSq a p else S.annSq a p

lemma stitchedSq_cont (h : S.Framed) (a : S.Side) (p : TangentBundle J₂ Point)
    (hr : rad p.proj ≤ 1) : ContinuousAt (S.stitchedSq a) p := by
  have hc := (S.capSq_cont a).continuousAt (x := p)
  rcases hr.eq_or_lt with he | hl
  · have hf := (S.annSq_cont a p he).tendsto
    rw [← S.capSq_annSq h a p he] at hf
    unfold ContinuousAt stitchedSq
    rw [ite_eq_left he.le]
    intro U hU
    change {q | (if rad q.proj ≤ 1 then S.capSq a q else S.annSq a q) ∈ U} ∈ 𝓝 p
    have h₁ : {q | S.capSq a q ∈ U} ∈ 𝓝 p := hc.tendsto hU
    have h₂ : {q | S.annSq a q ∈ U} ∈ 𝓝 p := hf hU
    filter_upwards [h₁,h₂] with q hq hq'
    split
    · exact hq
    · exact hq'
  · have hr' := rad_cont.comp (FiberBundle.continuous_proj Point (TangentSpace J₂ (M := Point)))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hr'.continuousAt.eventually (gt_mem_nhds hl)] with q hq
    exact ite_eq_left (le_of_lt hq)

variable [Nonempty M]

lemma overlap_back (a : S.Side) {y : S.Capped} (hy : y ∈ (S.attach_chart a).target)
    (hs : (S.attach_chart a).symm y ∈ S.shell a) :
    S.fromSurface.symm =ᶠ[𝓝 y] S.ann a ∘ (S.attach_chart a).symm := by
  have hc := (S.attach_chart a).symm.continuousAt hy
  filter_upwards [(S.attach_chart a).open_target.mem_nhds hy,
    hc.preimage_mem_nhds ((S.shell_open a).mem_nhds hs)] with z hz hr
  have he := S.overlap a hr
  rw [(S.attach_chart a).right_inv hz] at he
  exact he

def referenceSq (q : TangentBundle J₀ S.Capped) := S.reference q.proj q.snd q.snd

lemma chart_reference (a : S.Side) (q : TangentBundle J₀ S.Capped)
    (hy : q.proj ∈ (S.attach_chart a).target) :
    S.referenceSq q = S.stitchedSq a (tangentMap J₀ J₂ (S.attach_chart a).symm q) := by
  have hp : (S.attach_chart a).symm q.proj ∈ S.patch a := (S.attach_chart a).map_target hy
  have hu := (S.attach_chart a).right_inv hy
  unfold referenceSq stitchedSq
  rcases S.cases_patch a hp with hr | hs
  · have he := S.reference_on_cap a hr
    rw [hu] at he
    rw [ite_eq_left (show rad (tangentMap J₀ J₂ (S.attach_chart a).symm q).proj ≤ 1 from hr),
      he,S.capL_apply]
    rfl
  · have h₀ : q.proj ∈ S.fromSurface.target := by
      rw [S.from_surface_target]
      have he := (S.attach_in_base_iff a hp).mpr hs
      rw [← S.attach_chart_apply,hu] at he
      exact he
    have hr : 1 < rad ((S.attach_chart a).symm q.proj) := (S.height_pos _).mp hs.1
    have hd := S.overlap_back a hy hs
    have h₁ := ((S.shell_regular a hs).1).mdifferentiableAt (by simp)
    have h₂ := ((S.attach_smooth_symm a).contMDiffAt
      ((S.attach_chart a).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [ite_eq_right (show ¬ rad (tangentMap J₀ J₂ (S.attach_chart a).symm q).proj ≤ 1
      from not_le.mpr hr),S.reference_on_body h₀,S.bodyL_apply,hd.mfderiv_eq,
      mfderiv_comp q.proj h₁ h₂]
    exact congrArg (fun t : ℝ => t^2) (cast_norm hd.self_of_nhds.symm
      (mfderiv J₂ J₀ (S.ann a) ((S.attach_chart a).symm q.proj)
        (mfderiv J₀ J₂ (S.attach_chart a).symm q.proj q.snd)))

lemma continuous_reference (h : S.Framed) : Continuous S.referenceSq := by
  have hpi := FiberBundle.continuous_proj Plane (TangentSpace J₀ (M := S.Capped))
  rw [continuous_iff_continuousAt]
  rintro ⟨y,v⟩
  cases y with
  | base x =>
    let q : TangentBundle J₀ S.Capped := ⟨Capped.base x,v⟩
    have hy : q.proj ∈ S.fromSurface.target := by
      rw [S.from_surface_target]
      exact mem_range_self x
    have hu := S.fromSurface.open_target.mem_nhds hy
    have ht := (S.surface_smooth_symm.contMDiffAt hu).continuousAt_tangentMap
      (x₀ := q) (by simp)
    have hc := surfaceSq_cont.continuousAt.comp ht
    apply hc.congr_of_eventuallyEq
    filter_upwards [hpi.continuousAt.preimage_mem_nhds hu] with p hp
    unfold referenceSq
    rw [S.reference_on_body hp,S.bodyL_apply]
    rfl
  | disk a p =>
    let q : TangentBundle J₀ S.Capped := ⟨Capped.disk a p,v⟩
    have hy : q.proj ∈ (S.attach_chart a).target := S.disk_target a p
    have hu := (S.attach_chart a).open_target.mem_nhds hy
    have ht := ((S.attach_smooth_symm a).contMDiffAt hu).continuousAt_tangentMap
      (x₀ := q) (by simp)
    have hr : rad (tangentMap J₀ J₂ (S.attach_chart a).symm q).proj ≤ 1 := by
      change rad ((S.attach_chart a).symm (Capped.disk a p)) ≤ 1
      have he : Capped.disk a p = S.attach_chart a p.val := (S.attach_disk a p.val p.property).symm
      rw [he,(S.attach_chart a).left_inv (S.patch_mem a p.property)]
      exact p.property
    apply ((S.stitchedSq_cont h a _ hr).comp ht).congr_of_eventuallyEq
    filter_upwards [hpi.continuousAt.preimage_mem_nhds hu] with w hw
    exact S.chart_reference a w hw

/-- 沿赤道逐点拼合的连续张量。 -/
def referenceField (h : S.Framed) : Smoothing.Field S.Capped where
  L := S.reference
  symm := S.reference_symm
  pos := S.reference_pos
  cont := S.continuous_reference h

variable [CompactSpace M]

/-- 封帽曲面上存在光滑比较度量，切向量长度平方至多增大 5%。 -/
theorem comparison_exists (h : S.Framed) : Nonempty S.Comparison := by
  obtain ⟨g,hg⟩ := (S.referenceField h).smooth (k := 21/20) (by norm_num)
  let _ : RiemannianBundle (fun x : S.Capped => TangentSpace J₀ x) := ⟨g.toRiemannianMetric⟩
  have hc (y : S.Capped) (v : TangentSpace J₀ y) :
      S.reference y v v ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ 21/20 * S.reference y v v := by
    rw [← real_inner_self_eq_norm_sq]
    exact hg y v
  refine ⟨g,?_,?_⟩
  · intro x hx v
    have H := hc _ (mfderiv J₀ J₀ S.fromSurface x v)
    have He := S.reference_body x hx v
    dsimp only at He
    rw [He] at H
    exact H
  · intro a p hp v
    have H := hc _ (mfderiv J₂ J₀ (S.attach a) p v)
    have He := S.reference_cap a p hp v
    dsimp only at He
    rw [He] at H
    exact H

/-- 任选上述光滑比较张量，配合 Comparison.metric 给出内在距离。 -/
def metricData (h : S.Framed) : S.Comparison := Classical.choice (S.comparison_exists h)

end System
end BKP.Tube
