module
public import BKP.TubeAtlas
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# 连续黎曼二次型的光滑上逼近

纤维中的约束 g₀ ≤ g ≤ K g₀ 是凸的。先把一个中间倍数的张量在
局部平凡化中冻结，利用单位球面的紧性同时控制所有方向，再用光滑
分割统一选择。该论证不要求预先给定光滑背景度量。
-/

@[expose] public noncomputable section
open scoped Classical Real Topology ContDiff Bundle
open Set Filter Bundle Manifold Bornology
namespace BKP.Tube.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
local notation "J" => 𝓘(ℝ, Plane)
local notation "F" => Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]

abbrev V (x : X) := TangentSpace J x
abbrev Bil (x : X) := V x →L[ℝ] V x →L[ℝ] ℝ

variable [IsManifold J ∞ X]

abbrev tangent (x : X) := trivializationAt Plane (V (X := X)) x
abbrev bundle (x : X) := trivializationAt F (Bil (X := X)) x

def localForm (x : X) (c : F) (y : X) : Bil y := (bundle x).symm y c
def coords (x y : X) (L : Bil y) : F := (bundle x ⟨y,L⟩).2

lemma coords_apply (x y : X) (L : Bil y) (hy : y ∈ (tangent x).baseSet) (v w : Plane) :
    coords x y L v w = L ((tangent x).symmL ℝ y v) ((tangent x).symmL ℝ y w) := by
  rw [(tangent x).symmL_apply hy,(tangent x).symmL_apply hy]
  unfold coords bundle Bil V
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates Plane (TangentSpace J) (Plane →L[ℝ] ℝ)
    (fun y : X => TangentSpace J y →L[ℝ] ℝ) x y x y L v w = _
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp [tangent]

lemma local_coords (x : X) (c : F) {y : X} (hy : y ∈ (bundle x).baseSet) :
    coords x y (localForm x c y) = c := by
  unfold coords localForm
  have hp : (y,c) ∈ (bundle x).target := ⟨hy,mem_univ c⟩
  rw [(bundle x).mk_symm hy,(bundle x).apply_symm_apply hp]

lemma local_smooth (x : X) (c : F) :
    ContMDiffOn J ((J).prod 𝓘(ℝ,F)) ∞
      (fun y => TotalSpace.mk' F y (localForm x c y)) (bundle x).baseSet := by
  intro y hy
  apply ((bundle x).contMDiffWithinAt_section_iff (IB := J) _ hy).mpr
  apply contMDiffWithinAt_const.congr (fun _ ht => local_coords x c ht) (local_coords x c hy)

/-- 由一个连续且逐点正定的二次型给出比较包络。 -/
structure Field (X : Type*) [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X] where
  L : ∀ x : X, Bil x
  symm : ∀ x (v w : V x), L x v w = L x w v
  pos : ∀ x (v : V x), v ≠ 0 → 0 < L x v v
  cont : Continuous (fun p : TangentBundle J X => L p.proj p.snd p.snd)

lemma form_scale (L : F) (u : Plane) (r : ℝ) : L (r • u) (r • u) = r^2 * L u u := by
  rw [map_smul,map_smul]
  change r * (r * L u u) = _
  ring

lemma sphere_scale {u : Plane} (hu : u ≠ 0) : ∃ v ∈ Metric.sphere (0:Plane) 1, u = ‖u‖ • v := by
  refine ⟨‖u‖⁻¹ • u,?_,(smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u).symm⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

lemma unit_bounded (L : F) (hp : ∀ v, v ≠ 0 → 0 < L v v) :
    IsVonNBounded ℝ {v | L v v < 1} := by
  let K := Metric.sphere (0:Plane) 1
  have hn : K.Nonempty := by
    obtain ⟨u,hu⟩ := exists_ne (0:Plane)
    obtain ⟨v,hv,_⟩ := sphere_scale hu
    exact ⟨v,hv⟩
  have hc : Continuous (fun v : Plane => L v v) := by fun_prop
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0:Plane) 1).exists_isMinOn hn hc.continuousOn
  have hne : v ≠ 0 := by intro h; simp [h] at hv
  have hv' := hp v hne
  apply (NormedSpace.isVonNBounded_closedBall ℝ Plane (Real.sqrt (L v v)⁻¹)).subset
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hn' : u = 0
  · simp [hn']
  obtain ⟨w,hw,he⟩ := sphere_scale hn'
  have h₁ : L v v ≤ L w w := hm hw
  have h₂ : ‖u‖ ^ 2 * L w w < 1 := by
    rw [← form_scale,← he]
    exact hu
  apply Real.le_sqrt_of_sq_le
  rw [← one_div,le_div_iff₀ hv']
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans h₂.le

lemma tangent_ne_zero (x : X) {v : Plane} (hv : v ≠ 0) :
    (tangent x).symmL ℝ x v ≠ 0 := by
  intro h
  apply hv
  have he := (tangent x).continuousLinearMapAt_symmL
    (FiberBundle.mem_baseSet_trivializationAt' x) v (R := ℝ)
  rwa [h,map_zero,eq_comm] at he

lemma fiber_bounded (x : X) (L : Bil x) (hp : ∀ v, v ≠ 0 → 0 < L v v) :
    IsVonNBounded ℝ {v | L v v < 1} := by
  have hx : x ∈ (tangent x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hb := unit_bounded (coords x x L) (by
    intro v hv
    rw [coords_apply _ _ _ hx]
    exact hp _ (tangent_ne_zero _ hv))
  apply (hb.image ((tangent x).symmL ℝ x)).subset
  intro v hv
  refine ⟨(tangent x).continuousLinearMapAt ℝ x v,?_,
    (tangent x).symmL_continuousLinearMapAt hx v⟩
  change coords x x L _ _ < _
  rw [coords_apply _ _ _ hx,(tangent x).symmL_continuousLinearMapAt hx]
  exact hv

lemma scalar_between {a k : ℝ} (ha : 0 < a) (hk : 1 < k) :
    a < ((1+k)/2) * a ∧ ((1+k)/2) * a < k * a := by
  constructor <;> nlinarith only [mul_pos (sub_pos.mpr hk) ha]

set_option maxHeartbeats 180000 in
lemma freeze_ratio {Y : Type*} [TopologicalSpace Y] (x : Y) (Q : Y → F)
    (hc : ∀ v, ContinuousAt (fun p : Y × Plane => Q p.1 p.2 p.2) (x,v))
    (hp : ∀ v, v ≠ 0 → 0 < Q x v v) {k : ℝ} (hk : 1 < k) :
    ∀ᶠ y in 𝓝 x, ∀ v, Q y v v ≤ ((1+k)/2)*(Q x v v) ∧
      ((1+k)/2)*(Q x v v) ≤ k*Q y v v := by
  let D := {p : Y × Plane | Q p.1 p.2 p.2 < ((1+k)/2)*Q x p.2 p.2 ∧
             ((1+k)/2)*Q x p.2 p.2 < k*Q p.1 p.2 p.2}
  have hsub : {x} ×ˢ Metric.sphere (0:Plane) 1 ⊆ interior D := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    change y = x at hy
    subst y
    have hv' := hp v (by intro h; simp [h] at hv)
    have ha := hc v
    have hb : ContinuousAt (fun p : Y × Plane => ((1+k)/2)*Q x p.2 p.2) (x,v) := by
      fun_prop
    have hd : ContinuousAt (fun p : Y × Plane => k*Q p.1 p.2 p.2) (x,v) :=
      continuousAt_const.mul ha
    apply mem_interior_iff_mem_nhds.mpr
    have hs := scalar_between hv' hk
    have h' := ha.tendsto.eventually_lt hb.tendsto hs.1
    have h'' := hb.tendsto.eventually_lt hd.tendsto hs.2
    exact h'.and h''
  obtain ⟨U,W,hu,_,hx,hw,hd⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:Plane) 1) isOpen_interior hsub
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy v
  by_cases hn : v = 0
  · simp [hn]
  obtain ⟨w,hw',he⟩ := sphere_scale hn
  have hm : (y,w) ∈ interior D := hd ⟨hy,hw hw'⟩
  have hr : (y,w) ∈ D := interior_subset hm
  have ⟨h₁,h₂⟩ : Q y w w < ((1+k)/2)*Q x w w ∧
      ((1+k)/2)*Q x w w < k*Q y w w := hr
  rw [he,form_scale (Q y) w ‖v‖,form_scale (Q x) w ‖v‖,mul_left_comm ((1+k)/2),mul_left_comm k]
  exact ⟨mul_le_mul_of_nonneg_left h₁.le (sq_nonneg _),
    mul_le_mul_of_nonneg_left h₂.le (sq_nonneg _)⟩

namespace Field
variable (G : Field X)

lemma local_cont (x : X) (v : Plane) :
    ContinuousAt (fun p : X × Plane => coords x p.1 (G.L p.1) p.2 p.2) (x,v) := by
  have hx : x ∈ (tangent x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hy := (tangent x).open_baseSet.mem_nhds hx
  have ha := (tangent x).continuousOn_symm.continuousAt
    (prod_mem_nhds hy (univ_mem : (univ : Set Plane) ∈ 𝓝 v))
  apply (G.cont.continuousAt.comp ha).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds hy] with p hp
  rw [coords_apply _ _ _ hp,(tangent x).symmL_apply hp]
  rfl

def acceptable (k : ℝ) (x : X) : Set (Bil x) :=
  {L | (∀ u v, L u v = L v u) ∧ ∀ v, G.L x v v ≤ L v v ∧ L v v ≤ k * G.L x v v}

lemma convex (k : ℝ) (x : X) : Convex ℝ (G.acceptable k x) := by
  intro L hL N hN a b ha hb hab
  constructor
  · intro v w
    change a * L v w + b * N v w = a * L w v + b * N w v
    rw [hL.1,hN.1]
  · intro v
    change G.L x v v ≤ a * L v v + b * N v v ∧ a * L v v + b * N v v ≤ k * G.L x v v
    constructor
    · exact le_trans (by rw [← add_mul,hab,one_mul])
        (add_le_add (mul_le_mul_of_nonneg_left (hL.2 v).1 ha)
          (mul_le_mul_of_nonneg_left (hN.2 v).1 hb))
    · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hL.2 v).2 ha)
          (mul_le_mul_of_nonneg_left (hN.2 v).2 hb)) (by rw [← add_mul,hab,one_mul])

lemma local_fit {k : ℝ} (hk : 1 < k) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ f : ∀ y : X, Bil y,
      ContMDiffOn J ((J).prod 𝓘(ℝ,F)) ∞ (fun y => TotalSpace.mk' F y (f y)) U ∧
      ∀ y ∈ U, f y ∈ G.acceptable k y := by
  have hx : x ∈ (tangent x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hb : x ∈ (bundle x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let Q := fun y => coords x y (G.L y)
  let c : F := ((1+k)/2) • Q x
  have hf := freeze_ratio x Q (G.local_cont x) (by
    intro v hv
    unfold Q
    rw [coords_apply _ _ _ hx]
    exact G.pos _ _ (tangent_ne_zero _ hv)) hk
  let U := (bundle x).baseSet ∩ {y | localForm x c y ∈ G.acceptable k y}
  refine ⟨U,?_,localForm x c,(local_smooth x c).mono inter_subset_left,fun _ h => h.2⟩
  filter_upwards [(tangent x).open_baseSet.mem_nhds hx,(bundle x).open_baseSet.mem_nhds hb,hf]
    with y hy hz hr
  let e := (tangent x).continuousLinearMapAt ℝ y
  have he : ∀ L : Bil y, ∀ u v, coords x y L (e u) (e v) = L u v := by
    intro L u v
    unfold e
    rw [coords_apply _ _ _ hy,(tangent x).symmL_continuousLinearMapAt hy,
      (tangent x).symmL_continuousLinearMapAt hy]
  refine ⟨hz,?_,?_⟩
  · intro v w
    rw [← he _ v w,← he _ w v,local_coords _ _ hz]
    change ((1+k)/2) * coords x x (G.L x) (e v) (e w) =
      ((1+k)/2) * coords x x (G.L x) (e w) (e v)
    rw [coords_apply _ _ _ hx,coords_apply _ _ _ hx,G.symm]
  · intro v
    rw [← he _ v v,← he (localForm x c y) v v,local_coords _ _ hz]
    exact hr (e v)

/-- 任意乘性余量内的光滑上逼近，保持所有切向量的双边界。 -/
theorem smooth [SigmaCompactSpace X] [T2Space X] {k : ℝ} (hk : 1 < k) :
    ∃ g : Bundle.ContMDiffRiemannianMetric J ∞ Plane (fun x : X => TangentSpace J x),
      ∀ x v, G.L x v v ≤ g.inner x v v ∧ g.inner x v v ≤ k * G.L x v v := by
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local J (n := ⊤)
    (F_fiber := F) (Bil (X := X)) (G.acceptable k) (G.convex k) (G.local_fit hk)
  have hp (x : X) (v : V x) (h : v ≠ 0) : 0 < s x v v :=
    (G.pos _ v h).trans_le ((hs x).2 v).1
  exact ⟨⟨s,fun x => (hs x).1,hp,fun x => fiber_bounded x (s x) (hp x),s.contMDiff⟩,
    fun x => (hs x).2⟩

end Field
end BKP.Tube.Smoothing
