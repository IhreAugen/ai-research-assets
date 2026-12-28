module

public import BKP.CoareaPolarChoices
public import BKP.TubeVolume

/-!
# 正向半平面图的换坐标

在有向曲面上，法向坐标增加指向内侧。边界方向由面积形式和法向共同确定。
两张正向图之间的微分在边界上呈三角形。法向系数不负，行列式为正，
因而切向系数也为正。这个检验只在普通弧点上进行。
-/

@[expose] public noncomputable section

open Set Filter Function Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

structure Orientation (vol : TopForm X) : Prop where
  ne : ∀ x, vol x ≠ 0
  cont : Continuous (sectionOf vol)

def jac (D : Point →L[ℝ] Point) : ℝ :=
  (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2

omit [IsManifold J ∞ X] in
theorem area_jac (vol : TopForm X) {g : Point → X} {f : Point → Point}
    {p : Point} {D : Point →L[ℝ] Point} (hg : ContMDiffAt P J 1 g (f p))
    (hf : HasFDerivAt f D p) :
    AreaForm.density vol (g ∘ f) p = jac D * AreaForm.density vol g (f p) := by
  let L : Point →ₗ[ℝ] TangentSpace J (g (f p)) := (mfderiv P J g (f p)).toLinearMap
  let w := (vol (g (f p))).toAlternatingMap
  let A (u v : Point) := w ![L u,L v]
  have h₁ (u v : Point) :
      A u v = u.1 * A (1,0) v + u.2 * A (0,1) v := by
    have he : L u = u.1 • L (1,0) + u.2 • L (0,1) := by
      rw [← L.map_smul,← L.map_smul,← L.map_add]
      exact congrArg L (by ext <;> simp)
    show w ![L u,L v] = _
    rw [he,AlternatingMap.map_vecCons_add,AlternatingMap.map_vecCons_smul,
      AlternatingMap.map_vecCons_smul]
    rfl
  have hz (u : Point) : A u u = 0 :=
    w.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hflip (u v : Point) : A u v = -A v u := by
    have he : ![L u,L v] = ![L v,L u] ∘ Equiv.swap (0:Fin 2) 1 := by
      funext i
      fin_cases i <;> simp
    exact (congrArg w he).trans (w.map_swap _ (by decide))
  have hd (u v : Point) : A u v = (u.1 * v.2 - v.1 * u.2) * A (1,0) (0,1) := by
    rw [h₁ u v,hflip (1,0) v,hflip (0,1) v,h₁ v (1,0),h₁ v (0,1),hz,hz,hflip (0,1) (1,0)]
    ring
  have he (v : Fin 2 → Point) : w (fun i ↦ L (v i)) = A (v 0) (v 1) := by
    apply congrArg w
    funext i
    fin_cases i <;> rfl
  unfold AreaForm.density
  rw [mfderiv_comp p (hg.mdifferentiableAt one_ne_zero) hf.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,hf.fderiv]
  exact (he (D ∘ axes)).trans ((hd (D (1,0)) (D (0,1))).trans
    (congrArg (jac D * ·) (he axes).symm))


/-- 光滑点上的一阶检验。需要的正号只在边界上检查。 -/
def Positive (vol : TopForm X) (e : OpenPartialHomeomorph X Point) (x : X) : Prop :=
  ContMDiffAt J P 1 e x ∧ ContMDiffAt P J 1 e.symm (e x) ∧
    0 < AreaForm.density vol e.symm (e x)

/-- 中心点可为角点。其他边界点上要求坐标满足一阶正向条件。 -/
structure Frame (vol : TopForm X) (U : Set X) (x : X) extends HalfChart U x where
  regular : ∀ y ∈ e.source, y ∈ frontier U → y ≠ x → Positive vol e y

omit [IsManifold J ∞ X] in
theorem change_positive {e d : OpenPartialHomeomorph X Point}
    (he : y ∈ e.source) (hd : y ∈ d.source) (ha : Positive vol e y) (hb : Positive vol d y) :
    let f := d ∘ e.symm
    DifferentiableAt ℝ f (e y) ∧ 0 < jac (fderiv ℝ f (e y)) := by
  let f := d ∘ e.symm
  have hf : f (e y) = d y := congrArg d (e.left_inv he)
  have hh : ContMDiffAt J P 1 d (e.symm (e y)) := by rw [e.left_inv he]; exact hb.1
  have hc : DifferentiableAt ℝ f (e y) := (hh.comp _ ha.2.1).contDiffAt.differentiableAt one_ne_zero
  have heq : d.symm ∘ f =ᶠ[𝓝 (e y)] e.symm := by
    have hu : d.source ∈ 𝓝 (e.symm (e y)) := by rw [e.left_inv he]; exact d.open_source.mem_nhds hd
    filter_upwards [(e.symm.continuousAt (e.map_source he)).preimage_mem_nhds hu] with z hz
    exact d.left_inv hz
  have hp : ContMDiffAt P J 1 d.symm (f (e y)) := by rw [hf]; exact hb.2.1
  have hv := area_jac vol hp hc.hasFDerivAt
  rw [density_congr vol heq,hf] at hv
  exact ⟨hc,pos_of_mul_pos_left (ha.2.2.trans_eq hv) hb.2.2.le⟩

theorem tangent_increasing {f : Point → Point} {p : Point} (hd : DifferentiableAt ℝ f p)
    (hp : p.1 = 0) (hz : (f p).1 = 0)
    (h : ∀ᶠ q in 𝓝 p, (q.1 = 0 → (f q).1 = 0) ∧ (0 < q.1 → 0 < (f q).1))
    (hj : 0 < jac (fderiv ℝ f p)) :
    ∀ᶠ t in 𝓝 p.2, (p.2 < t → (f p).2 < (f (0,t)).2) ∧
      (t < p.2 → (f (0,t)).2 < (f p).2) := by
  let D := fderiv ℝ f p
  let u (s : ℝ) : Point := (s,p.2)
  let v (s : ℝ) : Point := (0,s)
  have hu : HasDerivAt u (1,0) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hv : HasDerivAt v (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have eq : (0,p.2) = p := Prod.ext hp.symm rfl
  have hD : HasFDerivAt f D (0,p.2) := eq.symm ▸ hd.hasFDerivAt
  have hu' : HasDerivAt (f ∘ u) (D (1,0)) 0 := hD.comp_hasDerivAt 0 hu
  have hv' : HasDerivAt (f ∘ v) (D (0,1)) p.2 := hD.comp_hasDerivAt p.2 hv
  have h' : ∀ᶠ q in 𝓝 ((0,p.2):Point), (q.1 = 0 → (f q).1 = 0) ∧
      (0 < q.1 → 0 < (f q).1) := by rwa [eq]
  have hx : HasDerivAt (fun t ↦ (f (u t)).1) (D (1,0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hu'
  have hy : HasDerivAt (fun t ↦ (f (v t)).1) (D (0,1)).1 p.2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hv'
  have hx' : HasDerivAt (fun t ↦ (f (v t)).2) (D (0,1)).2 p.2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hv'
  have h₀ : 0 ≤ (D (1,0)).1 := by
    by_contra! he
    have ht := Potential.Signed.bit_pos_deriv (g := fun t ↦ -(f (u t)).1)
      (by simp [u,eq,hz]) hx.neg (neg_pos.mpr he)
    obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds
        ((hu.continuousAt.eventually h').and ht)) self_mem_nhdsWithin :
        _ ∩ Ioi 0 ∈ 𝓝[>] (0:ℝ))
    exact (ht.2 ht'').not_gt (neg_pos.mp (ht'.2 ht''))
  have h₁ : (D (0,1)).1 = 0 :=
    (hy.congr_of_eventuallyEq (f₁ := fun _ ↦ (0:ℝ)) ((hv.continuousAt.eventually h').mono
      (fun _ he ↦ (he.1 rfl).symm))).unique (hasDerivAt_const _ _)
  have h₂ : 0 < (D (0,1)).2 := by
    change 0 < (D _).1 * (D _).2 - (D (0,1)).1 * (D _).2 at hj
    rw [h₁,zero_mul,sub_zero] at hj
    exact pos_of_mul_pos_right hj h₀
  have ht := Potential.Signed.bit_pos_deriv (g := fun t ↦ (f (v t)).2 - (f p).2)
    (by simp [v,eq]) (hx'.sub_const _) h₂
  exact ht.mono fun _ he ↦ ⟨fun h ↦ sub_pos.mp (he.2 h),fun h ↦ sub_neg.mp (he.1 h)⟩


omit [IsManifold J ∞ X] [ChartedSpace Plane X] in
theorem same_frontier (h : U =ᶠ[𝓝 z] V) : frontier U =ᶠ[𝓝 z] frontier V := by
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp h
  have he : U ∩ W = V ∩ W := by
    ext y
    exact and_congr_left (fun hy ↦ hw hy)
  filter_upwards [ho.mem_nhds hm] with y hy
  rw [frontier_agree (U := U) ho hy,frontier_agree (U := V) ho hy,he]

omit [IsManifold J ∞ X] in
/-- 在正向图的公共普通点附近，切向坐标的升降方向相同。 -/
theorem compare {a b : X} (A : Frame vol U a) (B : Frame vol V b)
    (hu : IsOpen U) (hv : IsOpen V) (h : U =ᶠ[𝓝 z] V) (hz : z ∈ frontier U)
    (ha : z ∈ A.e.source) (hb : z ∈ B.e.source) (hne : z ≠ a) (hne' : z ≠ b) :
    ∀ᶠ y in 𝓝 z, y ∈ frontier U →
      ((A.e z).2 < (A.e y).2 → (B.e z).2 < (B.e y).2) ∧
      ((A.e y).2 < (A.e z).2 → (B.e y).2 < (B.e z).2) := by
  let f := B.e ∘ A.e.symm
  have hB := (same_frontier h).self_of_nhds.mp hz
  have he : f (A.e z) = B.e z := congrArg B.e (A.e.left_inv ha)
  have hfrm : ∀ᶠ q in 𝓝 (A.e z), (q.1 = 0 → (f q).1 = 0) ∧ (0 < q.1 → 0 < (f q).1) := by
    have hq : Tendsto A.e.symm (𝓝 (A.e z)) (𝓝 z) := by
      simpa [A.e.left_inv ha] using (A.e.symm.continuousAt (A.e.map_source ha)).tendsto
    filter_upwards [A.e.open_target.mem_nhds (A.e.map_source ha),
      hq.eventually (B.e.open_source.eventually_mem hb),hq.eventually h,
      hq.eventually (same_frontier h)] with q h₀ h₁ h₂ h₃
    have hb' := A.e.map_target h₀
    have hh := A.toHalfChart.boundary hu hb'
    have hi := A.inside _ hb'
    rw [A.e.right_inv h₀] at hh hi
    exact ⟨fun ht ↦ (B.toHalfChart.boundary hv h₁).mp (h₃.mp (hh.mpr ht)),
      fun ht ↦ (B.inside _ h₁).mp (h₂.mp (hi.mpr ht))⟩
  obtain ⟨hd,hj⟩ := change_positive ha hb (A.regular z ha hz hne) (B.regular z hb hB hne')
  have ht := tangent_increasing (f := f) hd ((A.toHalfChart.boundary hu ha).mp hz)
    (by rw [he]; exact (B.toHalfChart.boundary hv hb).mp hB) hfrm hj
  filter_upwards [A.e.open_source.mem_nhds ha,
    (A.e.continuousAt ha).snd.eventually ht] with y hy hh hy'
  have hey : (0,(A.e y).2) = A.e y :=
    Prod.ext ((A.toHalfChart.boundary hu hy).mp hy').symm rfl
  have he' : f (0,(A.e y).2) = B.e y := by rw [hey]; exact congrArg B.e (A.e.left_inv hy)
  rw [he,he'] at hh
  exact hh

end BKP.Coarea.Oriented
