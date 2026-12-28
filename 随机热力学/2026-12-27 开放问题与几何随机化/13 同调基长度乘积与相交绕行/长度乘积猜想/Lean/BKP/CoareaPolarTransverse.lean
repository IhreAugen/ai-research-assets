module

public import BKP.CoareaPolarOther

/-!
# 给定向区域作一次横截切割

保留旧的横坐标，以切割函数作纵坐标。只需在交点处同时检查
坐标和逆坐标可微。邻近点的 C¹ 性与方向由面积密度的局部性质保证。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open MeasureTheory
local notation "L₁" => 𝓘(ℝ, ℝ)

/-- 平面上第二方向导数非零时，保持第一坐标并令第二坐标为 g。 -/
theorem smooth_first {g : Point → ℝ} {p : Point}
    (hg : ContDiffAt ℝ 1 g p) (hn : fderiv ℝ g p (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph Point Point, p ∈ e.source ∧
      (∀ q, e q = (q.1,g q)) ∧ ContDiffAt ℝ 1 e p ∧ ContDiffAt ℝ 1 e.symm (e p) := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L := A.prod (fderiv ℝ g p)
  have hi : Injective L.toLinearMap := by
    intro u v he
    have h₁' := congrArg Prod.fst he
    have h₁ : u.1 = v.1 := h₁'
    have h₂ : fderiv ℝ g p u = fderiv ℝ g p v := congrArg Prod.snd he
    rw [covector_split _ u,covector_split _ v,h₁] at h₂
    exact Prod.ext h₁ (mul_right_cancel₀ hn (add_left_cancel h₂))
  have hs := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  let G := fun q : Point ↦ (q.1,g q)
  have hd : ContDiffAt ℝ 1 G p := A.contDiff.contDiffAt.prodMk hg
  have ha : HasFDerivAt G (B : Point →L[ℝ] Point) p :=
    A.hasFDerivAt.prodMk (hg.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hd.toOpenPartialHomeomorph G ha one_ne_zero,
    hd.mem_toOpenPartialHomeomorph_source ha one_ne_zero,fun _ ↦ rfl,hd,
    hd.to_localInverse ha one_ne_zero⟩



theorem Regular.trans {e : OpenPartialHomeomorph X Point} {d : OpenPartialHomeomorph Point Point}
    (h : Regular e x) (hd : ContDiffAt ℝ 1 d (e x))
    (hi : ContDiffAt ℝ 1 d.symm (d (e x))) (hx : e x ∈ d.source) :
    Regular (e.trans d) x := by
  refine ⟨hd.contMDiffAt.comp x h.1,?_⟩
  have hb : ContMDiffAt P J 1 e.symm (d.symm (d (e x))) := by
    rw [d.left_inv hx]
    exact h.2
  exact hb.comp (d (e x)) hi.contMDiffAt

variable [IsManifold J ∞ X] {f : X → ℝ} (D : SidePatch U)

theorem cross_frame (hv : Orientation vol) (ho : IsOpen U) (hf : Continuous f)
    (hy : y ∈ D.V) (ha : (D.C.e.symm y).1 = D.a)
    (hd : ContDiffAt ℝ 1 (f ∘ D.C.e) (D.C.e.symm y))
    (hn : fderiv ℝ (f ∘ D.C.e) (D.C.e.symm y) (0,1) ≠ 0) :
    Nonempty (Frame vol (U ∩ {z | f z < f y}) y) := by
  obtain ⟨e,he,heq,hc,hi⟩ := smooth_first hd hn
  let d := (signShift D.b D.a).prodCongr (signShift True (f y))
  let F := (D.C.e.symm.trans e).transHomeomorph d
  have hm := D.sub hy
  have hr : Regular D.C.e.symm y :=
    ⟨D.C.backward.contMDiffAt (D.C.e.open_target.mem_nhds hm),
      D.C.forward.contMDiffAt (D.C.e.open_source.mem_nhds (D.C.e.map_target hm))⟩
  have hF : Regular F y := by
    apply (hr.trans hc hi he).post
    · change ContDiffAt ℝ 1 (fun z : Point ↦ (signShift D.b D.a z.1,signShift True (f y) z.2)) _
      by_cases hb : D.b <;> simp [signShift,hb] <;> fun_prop
    change ContDiffAt ℝ 1 (fun z : Point ↦
      ((signShift D.b D.a).symm z.1,(signShift True (f y)).symm z.2)) _
    by_cases hb : D.b <;> simp [signShift,hb] <;> fun_prop
  have eq (z) (hz : z ∈ D.V) : F z = (signShift D.b D.a (D.C.e.symm z).1,f y - f z) := by
    change d (e (D.C.e.symm z)) = _
    rw [heq,Function.comp_apply,D.C.e.right_inv (D.sub hz)]
    simp [d,signShift]
  apply hF.quadrant ⟨hm,he⟩ hv (ho.inter (isOpen_lt hf continuous_const))
  · rw [eq y hy,ha]
    by_cases hb : D.b <;> simp [signShift,hb]
  filter_upwards [D.opened.mem_nhds hy] with z hz
  rw [eq z hz,mem_inter_iff,D.side z hz,mem_ofPred_eq,sub_pos]

/-- 在这一张图中，一个零测集之外的每个实数都同时适用于所有交点。 -/
theorem ae_frame (hv : Orientation vol) (ho : IsOpen U) (hf : ContMDiff J L₁ ∞ f) :
    ∀ᵐ t : ℝ, ∀ y ∈ D.V, y ∈ frontier U → f y = t → Nonempty (Frame vol (U ∩ {z | f z < t}) y) := by
  let g := f ∘ D.C.e
  let v (z : ℝ) := (D.a,z)
  let S := {z | v z ∈ D.C.e.source ∧ fderiv ℝ g (v z) (0,1) = 0}
  have hg (p : Point) (hp : p ∈ D.C.e.source) : ContDiffAt ℝ 1 g p :=
    ((hf.comp_contMDiffOn D.smooth.1).contMDiffAt
      (D.C.e.open_source.mem_nhds hp)).contDiffAt.of_le (by simp)
  have hnull : volume ((g ∘ v) '' S) = 0 := by
    apply Ball.stationary_null
    intro z hz
    have hv : HasDerivAt v (0,1) z :=
      (hasDerivAt_const z D.a).prodMk (hasDerivAt_id z)
    have hh := ((hg (v z) hz.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z hv
    rwa [hz.2] at hh
  have he : ∀ᵐ t : ℝ, t ∉ (g ∘ v) '' S := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [he] with t ht y hy hb h
  have ha := D.coord ho hy hb
  have hp := D.C.e.map_target (D.sub hy)
  rw [← h]
  apply cross_frame D hv ho hf.continuous hy ha (hg _ hp)
  intro hz
  apply ht
  refine ⟨(D.C.e.symm y).2,?_,?_⟩
  · have ev : v (D.C.e.symm y).2 = D.C.e.symm y := Prod.ext ha.symm rfl
    exact ⟨ev.symm ▸ hp,by rw [ev]; exact hz⟩
  · change f (D.C.e (D.a,_)) = t
    rw [← ha,Prod.mk.eta,D.C.e.right_inv (D.sub hy),h]

/-- 可数张开图的坏值集之并仍为零测。除去原有例外点的有限像后，
同一水平同时横截于整个旧边界。 -/
theorem Good.transverse [SecondCountableTopology X] (H : Good vol U)
    (hv : Orientation vol) (hf : ContMDiff J L₁ ∞ f) :
    ∀ᵐ t : ℝ, ∀ x ∈ frontier U, f x = t → Nonempty (Frame vol (U ∩ {z | f z < t}) x) := by
  let A := {x ∈ frontier U | ¬ Side U x}
  have ha : ∀ᵐ t : ℝ, t ∉ f '' A := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using (H.finite.image f).measure_zero volume
  let B := {x | Side U x}
  rcases B.eq_empty_or_nonempty with hb|hb
  · filter_upwards [ha] with t ht x hx he
    exact (ht ⟨x,⟨hx,fun h ↦ Set.notMem_empty x (hb ▸ (show x ∈ B from h))⟩,he⟩).elim
  let Pr (V : Set X) := ∀ᵐ t : ℝ, ∀ y ∈ V, y ∈ frontier U → f y = t → Nonempty (Frame vol (U ∩ {z | f z < t}) y)
  obtain ⟨V,hs,hp⟩ := Sard.countable_cover hb Pr (by
    intro x hx
    obtain ⟨C,hx'⟩ := patch_of_side hx
    exact ⟨C.V,C.opened,hx',ae_frame C hv H.opened hf⟩)
  have hall : ∀ᵐ t : ℝ, ∀ n, ∀ y ∈ V n, y ∈ frontier U → f y = t → Nonempty (Frame vol (U ∩ {z | f z < t}) y) :=
    ae_all_iff.mpr (fun n ↦ (hp n).2)
  filter_upwards [ha,hall] with t ht h x hx he
  have hx' : Side U x := by_contra fun hn ↦ ht ⟨x,⟨hx,hn⟩,he⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hs hx')
  exact h n x hn hx he

end BKP.Coarea.Oriented
