module

public import BKP.CoareaBoundaryCompare
public import BKP.SardLine

/-!
# 沿局部光滑边界取横截水平

在普通边界图中，以参数 z 表示纵向。Sard 一维定理排除函数沿纵轴
导数为零的值。其余交点处，原横坐标和切割函数给出实际的交叉图。
只用交叉图的拓扑性质，后续切割时允许避开这些新交点。
-/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle BKP.Coarea.Motion
open scoped Topology Classical ContDiff Bundle

namespace BKP.Coarea.Contour

variable {M : Type*} [MetricSpace M] {U : Set M} {x : M} {f : M → ℝ}

/-- 第一坐标支配旧边界，第二坐标是切割函数。 -/
structure Cross (U : Set M) (f : M → ℝ) (x : M) extends HalfChart U x where
  height : ∀ y ∈ e.source, (e y).2 = f y

theorem Cross.isolated (C : Cross U f x) (ho : IsOpen U) :
    ∀ y ∈ C.e.source, y ∈ frontier U → f y = f x → y = x := by
  intro y hy hb he
  apply C.e.injOn hy C.mem
  exact Prod.ext (((C.toHalfChart.boundary ho hy).mp hb).trans C.zero.symm)
    ((C.height _ hy).trans (he.trans (C.height _ C.mem).symm))

theorem Cross.half (C : Cross U f x) :
    Nonempty (HalfChart (U ∩ {y | f y < f x}) x) := by
  let d := ((Homeomorph.refl ℝ).prodCongr (signShift True (f x))).trans unfoldCorner
  refine ⟨⟨C.e.transHomeomorph d,C.mem,?_,?_⟩⟩
  · change min (C.e x).1 (signShift True (f x) (C.e x).2) = 0
    simp [C.zero,C.height x C.mem,signShift]
  · intro y hy
    change (y ∈ U ∧ f y < f x) ↔ 0 < min (C.e y).1 (signShift True (f x) (C.e y).2)
    rw [C.inside _ hy,C.height _ hy,lt_min_iff]
    simp [signShift]

/-- 平面上第二方向导数非零时，保持第一坐标并令第二坐标为 g。 -/
theorem keep_first {g : Point → ℝ} {p : Point}
    (hg : ContDiffAt ℝ 1 g p) (hn : fderiv ℝ g p (0,1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph Point Point, p ∈ e.source ∧
      ∀ q, e q = (q.1,g q) := by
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
    hd.mem_toOpenPartialHomeomorph_source ha one_ne_zero,fun _ ↦ rfl⟩


variable [ChartedSpace Plane M]

/-- 取具有旧边界坐标刻画的开图域。 -/
structure SidePatch (U : Set M) where
  C : Patch M
  smooth : Smooth C
  b : Prop
  a : ℝ
  V : Set M
  opened : IsOpen V
  sub : V ⊆ C.e.target
  side : ∀ y ∈ V, y ∈ U ↔ 0 < signShift b a (C.e.symm y).1

theorem patch_of_side (hx : Side U x) : ∃ P : SidePatch U, x ∈ P.V := by
  obtain ⟨C,b,a,hx',hs,_,he⟩ := hx
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp he
  exact ⟨⟨C,hs,b,a,V ∩ C.e.target,ho.inter C.e.open_target,inter_subset_right,
    fun _ hy ↦ hv hy.1⟩,hm,hx'⟩

namespace SidePatch

variable (P : SidePatch U) {y : M}

theorem coord (ho : IsOpen U) (hy : y ∈ P.V) (hb : y ∈ frontier U) :
    (P.C.e.symm y).1 = P.a := by
  let d := (signShift P.b P.a).prodCongr (Homeomorph.refl ℝ)
  let e := (P.C.e.symm.transHomeomorph d).restrOpen P.V P.opened
  have he : y ∈ e.source := ⟨P.sub hy,hy⟩
  have inside (z) (hz : z ∈ e.source) : z ∈ U ↔ 0 < (e z).1 := P.side _ hz.2
  have hn : (e y).1 ≤ 0 := not_lt.mp (fun h ↦ hb.2
    (by rw [ho.interior_eq]; exact (inside y he).mpr h))
  have hp : ¬ (e y).1 < 0 := by
    intro h
    let A := e.source ∩ e ⁻¹' {p : Point | p.1 < 0}
    have hh : IsOpen A := e.isOpen_inter_preimage (isOpen_lt continuous_fst continuous_const)
    obtain ⟨z,⟨hz,hz'⟩,hu⟩ := mem_closure_iff.mp hb.1 A hh ⟨he,h⟩
    exact (not_lt.mpr ((inside z hz).mp hu).le) hz'
  have h : signShift P.b P.a (P.C.e.symm y).1 = 0 := le_antisymm hn (not_lt.mp hp)
  by_cases b : P.b
  · simp [signShift,b,sub_eq_zero] at h
    exact h.symm
  simpa [signShift,b,sub_eq_zero] using h

theorem cross (hy : y ∈ P.V) (ha : (P.C.e.symm y).1 = P.a)
    (hd : ContDiffAt ℝ 1 (f ∘ P.C.e) (P.C.e.symm y))
    (hn : fderiv ℝ (f ∘ P.C.e) (P.C.e.symm y) (0,1) ≠ 0) :
    Nonempty (Cross U f y) := by
  obtain ⟨e,he,heq⟩ := keep_first hd hn
  let d := (signShift P.b P.a).prodCongr (Homeomorph.refl ℝ)
  let E := ((P.C.e.symm.trans e).transHomeomorph d).restrOpen P.V P.opened
  have eq (z : M) : E z =
      (signShift P.b P.a (P.C.e.symm z).1,f (P.C.e (P.C.e.symm z))) := by
    change d (e (P.C.e.symm z)) = _
    rw [heq]
    rfl
  refine ⟨⟨⟨E,⟨⟨P.sub hy,he⟩,hy⟩,?_,?_⟩,?_⟩⟩
  · rw [eq,ha]
    by_cases h : P.b <;> simp [signShift,h]
  · intro z hz
    rw [eq]
    exact P.side z hz.2
  · intro z hz
    rw [eq,P.C.e.right_inv (P.sub hz.2)]


local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

/-- 在这一张图中，一个零测集之外的每个实数都同时适用于所有交点。 -/
theorem ae_cross (ho : IsOpen U) (hf : ContMDiff J L₁ ∞ f) :
    ∀ᵐ t : ℝ, ∀ y ∈ P.V, y ∈ frontier U → f y = t → Nonempty (Cross U f y) := by
  let g := f ∘ P.C.e
  let v (z : ℝ) := (P.a,z)
  let S := {z | v z ∈ P.C.e.source ∧ fderiv ℝ g (v z) (0,1) = 0}
  have hg (p : Point) (hp : p ∈ P.C.e.source) : ContDiffAt ℝ 1 g p :=
    ((hf.comp_contMDiffOn P.smooth.1).contMDiffAt
      (P.C.e.open_source.mem_nhds hp)).contDiffAt.of_le (by simp)
  have hnull : volume ((g ∘ v) '' S) = 0 := by
    apply Ball.stationary_null
    intro z hz
    have hv : HasDerivAt v (0,1) z :=
      (hasDerivAt_const z P.a).prodMk (hasDerivAt_id z)
    have hh := ((hg (v z) hz.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z hv
    rwa [hz.2] at hh
  have he : ∀ᵐ t : ℝ, t ∉ (g ∘ v) '' S := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [he] with t ht y hy hb h
  have ha := P.coord ho hy hb
  have hp := P.C.e.map_target (P.sub hy)
  apply P.cross hy ha (hg _ hp)
  intro hz
  apply ht
  refine ⟨(P.C.e.symm y).2,?_,?_⟩
  · have ev : v (P.C.e.symm y).2 = P.C.e.symm y := Prod.ext ha.symm rfl
    exact ⟨ev.symm ▸ hp,by rw [ev]; exact hz⟩
  · change f (P.C.e (P.a,_)) = t
    rw [← ha,Prod.mk.eta,P.C.e.right_inv (P.sub hy),h]

end SidePatch

end BKP.Coarea.Contour
