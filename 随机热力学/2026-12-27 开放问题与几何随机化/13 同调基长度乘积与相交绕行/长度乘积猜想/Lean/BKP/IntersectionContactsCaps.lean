module

public import BKP.IntersectionContacts
public import BKP.CapBoundary
public import BKP.TubeAtlas
public import BKP.TubeClosed

/-!
# 封帽面上的实际赤道与局部平直化

在立体投影的圆盘图中使用极坐标，把半径减一作为第二坐标。
这一步从拓扑与光滑结构出发，适用于与给定拓扑一致的任意曲面度量。
-/

@[expose] public noncomputable section

namespace BKP.Contact

open Set Filter unitInterval Singular Manifold Bundle Metric Coarea
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal


local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
open Tube

/-- (相位, 径向偏差) 和 (半径, 相位) 两套坐标间的转换。 -/
def shift : Point ≃ₜ Point where
  toFun z := (1 + z.2,z.1)
  invFun z := (z.2,z.1 - 1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- 只在给定赤道点附近使用极角的一个连续分支。 -/
theorem polar_chart (p : Point) (hp : rad p = 1) :
    ∃ e : OpenPartialHomeomorph Point Point, p ∈ e.target ∧
      ContMDiffOn P P 1 e e.source ∧ ContMDiffOn P P 1 e.symm e.target ∧
      ∀ z ∈ e.source, rad (e z) = 1 ↔ z.2 = 0 := by
  obtain ⟨f,hs,he,hb⟩ := Polar.regular_on 1 (angle p) one_pos
  let g := f.restrOpen {z | 0 < z.1} (isOpen_lt continuous_const continuous_fst)
  let e := shift.toOpenPartialHomeomorph.trans g
  have hm : (angle p,0) ∈ e.source := by
    refine ⟨mem_univ _,?_⟩
    change (1+(0:ℝ),angle p) ∈ g.source
    rw [add_zero]
    exact ⟨hs,show (0:ℝ)<1 from one_pos⟩
  have hf (z : Point) : e z = Polar.pol (1+z.2) z.1 :=
    congrFun he (shift z)
  refine ⟨e,?_,?_,?_,?_⟩
  · have hi : e (angle p,0) = p := by rw [hf,add_zero,← hp,pol_angle]
    exact hi ▸ e.map_source hm
  · have h : ContDiff ℝ 1 e := by
      have he : (e : Point → Point) = (fun z => Polar.pol z.1 z.2) ∘ shift :=
        funext hf
      rw [he]
      exact (Polar.contDiff_pol.of_le (by simp)).comp (show ContDiff ℝ 1 shift by
        change ContDiff ℝ 1 (fun z : Point => (1+z.2,z.1))
        fun_prop)
    exact (contMDiff_iff_contDiff.mpr h).contMDiffOn
  · have hd : ContMDiff P P 1 shift.symm := by
      apply contMDiff_iff_contDiff.mpr
      change ContDiff ℝ 1 (fun z : Point => (z.2,z.1-1))
      fun_prop
    change ContMDiffOn P P 1 (shift.symm ∘ f.symm) e.target
    apply hd.comp_contMDiffOn
    exact (contMDiffOn_iff_contDiffOn.mpr (hb.of_le (by simp))).mono (fun _ hz => hz.1.1)
  intro z hz
  have ha : 0 < 1 + z.2 := hz.2.2
  rw [hf,rad_pol ha.le]
  constructor <;> intro h <;> linarith

/-- 以下局部数据仅依赖拓扑与光滑结构，可以在选定黎曼度量之前使用。 -/
def Axes {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y] (F : Set Y) : Prop :=
  ∀ x ∈ F, ∃ e : OpenPartialHomeomorph Point Y, x ∈ e.target ∧
    ContMDiffOn P J 1 e e.source ∧ ContMDiffOn J P 1 e.symm e.target ∧
    ∀ z ∈ e.source, e z ∈ F ↔ z.2 = 0

theorem Axes.straight {Y : Type*} [MetricSpace Y] [ChartedSpace Plane Y] {F : Set Y}
    (h : Axes F) : Straight F := by
  intro x hx
  obtain ⟨e,he,hf,hg,ha⟩ := h x hx
  exact ⟨⟨e,hf,hg⟩,he,ha⟩

/-- 单位圆在任意双向光滑的开图中满足拉直条件。 -/
theorem Axes.ring {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    (d : OpenPartialHomeomorph Point Y) (hd : ContMDiffOn P J 1 d d.source)
    (hd' : ContMDiffOn J P 1 d.symm d.target)
    (hm : ∀ p, rad p = 1 → p ∈ d.source) :
    Axes (d '' {p | rad p = 1}) := by
  rintro _ ⟨p,hp,rfl⟩
  have hs := hm p hp
  obtain ⟨e,he,hf,hb,h⟩ := polar_chart p hp
  let g := e.trans d
  have hg : d p ∈ g.target := ⟨d.map_source hs,show d.symm (d p) ∈ e.target by
    rwa [d.left_inv hs]⟩
  refine ⟨g,hg,?_,?_,?_⟩
  · exact hd.comp (hf.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · exact hb.comp (hd'.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  intro z hz
  rw [← h z hz.1]
  constructor
  · rintro ⟨w,hw,hw'⟩
    have hu : w = e z := d.injOn (hm w hw) hz.2 hw'
    exact hu ▸ hw
  exact fun h => ⟨e z,h,rfl⟩

theorem Axes.iUnion {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    {ι : Type*} [Finite ι] {D : ι → Set Y} (hc : ∀ i, IsClosed (D i))
    (hs : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (h : ∀ i, Axes (D i)) :
    Axes (⋃ i, D i) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨e,he,hf,hg,ha⟩ := h i x hi
  let W := ⋃ j : {j // i ≠ j}, D j
  have ho : IsOpen Wᶜ :=
    (isClosed_iUnion_of_finite (fun j : {j // i ≠ j} => hc j.val)).isOpen_compl
  have hx : x ∈ Wᶜ := by
    intro hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact disjoint_left.mp (hs i j.val j.property) hi hj
  let d := e.symm.restrOpen Wᶜ ho
  refine ⟨d.symm,⟨he,hx⟩,hf.mono (fun _ hz => hz.1),hg.mono (fun _ hz => hz.1),?_⟩
  intro z hz
  rw [← ha z hz.1]
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    by_cases hij : i = j
    · exact hij ▸ hj
    exact False.elim (hz.2 (mem_iUnion.mpr ⟨⟨j,hij⟩,hj⟩))
  exact fun h => mem_iUnion.mpr ⟨i,h⟩

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : Tube.System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [Nonempty M]

/-- 实际封帽面的一条赤道。 -/
theorem hat_axes (a : S.Side) : Axes (frontier (S.hat a)) := by
  rw [S.hat_frontier]
  exact Axes.ring (S.attach_chart a) ((S.attach_smooth a).of_le (by simp))
    ((S.attach_smooth_symm a).of_le (by simp)) (fun _ h => S.patch_mem a h.le)

/-- 所有赤道同时拉直。选取与此拓扑一致的任意度量后可直接使用
 (all_hat_axes S).straight，无需重新检查光滑性。 -/
theorem all_hat_axes : Axes (⋃ a, frontier (S.hat a)) := by
  apply Axes.iUnion (fun _ => isClosed_frontier) _ (hat_axes S)
  intro a b h
  exact (S.hats_apart h).mono frontier_subset_closure frontier_subset_closure

omit [Nonempty M] in
theorem all_hat_closed : IsClosed (⋃ a, frontier (S.hat a)) :=
  isClosed_iUnion_of_finite (fun _ => isClosed_frontier)

end BKP.Contact
