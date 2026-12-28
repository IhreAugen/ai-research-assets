module

public import BKP.CoareaPolarMeet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# 用可数条光滑弧同时检测所有普通边界点

把局部直线的参数截断，延拓成整个实轴上的光滑函数。
每次延拓保留开区间上的旧参数；沿此函数的一阶导数非零时，
局部截面在边界上单射。无需假设原来挑出的源圈参数光滑。
-/

@[expose] public noncomputable section

open Set Filter Function Manifold BKP.Coarea.Motion BKP.Coarea.Contour
open BKP.Intersection BKP.Intersection.Transversal
open scoped Classical Topology ContDiff

namespace BKP.Coarea.Nest

local notation "J" => 𝓘(ℝ, Plane)
local notation "E" => 𝓘(ℝ, ℝ)

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X] {U : Set X} {x : X}

def Passes (g : ℝ → X) (C : Set X) (x : X) : Prop :=
  ∃ t, g t = x ∧ ∀ W ∈ 𝓝 t, ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ g '' W

theorem Passes.inj {C : Set X} {g : ℝ → X} (h : Passes g C x)
    (hg : ContMDiff E J ∞ g) {f : X → ℝ} (hf : ContMDiffAt J E ∞ f x)
    (hr : ∀ t, g t = x → mvfderiv E (f ∘ g) t ≠ 0) :
    ∃ V ∈ 𝓝 x, InjOn f (V ∩ C) := by
  obtain ⟨t,rfl,ht⟩ := h
  have hd := (hf.comp t (hg t)).contDiffAt
  obtain ⟨d,hne,hd'⟩ := (line_deriv (hd.differentiableAt (by simp))).mp (hr t rfl)
  have hs := hd.hasStrictDerivAt hd' (by simp)
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp (hs.eventually_left_inverse hne)
  obtain ⟨V,hv,hv',hm'⟩ := mem_nhds_iff.mp (ht W (ho.mem_nhds hm))
  refine ⟨V,hv'.mem_nhds hm',?_⟩
  intro u hu v hv' he
  obtain ⟨a,ha,rfl⟩ := hv hu.1 hu.2
  obtain ⟨b,hb,rfl⟩ := hv hv'.1 hv'.2
  have hab : a = b := (hw ha).symm.trans
    ((congrArg (hs.localInverse _ _ _ hne) he).trans (hw hb))
  rw [hab]

theorem truncate {V : Set ℝ} {t : ℝ} (hv : V ∈ 𝓝 t) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, g z ∈ V) ∧ g =ᶠ[𝓝 t] id := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hv
  let b : ContDiffBump t := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g z := t + b z * (z-t)
  refine ⟨g,contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro z
    apply hsub
    by_cases he : dist z t < r
    · rw [Metric.mem_ball,Real.dist_eq] at *
      simp only [g,add_sub_cancel_left,abs_mul,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt he
    have hz := b.zero_of_le_dist (x := z) (le_of_not_gt he)
    simpa [g,hz] using Metric.mem_ball_self hr (x := t)
  filter_upwards [b.eventuallyEq_one] with z hz
  simp [g,show b z = 1 from hz]

theorem passes_near (ho : IsOpen U) (hx : x ∈ frontier U) (hs : Side U x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ g : ℝ → X, ContMDiff E J ∞ g ∧
      ∀ y ∈ V, y ∈ frontier U → Passes g (frontier U) y := by
  obtain ⟨P,hp⟩ := patch_of_side hs
  let z : X → ℝ := fun y ↦ (P.C.e.symm y).2
  let L : ℝ → Point := fun t ↦ (P.a,t)
  have he (y) (hy : y ∈ P.V) (hf : y ∈ frontier U) :
      L (z y) = P.C.e.symm y := Prod.ext (P.coord ho hy hf).symm rfl
  have hl : L ⁻¹' P.C.e.source ∈ 𝓝 (z x) :=
    (show Continuous L from continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (P.C.e.open_source.mem_nhds ((he x hp hx).symm ▸ P.C.e.map_target (P.sub hp)))
  obtain ⟨u,hu,hm,hi⟩ := truncate hl
  obtain ⟨B,hb,hB,hb'⟩ := mem_nhds_iff.mp hi
  have hz (y) (hy : y ∈ P.V) : ContinuousAt z y :=
    (P.C.e.symm.continuousAt (P.sub hy)).snd
  have hV : P.V ∩ z ⁻¹' B ∈ 𝓝 x :=
    inter_mem (P.opened.mem_nhds hp) ((hz x hp).preimage_mem_nhds (hB.mem_nhds hb'))
  let g := P.C.e ∘ L ∘ u
  have hg : ContMDiff E J ∞ g := by
    have hu' : ContMDiff E 𝓘(ℝ,Point) ∞ (L ∘ u) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.prodMk hu)
    exact fun t ↦ (P.smooth.1.contMDiffAt (P.C.e.open_source.mem_nhds (hm t))).comp t (hu' t)
  have hg' (y) (hy : y ∈ P.V ∩ z ⁻¹' B) (hf : y ∈ frontier U) : g (z y) = y := by
    change P.C.e (L (u (z y))) = y
    rw [show u (z y) = z y from hb hy.2,he y hy.1 hf,P.C.e.right_inv (P.sub hy.1)]
  refine ⟨interior _,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,g,hg,?_⟩
  intro y hy hf
  refine ⟨z y,hg' _ (interior_subset hy) hf,?_⟩
  intro W hw
  filter_upwards [mem_interior_iff_mem_nhds.mp hy,
    (hz y (interior_subset hy).1).preimage_mem_nhds hw] with w hw hw' hf'
  exact ⟨z w,hw',hg' _ hw hf'⟩


theorem lines [SecondCountableTopology X] [Nonempty X] (ho : IsOpen U) :
    ∃ G : ℕ → ℝ → X, (∀ i, ContMDiff E J ∞ (G i)) ∧
      ∀ x ∈ frontier U, Side U x → ∃ i, Passes (G i) (frontier U) x := by
  let B := {x ∈ frontier U | Side U x}
  rcases B.eq_empty_or_nonempty with hB|hB
  · refine ⟨fun _ _ ↦ Classical.arbitrary X,fun _ ↦ contMDiff_const,?_⟩
    exact fun x hx hx' ↦ (Set.notMem_empty x
      (hB ▸ (show x ∈ B from ⟨hx,hx'⟩))).elim
  let P (V : Set X) := ∃ g : ℝ → X, ContMDiff E J ∞ g ∧
    ∀ y ∈ V, y ∈ frontier U → Passes g (frontier U) y
  obtain ⟨V,hV,hp⟩ := Sard.countable_cover hB P (fun _ hx ↦ passes_near ho hx.1 hx.2)
  choose g hg hs using (fun i ↦ show P (V i) from (hp i).2)
  refine ⟨g,hg,fun x hx hx' ↦ ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hV ⟨hx,hx'⟩)
  exact ⟨i,hs i _ hi hx⟩

end BKP.Coarea.Nest
