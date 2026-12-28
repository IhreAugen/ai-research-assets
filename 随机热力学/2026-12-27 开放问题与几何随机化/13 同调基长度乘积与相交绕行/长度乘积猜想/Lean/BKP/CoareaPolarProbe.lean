module

public import BKP.CoareaPolarDisk
public import BKP.TubePolar

/-!
# 实际坐标盘给出极点小圈

在圆周各点分别反演极坐标，得到内侧由 r < r₀ 描述的光滑边界图。
无须全局选取极角，也不要求不同边使用相同的开域。
-/

@[expose] public noncomputable section

open Set Function Filter Manifold Metric
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Motion BKP.Coarea.Contour
open scoped Real ContDiff Topology Classical

namespace BKP.Coarea.Polar

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)

variable {M S ι : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [MetricSpace S] {r t : ℝ} {C D : Patch M}

/-- 允许任意实角参数的局部极坐标图。 -/
structure Radial (C D : Patch M) : Prop where
  smooth : Smooth D
  eq : ∀ z : Point, D.e z = C.e (pol z.1 z.2)
  pos : ∀ z ∈ D.e.source, 0 < z.1
  inside : ∀ z ∈ D.e.source, pol z.1 z.2 ∈ C.e.source

theorem radial_at (hs : Smooth C) (hr : 0 < r) (hm : pol r t ∈ C.e.source) :
    ∃ D : Patch M, (r,t) ∈ D.e.source ∧ Radial C D := by
  obtain ⟨e,he,hf,hb⟩ := regular_on r t hr
  let a := e.restrOpen {z : Point | 0 < z.1} (isOpen_lt continuous_const continuous_fst)
  let b := a.trans C.e
  have hfa : (a : Point → Point) = (fun z ↦ pol z.1 z.2) := hf
  have hA : ContMDiff P P ∞ a := by rw [hfa]; exact contDiff_pol.contMDiff
  have hB : ContMDiffOn P P ∞ a.symm a.target :=
    (contMDiffOn_iff_contDiffOn.mpr hb).mono (fun _ h ↦ h.1)
  have h₁ : ContMDiffOn P J ∞ b b.source :=
    hs.1.comp hA.contMDiffOn (fun _ h ↦ h.2)
  have h₂ : ContMDiffOn J P ∞ b.symm b.target :=
    hB.comp (hs.2.mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
  let D : Patch M := ⟨b,h₁.of_le (by simp),h₂.of_le (by simp)⟩
  refine ⟨D,⟨⟨he,hr⟩,?_⟩,⟨h₁,h₂⟩,?_,fun _ h ↦ h.1.2,?_⟩
  · change a (r,t) ∈ C.e.source
    rw [hfa]
    exact hm
  · intro z
    exact congrArg C.e (congr($hfa z))
  · intro z hz
    rw [← show a z = pol z.1 z.2 from congr($hfa z)]
    exact hz.2

theorem Radial.radius (hd : Radial C D) {x : M} (hx : x ∈ D.e.target) :
    x ∈ C.e.target ∧ rad (C.e.symm x) = (D.e.symm x).1 := by
  have hp := D.e.map_target hx
  have hm := hd.inside _ hp
  have he := hd.eq (D.e.symm x)
  rw [D.e.right_inv hx] at he
  refine ⟨he.symm ▸ C.e.map_source hm, ?_⟩
  have hi : C.e.symm x = pol (D.e.symm x).1 (D.e.symm x).2 :=
    (congrArg C.e.symm he).trans (C.e.left_inv hm)
  rw [hi, rad_pol (hd.pos _ hp).le]

namespace Inside

variable (h : Inside C r)
include h

theorem side (t : ℝ) : Side (C.e '' disk r) (C.e (pol r t)) := by
  obtain ⟨D,hD,hd⟩ := radial_at h.smooth h.pos (h.mem_circle t)
  rw [← show D.e (r,t) = C.e (pol r t) from hd.eq _]
  have hx := D.e.map_source hD
  refine ⟨D,True,r,hx,hd.smooth,?_,?_⟩
  · simp [D.e.left_inv hD, signShift]
  filter_upwards [D.e.open_target.mem_nhds hx] with y hy
  obtain ⟨hcy,hey⟩ := hd.radius hy
  rw [h.iff_at hcy, hey]
  simp [signShift]

theorem smooth_frontier : ∀ x ∈ frontier (C.e '' disk r), Side (C.e '' disk r) x := by
  intro x hx
  obtain ⟨t,_,rfl⟩ := h.param hx
  exact h.side t

theorem tame : Tame (C.e '' disk r) := by
  refine ⟨h.opened, fun x hx ↦ (h.smooth_frontier x hx).half, ?_⟩
  exact Set.finite_empty.subset (fun x hx ↦ (hx.2 (h.smooth_frontier x hx.1)).elim)

theorem frontier_eq : frontier (C.e '' disk r) = range h.ring.2 := by
  refine Subset.antisymm h.frontier_sub ?_
  rintro _ ⟨t,rfl⟩
  rw [h.opened.frontier_eq]
  obtain ⟨A⟩ := (h.side t).half
  exact ⟨A.in_closure A.mem A.zero.ge, h.outside t⟩

open unitInterval

/-- 以任意一次足够小的纬线投影为输入，构造源曲面上的实际试探圈。 -/
def probe {p : ι → M} {i : ι} {ρ : M → S} {c : RingLoop S}
    (hy : Encloses p (C.e '' disk r) {i})
    (he : ∀ t : I, ρ (C.e (pol r t)) = c.2 t) : Probe p i ρ c where
  U := C.e '' disk r
  tame := h.tame
  contains := hy
  ring := h.ring
  simple := h.simple
  covers := h.frontier_eq
  maps := he

end Inside

open unitInterval

/-- 坐标盘中心为 x，且任意充分小的正半径给出同一条参数化的像圈 c。 -/
def Traces (ρ : M → S) (x : M) (c : RingLoop S) : Prop :=
  ∃ C : Patch M, Smooth C ∧ (0 : Point) ∈ C.e.source ∧ C.e 0 = x ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : I, ρ (C.e (pol r t)) = c.2 t

variable {p : ι → M} {i : ι} {ρ : M → S} {c : RingLoop S}

theorem traces_of_unit (h : Inside C 1)
    (e : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t : I, ρ (C.e (pol r t)) = c.2 t) :
    Traces ρ (C.e 0) c := by
  refine ⟨C,h.smooth,h.sub (show rad 0 ≤ 1 by simp),rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hu
  exact e _ ⟨hr, le_of_lt (show r < 1 from hu)⟩

theorem Traces.probe [Finite ι] (h : Traces ρ (p i) c)
    (hp : Injective p) : Nonempty (Probe p i ρ c) := by
  obtain ⟨C,hs,hm,hc,he⟩ := h
  obtain ⟨r, ⟨hr,hy⟩, hρ⟩ := ((small_encloses hp hs hm hc).and he).exists
  exact ⟨hr.probe hy hρ⟩

/-- 两侧缝两端的参数投影相同，单侧缝为同一参数绕两次。 -/
theorem winds_self (a : RingLoop S) : winds a a := by
  left
  refine ⟨⟨fun z ↦ a.2 z.2, a.2.continuous.comp continuous_snd⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  exact fun _ ↦ a.2.source.trans a.2.target.symm

variable {k l : ℕ} (α : Fin k → RingLoop S) (ζ : Fin l → RingLoop S)

def usualImages : PoleImages α ζ where
  plus := α
  minus := α
  one := fun i ↦ double (ζ i)
  hplus _ := winds_self _
  hminus _ := winds_self _
  hone _ := winds_self _

variable {α ζ} {u v : Fin k → M} {w : Fin l → M}

/-- 由逐帽投影的坐标公式同时构造所有试探圈。 -/
def probes (hp : Injective (points u v w))
    (ha : ∀ i, Traces ρ (u i) (α i)) (hb : ∀ i, Traces ρ (v i) (α i))
    (hd : ∀ i, Traces ρ (w i) (double (ζ i))) :
    ∀ j, Probe (points u v w) j ρ (images (usualImages α ζ) j)
  | .inl i => ((ha i).probe (i := .inl i) hp).some
  | .inr (.inl i) => ((hb i).probe (i := .inr (.inl i)) hp).some
  | .inr (.inr i) => ((hd i).probe (i := .inr (.inr i)) hp).some

end BKP.Coarea.Polar
