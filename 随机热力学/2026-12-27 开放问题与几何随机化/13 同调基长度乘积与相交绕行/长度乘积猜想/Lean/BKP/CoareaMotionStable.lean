module

public import BKP.CoareaMotionSmooth

/-!
# 有限个移动水平集的横截稳定性

初始的单个等号集有正则坐标，两两相交时两函数本身同时成为正则坐标。
由紧性，临界点、指定坏点、非横截交点、三个等号同时成立的点，
在小扰动后仍然不会出现。此处同时控制整条等号集，无需先选出边界。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology Classical
open Set Filter Bundle Manifold

namespace BKP.Coarea.Motion

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M ι : Type*}

/-- 闭条件下，只要初始纤维落在开集中，同一结论在参数的一个邻域上成立。 -/
theorem compact_stable [TopologicalSpace M] [CompactSpace M]
    {S : Set (ℝ × M)} (hc : IsClosed S) {U : Set M} (ho : IsOpen U)
    (h₀ : ∀ x, ((0:ℝ),x) ∈ S → x ∈ U) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x, (δ,x) ∈ S → x ∈ U := by
  let B := S ∩ Prod.snd ⁻¹' Uᶜ
  have hb : IsClosed (Prod.fst '' B) :=
    isClosedMap_fst_of_compactSpace _ (hc.inter (ho.isClosed_compl.preimage continuous_snd))
  have hn : (0:ℝ) ∉ Prod.fst '' B := by
    rintro ⟨⟨δ,x⟩,⟨hx,hx'⟩,he⟩
    change δ = 0 at he
    subst δ
    exact hx' (h₀ x hx)
  filter_upwards [hb.isOpen_compl.mem_nhds hn] with δ hδ x hx
  exact by_contra fun h ↦ hδ ⟨(δ,x),⟨hx,h⟩,rfl⟩

variable [MetricSpace M] [ChartedSpace Plane M]

def OneChart (f : M → ℝ) (x : M) : Prop :=
  ∃ C : Patch M, x ∈ C.e.target ∧ Smooth C ∧ C.Adapted f

def TwoChart (f g : M → ℝ) (x : M) : Prop :=
  ∃ C : Patch M, x ∈ C.e.target ∧ Smooth C ∧ C.Adapted f ∧ ∀ p ∈ C.e.source, g (C.e p) = p.2

theorem oneChart_open (f : M → ℝ) : IsOpen {x | OneChart f x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨C,hx,hs,ha⟩
  exact mem_of_superset (C.e.open_target.mem_nhds hx) (fun _ h ↦ ⟨C,h,hs,ha⟩)

theorem twoChart_open (f g : M → ℝ) : IsOpen {x | TwoChart f g x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨C,hx,hs,ha,hb⟩
  exact mem_of_superset (C.e.open_target.mem_nhds hx) (fun _ h ↦ ⟨C,h,hs,ha,hb⟩)

set_option backward.isDefEq.respectTransparency false in
/-- 两函数给出的局部逆在所需开邻域上先获得一阶可微性，再逐点恢复任意阶光滑性。 -/
theorem twoChart_of_pair [IsManifold J ∞ M] {x : M} {f : M → Sard.Coord}
    (hf : ContMDiff J 𝓘(ℝ,Sard.Coord) ∞ f) (hx : Sard.PairAt f x) :
    TwoChart (fun y ↦ f y 0) (fun y ↦ f y 1) x := by
  obtain ⟨e,he,heq,hs⟩ := hx
  obtain ⟨U,hu,hd⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp : (1:ℕ∞ω) ≠ ∞)).mp
    (hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  let L := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let d := e.symm.restr U
  let E := L.symm.toHomeomorph.toOpenPartialHomeomorph.trans d
  have hm : MapsTo L.symm E.source d.source := fun _ hp ↦ hp.2
  have hi : ContMDiffOn P J 1 E E.source := by
    have hi' : ContMDiffOn 𝓘(ℝ,Sard.Coord) J 1 d d.source :=
      hd.mono (fun _ hp ↦ interior_subset hp.2)
    exact hi'.comp L.symm.toContinuousLinearMap.contMDiff.contMDiffOn hm
  have hb : ContMDiffOn J P ∞ E.symm E.target := by
    have hb' : ContMDiffOn J 𝓘(ℝ,Sard.Coord) ∞ e E.target :=
      hf.contMDiffOn.congr (fun _ hp ↦ (heq hp.1.1).symm)
    exact L.toContinuousLinearMap.contMDiff.comp_contMDiffOn hb'
  have ht : x ∈ E.target := by
    refine ⟨⟨he,?_⟩,mem_univ _⟩
    change e x ∈ interior U
    rw [← heq he]
    exact mem_interior_iff_mem_nhds.mpr hu
  have hid : ∀ p ∈ E.source, f (E p) = L.symm p := by
    intro p hp
    have hp' : L.symm p ∈ e.target := (hm hp).1
    change f (e.symm (L.symm p)) = _
    rw [heq (e.map_target hp'),e.right_inv hp']
  let C : Patch M := ⟨E,hi,hb.of_le (by simp)⟩
  exact ⟨C,ht,smooth_of_coordinates C hb,fun p hp ↦ congrFun (hid p hp) 0,fun p hp ↦ congrFun (hid p hp) 1⟩


namespace Walls

variable (W : Walls ι M)

/-- 每个约束在等号集上是局部坐标，两个不同约束同时取等号时
是完整坐标。第三个约束不会在同一点再取等号。 -/
structure Transverse (F : Finset M) (δ : ℝ) : Prop where
  single : ∀ i x, W.gap i δ x = 0 → OneChart (W.f i) x ∧ x ∉ F
  pair : ∀ i k, i ≠ k → ∀ x, W.gap i δ x = 0 → W.gap k δ x = 0 →
    TwoChart (W.f i) (W.f k) x
  triple : ∀ i k l, i ≠ k → i ≠ l → k ≠ l → ∀ x, W.gap i δ x = 0 →
    W.gap k δ x = 0 → W.gap l δ x ≠ 0

variable [Fintype ι] [CompactSpace M] {F : Finset M}

/-- 对所有约束、所有曲面点同时有效，无需先知道交点的数目。 -/
theorem transverse_stable (hf : ∀ i, Continuous (W.f i))
    (ha : ∀ i, Continuous (W.a i)) (h₀ : W.Transverse F 0) :
    ∀ᶠ δ in 𝓝 0, W.Transverse F δ := by
  let S (i : ι) := {p : ℝ × M | W.gap i p.1 p.2 = 0}
  have hc (i) : IsClosed (S i) := isClosed_eq (W.gap_pair hf ha i) continuous_const
  have h₁ : ∀ᶠ δ in 𝓝 0, ∀ i x, W.gap i δ x = 0 → OneChart (W.f i) x ∧ x ∉ F := by
    apply eventually_all.mpr
    intro i
    exact compact_stable (hc i) ((oneChart_open (W.f i)).inter
      F.finite_toSet.isClosed.isOpen_compl) (h₀.single i)
  have h₂ : ∀ᶠ δ in 𝓝 0, ∀ i k, i ≠ k → ∀ x, W.gap i δ x = 0 → W.gap k δ x = 0 →
      TwoChart (W.f i) (W.f k) x := by
    simp only [eventually_all]
    intro i k he
    filter_upwards [compact_stable ((hc i).inter (hc k)) (twoChart_open (W.f i) (W.f k))
      (fun x h ↦ h₀.pair i k he x h.1 h.2)] with δ hδ x hi hk
    exact hδ x ⟨hi,hk⟩
  have h₃ : ∀ᶠ δ in 𝓝 0, ∀ i k l, i ≠ k → i ≠ l → k ≠ l → ∀ x, W.gap i δ x = 0 →
      W.gap k δ x = 0 → W.gap l δ x ≠ 0 := by
    simp only [eventually_all]
    intro i k l hik hil hkl
    filter_upwards [compact_stable ((hc i).inter ((hc k).inter (hc l)))
      (isOpen_empty : IsOpen (∅ : Set M))
      (fun x h ↦ (h₀.triple i k l hik hil hkl x h.1 h.2.1 h.2.2).elim)] with
        δ hδ x hi hk hl
    exact hδ x ⟨hi,hk,hl⟩
  filter_upwards [h₁,h₂,h₃] with δ hδ hδ' hδ''
  exact ⟨hδ,hδ',hδ''⟩

end Walls

end BKP.Coarea.Motion
