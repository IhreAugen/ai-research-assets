module

public import BKP.CoareaPolarCorner

/-!
# 定向图在内外交换和取交下的传递

内外交换时同时反射两根坐标轴，因此既不改变面积符号，
又把边界的切向顺序反过来。应用到树的分离圈时，选哪一侧
完全由固定基点所在的补分量决定。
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

def flipBoth : Point ≃ₜ Point where
  toFun q := -q
  invFun q := -q
  left_inv q := neg_neg q
  right_inv q := neg_neg q
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

def flipBothLin : Point →L[ℝ] Point := -ContinuousLinearMap.id ℝ Point

def Frame.other (A : Frame vol U x) (ho : IsOpen U) : Frame vol (closure U)ᶜ x := by
  let B : HalfChart (closure U)ᶜ x :=
    ⟨A.e.transHomeomorph flipBoth,A.mem,congrArg Neg.neg A.zero |>.trans neg_zero,
      fun y hy ↦ (A.toHalfChart.outside hy).trans neg_pos.symm⟩
  refine ⟨B,?_⟩
  intro y hy hb hn
  have hz : -(A.e y).1 = 0 := (B.boundary isClosed_closure.isOpen_compl hy).mp hb
  have hf := (A.toHalfChart.boundary ho hy).mpr (neg_eq_zero.mp hz)
  obtain ⟨ha,hb,hp⟩ := A.regular y hy hf hn
  have hr : Regular A.e y := ⟨ha,hb⟩
  obtain ⟨ha',hb'⟩ := hr.post (d := flipBoth) flipBothLin.contDiff.contDiffAt
    flipBothLin.contDiff.contDiffAt
  refine ⟨ha',hb',?_⟩
  change 0 < AreaForm.density vol (A.e.transHomeomorph flipBoth).symm
    (A.e.transHomeomorph flipBoth y)
  rw [post_area vol hr (d := flipBoth) (L := flipBothLin) flipBothLin.hasFDerivAt]
  simpa [jac,flipBothLin] using hp

theorem Moves.other {p : I → X} {t : I} {b : Bool} (h : Moves vol U p t b)
    (ho : IsOpen U) : Moves vol (closure U)ᶜ p t (!b) := by
  obtain ⟨x,A,D,hd,hp,hm⟩ := h
  let B := A.other ho
  refine ⟨x,B,D,hd,?_,?_⟩
  · intro r hr
    obtain ⟨ha,hb⟩ := hp r hr
    refine ⟨ha,(B.toHalfChart.boundary isClosed_closure.isOpen_compl ha).mpr ?_⟩
    exact neg_eq_zero.mpr ((A.toHalfChart.boundary ho ha).mp hb)
  intro r hr s hs he
  have hh := hm r hr s hs he
  change ordered (!b) (-(A.e (p r)).2) (-(A.e (p s)).2)
  cases b <;> exact neg_lt_neg hh

theorem Good.inter (H : Good vol U) (G : Good vol V) (hc : (frontier U ∩ frontier V).Finite)
    (hh : ∀ x ∈ frontier U ∩ frontier V, Nonempty (Frame vol (U ∩ V) x)) :
    Good vol (U ∩ V) := by
  refine ⟨H.toTame.inter G.toTame hc (fun x hx ↦ (hh x hx).map Frame.toHalfChart),?_⟩
  intro x hx
  by_cases hv : x ∈ V
  · obtain ⟨A⟩ := H.frames x ((frontier_agree G.opened hv).mpr hx)
    apply A.transfer
    filter_upwards [G.opened.mem_nhds hv] with y hy
    exact and_iff_left hy
  by_cases hu : x ∈ U
  · rw [inter_comm] at hx
    obtain ⟨A⟩ := G.frames x ((frontier_agree H.opened hu).mpr hx)
    apply A.transfer
    filter_upwards [H.opened.mem_nhds hu] with y hy
    exact and_iff_right hy
  apply hh
  rw [G.opened.frontier_eq,H.opened.frontier_eq]
  exact ⟨⟨closure_mono inter_subset_left hx.1,hu⟩,closure_mono inter_subset_right hx.1,hv⟩

theorem Good.remove (H : Good vol U) (G : Good vol V) (hs : Vᶜ ⊆ U) : Good vol (U ∩ V) := by
  have hd := (inside_boundary H.opened G.opened hs).2
  exact H.inter G (Set.finite_empty.subset (fun _ h ↦ (disjoint_left.mp hd h.1 h.2).elim))
    (fun _ h ↦ (disjoint_left.mp hd h.1 h.2).elim)

end BKP.Coarea.Oriented

namespace BKP.Coarea.Motion.Geometry

open BKP.Tree BKP.Tree.Paired BKP.Coarea.Oriented MeasureTheory

local notation "J" => 𝓘(ℝ, Plane)
variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] [IsManifold J ∞ X] [PreconnectedSpace X]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X m}
  {Z : Construction T ν W F} (G : Geometry Z) {o : X} {vol : TopForm X}

theorem good_inside (hv : Orientation vol) (ho : o ∈ F) (i : G.CircleIndex)
    (hn : ¬ IsConnected (G.traceOf i)ᶜ) : Oriented.Good vol (G.inside o i) := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  obtain ⟨h,hf,_⟩ := G.domain_inside ho i hn
  refine ⟨h,?_⟩
  rw [hf]
  intro x hx
  let S := (G.traceOf_flat i).sides (G.traceOf_closed i)
  have hb : o ∉ G.traceOf i := fun hy ↦ G.avoids i.1 i.2 hy ho
  have H := Oriented.Good.of_piecewise hv (G.piecewise i.1)
  obtain ⟨A⟩ := H.frames x ((G.circles i.1).boundary i.2 hx)
  rcases Nest.chooses S (G.traceOf_closed i) (G.traceOf_connected i) hb hn H.opened
      A.toHalfChart hx ((G.circles i.1).near hx) with he|he
  · exact A.transfer he
  exact (A.other H.opened).transfer he

end BKP.Coarea.Motion.Geometry
