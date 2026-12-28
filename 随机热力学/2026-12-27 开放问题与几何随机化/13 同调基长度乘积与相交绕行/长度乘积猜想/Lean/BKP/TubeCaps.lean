module
public import BKP.TubeMetric
public import BKP.CoareaPolarTree
public import BKP.CoareaPolarCap
public import BKP.CoareaPolarBody
public import BKP.CapArc
public import BKP.CapInward
public import BKP.CapConnect
public import BKP.CapCommon
public import BKP.IntersectionContactsCaps

/-!
# 由实际封帽面构造树方法的闭帽族

终端恰是全部双侧缝的两列极点。单侧缝不作终端，但其帽仍参与
路径替换与积分。正负两端锚定同一个角度。这里也允许没有双侧缝。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function BKP.Coarea
open BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Intersection
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Tube.System

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} {S : System A}
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M] [CompactSpace M]

namespace Comparison
variable {k l : ℕ} (G : S.Comparison) (h : PathConnectedSpace S.Capped)
  (hs : S.Framed) (L : Labelling S k l)
  {T : letI := G.metric h
       Terminals S.Capped (2*k)}
  (ht : letI := G.metric h
       T.p = S.pole ∘ L.code)

/-- 从真实赤道数据实现闭帽族。 -/
def caps : letI := G.metric h
           Caps T S.Side M := by
  let _ := G.metric h
  exact {
    cap := S.hat
    opened := S.hat_open
    separate := fun _ _ hn => S.hats_apart hn
    code := L.code
    pole := fun i => by rw [ht]; exact S.pole_hat _
    matchPt := fun i => (S.fixedRim (L.code i)).val
    matchOn := fun i => S.on_rim (L.code i) 0
    lift := S.project
    circ := fun a => S.circ a.val.1
    nonneg := fun a => (S.circ_pos a.val.1).le
    phase := S.phase
    outside := fun q hq => G.bottom_length h hs q (by
      intro x hx h'
      obtain ⟨a,ha⟩ := mem_iUnion.mp h'
      exact disjoint_left.mp (hq a) hx ha)
    equator := fun a _ _ hx hy => S.project_rim_edist a hx hy
    hemisphere := fun a _ _ hx hy q hq => G.hemisphere h a hx hy q hq
  }

@[simp] theorem caps_base :
    letI := G.metric h
    (G.caps h hs L ht).base = S.bottom := rfl

@[simp] theorem caps_rings :
    letI := G.metric h
    (G.caps h hs L ht).rings = ⋃ a, frontier (S.hat a) := rfl

@[simp] theorem caps_lift :
    letI := G.metric h
    (G.caps h hs L ht).lift = S.project := rfl

@[simp] theorem caps_code :
    letI := G.metric h
    (G.caps h hs L ht).code = L.code := rfl

@[simp] theorem caps_match (i : Fin (2*k)) :
    letI := G.metric h
    (G.caps h hs L ht).matchPt i = (S.fixedRim (L.code i)).val := rfl

theorem caps_circ_first (i : Fin k) :
    letI := G.metric h
    let B := G.caps h hs L ht
    B.circ (B.code (firstSide i)) = (L.alpha i).2.length.toReal := by
  change S.circ (L.code (firstSide i)).val.1 = _
  rw [L.code_first,L.plus_circ]

theorem caps_circ_second (i : Fin k) :
    letI := G.metric h
    let B := G.caps h hs L ht
    B.circ (B.code (secondSide i)) = (L.alpha i).2.length.toReal := by
  change S.circ (L.code (secondSide i)).val.1 = _
  rw [L.code_second,L.minus_circ]

theorem caps_circ_single (i : Fin l) :
    letI := G.metric h
    (G.caps h hs L ht).circ (L.single i) = (L.zeta i).2.length.toReal * 2 :=
  L.single_circ i

theorem caps_rims :
    letI := G.metric h
    (G.caps h hs L ht).Rims := by
  let _ := G.metric h
  refine ⟨S.project_cont,?_,S.disc_contract⟩
  intro a x y hx hy
  obtain ⟨q,hq,he⟩ := S.rim_arc a hx hy
  exact ⟨q,hq,he.le⟩

theorem caps_approximates (R : Type) [CommRing R] :
    letI := G.metric h
    (G.caps h hs L ht).Approximates R := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  intro x y p
  exact Caps.approximates_of_straight (B := G.caps h hs L ht) R (Contact.all_hat_axes S).straight p

theorem caps_dense :
    letI := G.metric h
    (G.caps h hs L ht).DenseContacts := by
  intro i j q hq ε hε
  obtain ⟨p,_,hp,hf⟩ := G.caps_approximates h hs L ht ℤ q hq ε hε
  exact ⟨p,hp,hf⟩

/-- 共同开集的两次嵌入保持模二交形式。 -/
theorem common :
    letI := G.bundle
    letI := G.smooth
    letI := G.metric h
    letI := G.metric_is h
    letI := h
    Seam.Common A S.put (surfaceForm M) (surfaceForm S.Capped) := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric h
  let _ := G.metric_is h
  let _ := h
  exact Seam.common_of_open S.put S.put_open

/-- 空的终端集也适用，此时没有尺度分离约束。 -/
theorem caps_terminals :
    letI := G.metric h
    ∃ T : Terminals S.Capped (2*k), T.p = S.pole ∘ L.code := by
  let _ := G.metric h
  by_cases hk : 0 < k
  · let _ := borel S.Capped
    let _ : BorelSpace S.Capped := ⟨rfl⟩
    obtain ⟨D,he,_⟩ := G.paired_tree h L hk
    exact ⟨D,he⟩
  have he : k = 0 := Nat.eq_zero_of_not_pos hk
  subst k
  exact ⟨{
    p := S.pole ∘ L.code
    f := fun i => i.elim0
    R := 1
    «J» := 0
    positive := zero_lt_one
    coarse := fun i => i.elim0
    fine := fun i => i.elim0
    lower := fun i => i.elim0
    upper := fun i => i.elim0 },rfl⟩

/-- 投回原曲面的两个锚点相同。做横弧时应先在闭底面中分别向内推移。 -/
theorem caps_anchor_eq (i : Fin k) :
    letI := G.metric h
    let B := G.caps h hs L ht
    B.anchor (firstSide i) = B.anchor (secondSide i) := by
  change S.project (S.attach (L.code (firstSide i)) (Polar.pol 1 0)) =
    S.project (S.attach (L.code (secondSide i)) (Polar.pol 1 0))
  rw [L.code_first,L.code_second,S.project_rim,S.project_rim]
  rfl

theorem caps_fixed (i : Fin (2*k)) :
    letI := G.metric h
    (G.caps h hs L ht).gate i = S.fixedRim (L.code i) := rfl

theorem caps_inward {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (i : Fin (2*k)) :
    letI := G.metric h
    (S.inward hu ((G.caps h hs L ht).gate i)).val = S.rim (L.code i) (0,u) :=
  S.inward_fixed hu (L.code i)

theorem caps_inward_first {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (i : Fin k) :
    letI := G.metric h
    (S.inward hu ((G.caps h hs L ht).gate (firstSide i))).val = S.rim (L.plus i) (0,u) := by
  rw [G.caps_inward h hs L ht hu,L.code_first]

theorem caps_inward_second {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (i : Fin k) :
    letI := G.metric h
    (S.inward hu ((G.caps h hs L ht).gate (secondSide i))).val = S.rim (L.minus i) (0,u) := by
  rw [G.caps_inward h hs L ht hu,L.code_second]

end Comparison
end BKP.Tube.System
