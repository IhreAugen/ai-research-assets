module

public import BKP.PaperSurfaceDisk

/-!
# 引理 13 的相对一维链

一条在切开面之外没有边界的奇异一链，模去一个二维边界后来自切开面。
-/

@[expose] public noncomputable section

namespace BKP.PaperSurface

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped NNReal Real
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


section Relative

variable (R : Type*) [CommRing R] {N Y : Type*} [TopologicalSpace N]
  [TopologicalSpace Y] [PathConnectedSpace N]

/-- 顶点任选回到 N 的像，每条边仅使用两个像之间的路径。 -/
def connectEdges (r : Y → N) : Edges R Y →ₗ[R] Edges R N :=
  Finsupp.lmapDomain R R (fun p => (PathConnectedSpace.somePath (r (p 0)) (r (p 1))).toContinuousMap)

lemma connect_boundary (r : Y → N) (e : Edges R Y) :
    boundary R N (connectEdges R r e) = Finsupp.lmapDomain R R r (boundary R Y e) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single p a => simp [boundary,connectEdges,Finsupp.mapDomain_sub]

/-- 相对一维同调为零的链定义。假设包含映射在绝对一维同调上满射，
并利用 N 的道路连通性把相对循环修正成绝对循环。 -/
theorem relative_of_onto (j : C(N,Y)) (hi : Injective j)
    (ho : Surjective (induced R j)) (e : Edges R Y)
    (he : boundary R Y e ∈ LinearMap.range (Finsupp.lmapDomain R R j)) :
    ∃ d : Edges R N, e - pushEdges R j d ∈ boundaries R Y := by
  obtain ⟨b,hb⟩ := he
  let r := invFun j
  have left : LeftInverse r j := leftInverse_invFun hi
  have hleft (v : N →₀ R) :
      Finsupp.lmapDomain R R r (Finsupp.lmapDomain R R j v) = v := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single x a => simp [left x]
  let c := connectEdges R r e
  have hc : boundary R N c = b := by
    unfold c
    rw [connect_boundary,← hb,hleft]
  let v := e - pushEdges R j c
  have hv : boundary R Y v = 0 := by
    unfold v
    rw [map_sub,push_boundary,hc,hb,sub_self]
  let z : H1 R Y := ⟨(boundaries R Y).mkQ v,⟨v,LinearMap.mem_ker.mpr hv,rfl⟩⟩
  obtain ⟨w,hw⟩ := ho z
  obtain ⟨a,_,ha⟩ := w.property
  have hz : (boundaries R Y).mkQ (pushEdges R j a) = (boundaries R Y).mkQ v := by
    rw [← push_mk,ha,← induced_val,hw]
  refine ⟨c+a,Submodule.Quotient.mk_eq_zero _ |>.mp ?_⟩
  change (boundaries R Y).mkQ (e - pushEdges R j (c+a)) = 0
  rw [map_add,← sub_sub,map_sub,hz,sub_self]

end Relative

open Tube
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [ConnectedSpace M]
  {A : Finset (Seam.Loop M)} (S : System A)

/-- 在实际的 Y 与切开面 N 上，给出 H₁(Y,N;𝔽₂)=0 的链形式。 -/
theorem cap_relative (hf : S.Framed) (ha : Seam.Admissible A) (e : Edges F₂ S.Capped)
    (he : boundary F₂ S.Capped e ∈ LinearMap.range (Finsupp.lmapDomain F₂ F₂ (cap S))) :
    ∃ d : Edges F₂ ↥S.bottom, e - pushEdges F₂ (cap S) d ∈ boundaries F₂ S.Capped := by
  let _ := cut_path S ha.complement
  exact relative_of_onto F₂ (cap S) Subtype.val_injective
    (cap_onto S hf (S.capped_path ha.complement)) e he

/-- 相对二维边界映射的像，直接以奇异二维链的边界张成空间表述。
这不需要声明相对 H₂ 的维数或其生成元的线性无关性。 -/
theorem cap_boundary_image (hf : S.Framed) (hp : PathConnectedSpace S.Capped)
    (z : H1 F₂ ↥S.bottom) :
    z ∈ boundarySpan S ↔
      ∃ e : Edges F₂ ↥S.bottom, boundary F₂ ↥S.bottom e = 0 ∧
        (boundaries F₂ ↥S.bottom).mkQ e = z.val ∧
        pushEdges F₂ (cap S) e ∈ boundaries F₂ S.Capped := by
  rw [← cap_kernel S hf hp,LinearMap.mem_ker]
  constructor
  · intro hz
    obtain ⟨e,he,he'⟩ := z.property
    refine ⟨e,LinearMap.mem_ker.mp he,he',Submodule.Quotient.mk_eq_zero _ |>.mp ?_⟩
    change (boundaries F₂ _).mkQ _ = 0
    rw [← push_mk,he',← induced_val,hz]
    rfl
  rintro ⟨e,_,he',hb⟩
  apply Subtype.ext
  rw [induced_val,← he',push_mk]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hb

end BKP.PaperSurface
