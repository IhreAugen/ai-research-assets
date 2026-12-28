module

public import BKP.PaperSurfaceCut

/-!
# 展开稿引理 13 至命题 15 的量词

给定实际的短缝组，构造切开与封帽用的对象。先在开补集的奇异同调上下降，
再由切开面内的位移得到整个切开面的消失判据。任意小总误差与交矩阵结论
使用同一批提升后的闭路，秩零时也不需要正秩假设。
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

open Tube Tube.System Module Tree.Paired

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [ConnectedSpace M]
  {A : Finset (Seam.Loop M)} {S : System A}

/-- 共同内点 U 到封帽面 Y 的包含在模二同调上满射。证明用移除帽内绕行，
只用到 Y 已经连通，无须先知道它的秩。 -/
theorem onto (S : System A) (hf : S.Framed) (hp : PathConnectedSpace S.Capped) :
    Surjective (induced F₂ S.put) := by
  let G := S.metricData hf
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric hp
  let _ := G.metric_is hp
  let _ := hp
  exact Seam.Lifts.onto (j := S.put) (G.lift_all hp hf F₂) riemannian_intrinsic

theorem cap_onto (S : System A) (hf : S.Framed) (hp : PathConnectedSpace S.Capped) :
    Surjective (induced F₂ (cap S)) := by
  intro z
  obtain ⟨v,hv⟩ := onto S hf hp z
  exact ⟨induced F₂ (embed S) v, by rw [← induced_comp,cap_embed,hv]⟩

/-- 附录 A 的双向判据，在 U 上。 -/
theorem zero_iff (S : System A) (hf : S.Framed) (ha : Seam.Admissible A)
    (u : H1 F₂ ↥(Seam.space A)) :
    induced F₂ S.put u = 0 ↔ induced F₂ (Seam.into (Seam.space A)) u ∈ Seam.span A := by
  let G := S.metricData hf
  let hp := S.capped_path ha.complement
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric hp
  let _ := G.metric_is hp
  let _ := hp
  have H := G.common hp
  refine ⟨?_,H.kill (onto S hf hp) u⟩
  intro h
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  have he : (surfaceForm M).orthogonal (Seam.interiorImage A) = Seam.span A := by
    rw [ha.orthogonal_surface,
      LinearMap.BilinForm.orthogonal_orthogonal ha.tested.nd ha.tested.sym.isRefl]
  rw [← he,LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨v,rfl⟩
  rw [H.agrees,h,map_zero]

/-- 切开面上的版本，允许循环经过边界。 -/
theorem cut_zero_iff (S : System A) (hf : S.Framed) (ha : Seam.Admissible A)
    (z : H1 F₂ ↥S.bottom) :
    induced F₂ (cap S) z = 0 ↔ induced F₂ (reglue S) z ∈ Seam.span A := by
  obtain ⟨u,rfl⟩ := interior_onto S F₂ z
  rw [← induced_comp,← induced_comp,cap_embed,reglue_embed]
  exact zero_iff S hf ha u

/-- 一次选择就得到切开面的拓扑、封帽秩、满射与判据。 -/
theorem cut (ha : Seam.Admissible A) :
    ∃ S : System A, S.Framed ∧ IsCompact S.bottom ∧ IsConnected S.bottom ∧
      PathConnectedSpace S.Capped ∧
      modTwoRank S.Capped + (odds A).card + 2 * (evens A).card = modTwoRank M ∧
      Surjective (induced F₂ (cap S)) ∧
      ∀ z : H1 F₂ ↥S.bottom, induced F₂ (cap S) z = 0 ↔
        induced F₂ (reglue S) z ∈ Seam.span A := by
  obtain ⟨S,hf⟩ := Tube.system_exists ha
  have hc := ha.complement
  have hp := S.capped_path hc
  exact ⟨S,hf,S.bottom_closed.isCompact,bottom_connected S hc,hp,
    (S.metricData hf).reduced_rank hp hf ha,cap_onto S hf hp,cut_zero_iff S hf ha⟩

/-- 任一允许的比较度量下，系统给出的面积常数。 -/
theorem area (ha : Seam.Admissible A) (hf : S.Framed) (G : S.Comparison)
    (hp : PathConnectedSpace S.Capped) (hb : surfaceArea M = modTwoRank M) :
    letI := G.metric hp
    surfaceArea S.Capped ≤ 21/20 * ((modTwoRank M : ℝ) +
      (2 * ((evens A).card : ℝ) + 4 * (odds A).card) / (2 * π)) ∧
    32 * surfaceArea S.Capped ≤ 40 * (modTwoRank M : ℝ) + 17 * (odds A).card := by
  have hr := G.reduced_rank hp hf ha
  have he := G.area_budget hp ha
  rw [hb] at he
  exact ⟨he,G.area_core hp hb ha (by omega)⟩

/-- 命题 15。任意 τ>0、实际 q、同一批代表，保留原式的 L q。 -/
theorem core (hA : Seam.MaxSystem A) (hf : S.Framed) (G : S.Comparison)
    (hp : PathConnectedSpace S.Capped) {τ : ℝ} (ht : 0 < τ) :
    letI := G.metric hp
    UnitSystole S.Capped ∧
    ∃ C : Seam.Lifted A S.put F₂ (modTwoRank S.Capped)
      ((32 * surfaceArea S.Capped + modTwoRank S.Capped) * L (modTwoRank S.Capped) + τ),
      (Lattice.intersections (surfaceForm M) (Boundary.cls ∘ C.original)).det ≠ 0 := by
  let _ := G.bundle
  let _ := G.smooth
  let _ := G.metric hp
  let _ := G.metric_is hp
  let _ := hp
  have H := G.common hp
  have hl : Seam.Lifts S.put F₂ := G.lift_all hp hf F₂
  obtain ⟨C⟩ := H.core hA hl ht
  exact ⟨H.unit hA riemannian_intrinsic hl,C,C.nonsingular H⟩

end BKP.PaperSurface
