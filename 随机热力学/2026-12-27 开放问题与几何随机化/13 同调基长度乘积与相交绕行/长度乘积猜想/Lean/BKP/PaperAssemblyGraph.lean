module

public import BKP.SurfaceFull

/-!
# 文稿第 6 节引理 20，任意嵌入图的整系数子图

这里不要求图来自短网，也不要求图或补集连通。
保留的顶点表可以含孤立点。测试圆针对保留的边集和任意指定内点，
对任意整图链所代表的同调类给出该边的有向系数。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Singular BKP.Intersection BKP.CoreIntegral BKP.Segments BKP.Graph BKP.EdgeDual
open scoped ENNReal Topology ContDiff Bundle Classical

namespace BKP.CoreIntegral.Drawing

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M]
  {U E : Type*} [Fintype E] [DecidableEq U] (D : Drawing M U E) (V : SignedVolume M)

omit [DecidableEq U] in
theorem prescribed_crossing (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hi : Injective (D.graph.pathMap F₂ D.pos D.path))
    (e : E) (s : I) (hs : s ∈ Ioo (0:I) 1) :
    ∃ (c : Seam.Loop M) (f : M → ℝ) (δ : H1 ℤ M),
      (δ = loopClass ℤ c.path ∨ δ = -loopClass ℤ c.path) ∧
      (∀ t, D.path e t ∈ Seam.carrier c ↔ t = s) ∧
      (∀ i, i ≠ e → ∀ t, D.path i t ∉ Seam.carrier c) ∧
      (∀ᶠ y in 𝓝 (D.path e s),
        (y ∈ Seam.carrier c ↔ f y = 0) ∧ ContMDiffAt J L₁ ∞ f y ∧ mfderiv J L₁ f y ≠ 0) ∧
      (∃ a > 0, HasDerivAt (f ∘ (D.path e).extend) a s) ∧
      ∀ (z : E → ℤ) (u : H1 ℤ M),
        u.val = D.graph.pathMap ℤ D.pos D.path z → V.form u δ = z e := by
  obtain ⟨f,hf,hsm,hz,hne,hder,ha⟩ := edge_scalar (D.path e) s (hd e) (hr.inj e) hs
  have hgood := hsm.and (scalar_open hsm hne)
  obtain ⟨A,r,hg,hnear,hdist⟩ := marked_zero D e s hr hs hi hgood hz ha
  obtain ⟨c,hc,hlocal⟩ := components M A r hg _ (hnear.self_of_nhds.mpr hz)
  have he : ∀ᶠ y in 𝓝 (D.path e s), y ∈ Seam.carrier c ↔ f y = 0 := by
    filter_upwards [hnear,hlocal] with y hy hl
    exact (show y ∈ Seam.carrier c ↔ y ∈ r.zeros from ⟨@hc _,hl⟩).trans hy
  have h₀ : ∀ t, D.path e t ∈ Seam.carrier c → t = s := by
    intro t ht
    by_contra hn
    exact hdist _ (mem_iUnion.mpr ⟨e,mem_range_self t⟩) (fun h ↦ hn (hr.inj e h)) (hc ht)
  have hoff : ∀ i, i ≠ e → ∀ t, D.path i t ∉ Seam.carrier c := by
    intro i h t ht
    exact hdist _ (mem_iUnion.mpr ⟨i,mem_range_self t⟩)
      (fun h' ↦ h (mark_unique D e s hr hs h').1) (hc ht)
  obtain ⟨δ,hδ,hvalue⟩ := D.signed_coordinate V e s hs c f
    (Eventually.of_forall (fun _ ↦ hf.continuousAt)) ha he h₀ hoff
  refine ⟨c,f,δ,hδ,?_,hoff,he.and hgood,hder,hvalue⟩
  intro t
  exact ⟨h₀ t,fun h ↦ h.symm ▸ (he.self_of_nhds.mpr hz)⟩

variable [Fintype U] [DecidableEq E]

/-- 非零秩时，任意满足条件的图都能同时给出费用和单位交行列式。 -/
theorem embedded_positive (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hon : Surjective (D.graph.toHomology D.pos D.path D.inj))
    (hq : 0 < modTwoRank M) :
    ∃ s : Finset E,
      Injective ((D.shrink s).graph.pathMap F₂ (D.shrink s).pos (D.shrink s).path) ∧
      (∑ i, ((D.shrink s).path i).length) ≤ (∑ i, (D.path i).length) ∧
      Nonempty ((D.shrink s).IntegralResult V.form (modTwoRank M)
        (2 * (∑ i, (D.path i).length).toReal * L (modTwoRank M))) := by
  obtain ⟨s,hi,hs⟩ := D.prune hon
  refine ⟨s,hi,D.length_shrink s,?_⟩
  have hf : (∑ i, (D.path i).length) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ ↦ by
    rw [(hd i).length]; exact edist_ne_top _ _)
  apply from_dual_classes V.orientable _ _ hq hs _ (by positivity)
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), ENNReal.ofReal_toReal hf]
    exact D.length_shrink s
  intro i
  obtain ⟨a,ha⟩ := exists_between (show (0:I) < 1 from zero_lt_one)
  obtain ⟨_,_,δ,_,_,_,_,_,hδ⟩ := (D.shrink s).prescribed_crossing V
    (D.regular_shrink s hr) (D.minimizing_shrink s hd) hi i a ha
  exact ⟨δ,fun z _ _ _ _ γ hγ ↦ hδ z (loopClass ℤ γ) hγ⟩

/-- 引理 20，保留孤立点不影响两个同调群。图同调取有向边界算子的核。
整系数同构对每个循环都由同一组实际边的奇异链映射给出。 -/
theorem embedded_subgraph (ho : SurfaceOrientable M)
    (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hon : Surjective (D.graph.toHomology D.pos D.path D.inj)) :
    ∃ s : Finset E,
      (∑ i, ((D.shrink s).path i).length) ≤ (∑ i, (D.path i).length) ∧
      Bijective ((D.shrink s).graph.toHomology
        (D.shrink s).pos (D.shrink s).path (D.shrink s).inj) ∧
      ∃ Φ : (D.shrink s).graph.cyclesZ ≃ₗ[ℤ] H1 ℤ M,
        ∀ z, (Φ z).val = (D.shrink s).graph.pathMap ℤ
          (D.shrink s).pos (D.shrink s).path z.val := by
  rcases Nat.eq_zero_or_pos (modTwoRank M) with hq | hq
  · let s : Finset E := ∅
    let _ : IsEmpty ↥s := ⟨fun i ↦ Finset.notMem_empty i.val i.property⟩
    let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
    let _ : Subsingleton (H1 F₂ M) := (Module.finrank_zero_iff (R := F₂)).mp hq
    let B := surface_integral_basis ho
    let _ : Subsingleton (H1 ℤ M) :=
      ⟨fun _ _ ↦ B.ext_elem (fun i ↦ by have := i.isLt; omega)⟩
    refine ⟨s,D.length_shrink s,⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩,LinearEquiv.ofSubsingleton _ _,?_⟩
    intro z
    rw [Subsingleton.elim z 0,map_zero]
    exact (map_zero _).symm
  obtain ⟨s,_,h,⟨Q⟩⟩ := D.embedded_positive (SignedVolume.choose ho) hr hd hon hq
  exact ⟨s,h,Q.modBij,Q.intMap,Q.intMap_eq⟩

end BKP.CoreIntegral.Drawing
