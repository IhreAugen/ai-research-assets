module

public import BKP.JumpRank
public import BKP.Seams

/-!
# 从开补集到全曲面，同调的余维

把模三角边界的一链群再对开补集中的全部一链取商。
限制到原曲面的一循环，所得同态的核恰是开补集的同调像。
因此 JumpRank 中每条缝至多一个跳变量的估计可以直接用于奇异同调。
-/

@[expose] public noncomputable section
namespace BKP.Germ
open Set Filter Function unitInterval Singular Intersection Module
open scoped Topology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def outside (f : C(Y,X)) := LinearMap.range (pushChains F₂ f)

theorem cycle_of_image (f : C(Y,X)) (hf : Injective f) (z : ChainsMod F₂ Y)
    (hz : pushChains F₂ f z ∈ cyclesMod F₂ X) : z ∈ cyclesMod F₂ Y := by
  obtain ⟨e,rfl⟩ := (boundaries F₂ Y).mkQ_surjective z
  obtain ⟨d,hd,he⟩ := hz
  rw [push_mk,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at he
  have h := LinearMap.mem_ker.mp (cycles_contain_boundaries F₂ X he)
  rw [map_sub,push_boundary,LinearMap.mem_ker.mp hd,zero_sub,neg_eq_zero] at h
  refine ⟨e,LinearMap.mem_ker.mpr ?_,rfl⟩
  apply Finsupp.mapDomain_injective hf
  rw [← Finsupp.lmapDomain_apply _ F₂, h]
  simp

theorem ker_outside (f : C(Y,X)) (hf : Injective f) :
    LinearMap.ker ((outside f).mkQ.domRestrict (cyclesMod F₂ X)) =
      LinearMap.range (induced F₂ f) := by
  ext z
  rw [LinearMap.mem_ker]
  change (outside f).mkQ z.val = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨e,he⟩
    have h := cycle_of_image f hf e (he.symm ▸ z.property)
    exact ⟨⟨e,h⟩,Subtype.ext he⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e.val,rfl⟩

variable {M : Type*} [MetricSpace M]

theorem outside_silent (C : Set M) : Silent (outside (Seam.into Cᶜ)).mkQ C := by
  intro x y p hp
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  let u : C(I,↥Cᶜ) := ⟨fun t => ⟨p t, hp t⟩,p.continuous.subtype_mk hp⟩
  exact ⟨edge F₂ u,(push_edge F₂ (Seam.into Cᶜ) u)⟩

/-- 满足局部两侧条件的闭集由有限多个连通子集覆盖，就有开补集的余维估计。
无需开补集连通，也不使用交数的非退化性。 -/
theorem codim_bound [CompactSpace M] [ChartedSpace Plane M]
    [Module.Finite F₂ (H1 F₂ M)] {C : Set M} (hc : IsClosed C)
    (S : Sides C ι) {κ : Type*} [Fintype κ] (D : κ → Set M)
    (hd : ∀ i, IsConnected (D i)) (hu : C = ⋃ i, D i) :
    modTwoRank M ≤ finrank F₂ (LinearMap.range (induced F₂ (Seam.into Cᶜ))) +
      Fintype.card κ := by
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  let E := (outside (Seam.into Cᶜ)).mkQ
  have h := (atlas E).rank_bound S hc (outside_silent C) D hd hu
  have he := LinearMap.finrank_range_add_finrank_ker (E.domRestrict (cyclesMod F₂ M))
  rw [ker_outside (Seam.into Cᶜ) Subtype.val_injective] at he
  exact he.symm.le.trans ((Nat.add_le_add_right h _).trans_eq (Nat.add_comm _ _))

end BKP.Germ
