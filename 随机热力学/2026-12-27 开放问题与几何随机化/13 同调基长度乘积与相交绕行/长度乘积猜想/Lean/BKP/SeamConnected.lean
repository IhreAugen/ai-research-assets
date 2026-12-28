module

public import BKP.SeamFlat
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# 哪些同调类可以避开整组缝，为什么切开后仍然连通

开补集中的类和每条缝相交为零。如果这些相交条件彼此独立，上一节的
余维上界迫使所有跳变量都已经由闭路实现。特别地，两个补集内点之间
的任意路径，在相对一链群中都等于一循环，故两端在补集中仍可连接。
-/

@[expose] public noncomputable section
namespace BKP.Germ
open Set Filter Function unitInterval Singular Intersection Module
open scoped Topology Classical
variable {X : Type*} [MetricSpace X] {U : Set X}

/-- 用一个道路分量的指示函数来计算一链边界。 -/
theorem test_component {a b : X} (ha : a ∈ U) (p : Path a b)
    (he : (outside (Seam.into U)).mkQ (edge F₂ p.toContinuousMap) ∈
      LinearMap.range ((outside (Seam.into U)).mkQ.domRestrict (cyclesMod F₂ X))) :
    JoinedIn U a b := by
  let f := fun x => if JoinedIn U a x then (1 : F₂) else 0
  let T := Finsupp.linearCombination F₂ f
  have zero (e : Edges F₂ ↥U) : T (boundary F₂ X (pushEdges F₂ (Seam.into U) e)) = 0 := by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]
    | single q r =>
      let u : Path (q 0).val (q 1).val := ⟨(Seam.into U).comp q,rfl,rfl⟩
      have hq : JoinedIn U (q 0).val (q 1).val := ⟨u,fun t => (q t).property⟩
      have hf : f (q 1) = f (q 0) :=
        if_congr ⟨fun h => h.trans hq.symm,fun h => h.trans hq⟩ rfl rfl
      rw [show Finsupp.single q r = r • generator F₂ q by simp [generator],
        map_smul,push_generator,map_smul,boundary_generator,map_smul,map_sub]
      simp only [T,Finsupp.linearCombination_single,one_smul]
      change r • (f (q 1) - f (q 0)) = 0
      rw [hf,sub_self,smul_zero]
  obtain ⟨z,hz⟩ := he
  obtain ⟨d,hd,hd'⟩ := z.property
  change (outside (Seam.into U)).mkQ z.val =
    (outside (Seam.into U)).mkQ (edge F₂ p.toContinuousMap) at hz
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at hz
  obtain ⟨w,hw⟩ := hz
  obtain ⟨e,rfl⟩ := (boundaries F₂ ↥U).mkQ_surjective w
  rw [push_mk,← hd',edge,← map_sub,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq] at hw
  have h := congrArg T (LinearMap.mem_ker.mp (cycles_contain_boundaries F₂ X hw))
  rw [map_sub,map_sub,map_sub,LinearMap.mem_ker.mp hd,boundary_generator,zero] at h
  by_contra hn
  simp [T,f,hn,JoinedIn.refl ha] at h

variable [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]
  [Module.Finite F₂ (H1 F₂ X)] {C : Set X} {ι κ : Type*} [Fintype κ]

theorem connected_of_full (hc : IsClosed C) (S : Sides C ι)
    (D : κ → Set X) (hd : ∀ i, IsConnected (D i)) (hu : C = ⋃ i, D i)
    (hr : finrank F₂ (LinearMap.range (induced F₂ (Seam.into Cᶜ))) + Fintype.card κ =
      modTwoRank X) : IsPathConnected Cᶜ := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  let _ : PathConnectedSpace X := .of_locallyPathConnectedSpace
  let E := (outside (Seam.into Cᶜ)).mkQ
  obtain ⟨b,hb,hp⟩ := (atlas E).rank_data S hc (outside_silent C) D hd hu
  have he := LinearMap.finrank_range_add_finrank_ker (E.domRestrict (cyclesMod F₂ X))
  rw [ker_outside (Seam.into Cᶜ) Subtype.val_injective] at he
  have hf : Fintype.card κ = finrank F₂ (LinearMap.range (E.domRestrict (cyclesMod F₂ X))) :=
    Nat.add_left_cancel (hr.trans (he.symm.trans (Nat.add_comm _ _)))
  let _ := Module.Finite.span_of_finite F₂ (finite_range b)
  have heq := Submodule.eq_of_le_of_finrank_le hb ((finrank_range_le_card b).trans_eq hf)
  obtain ⟨x,hx⟩ := S.dense_off.nonempty
  refine ⟨x,hx,?_⟩
  intro y hy
  apply test_component hx (PathConnectedSpace.somePath x y)
  rw [heq]
  exact hp hx hy _

end BKP.Germ
