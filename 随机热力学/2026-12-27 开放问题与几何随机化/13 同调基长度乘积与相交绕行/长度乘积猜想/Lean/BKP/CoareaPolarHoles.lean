module

public import BKP.CoareaPolarZero

/-!
# 去孔时的有向边界求和

参考域和待研究域同时挖去一个小孔。两处的共同孔边界
方向相同，于是相减时整条孔边界消掉。各参考域数值无需
事先给定符号，正向图已在边界参数上选好符号。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour.Family.Split

namespace Good

variable {S : Type*} [MetricSpace S] [ChartedSpace Plane S] {ρ : X → S}

theorem spin_agree (H : Good vol U) (G : Good vol V) (A : Family (frontier U))
    (B : Family (frontier V)) (i : A.Idx) (j : B.Idx) (hp : A.p i = B.p j)
    (he : ∀ y ∈ range (B.p j).2, U =ᶠ[𝓝 y] V) : H.spin A i = G.spin B j := by
  have hr := H.runs A i
  rw [hp] at hr
  have ht : half ∈ Ioo (0:I) 1 := by change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1; norm_num
  exact (hr half ht).unique (G.runs B j half ht) H.opened G.opened
    (he _ (mem_range_self half)) (B.p j).2.continuous ht

theorem spin_opposite (H : Good vol U) (G : Good vol V) (A : Family (frontier U))
    (B : Family (frontier V)) (i : A.Idx) (j : B.Idx) (hp : A.p i = B.p j)
    (he : ∀ y ∈ range (B.p j).2, (closure U)ᶜ =ᶠ[𝓝 y] V) :
    (!H.spin A i) = G.spin B j := by
  have hr := H.runs A i
  rw [hp] at hr
  have ht : half ∈ Ioo (0:I) 1 := by change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1; norm_num
  exact ((hr half ht).other H.opened).unique (G.runs B j half ht)
    isClosed_closure.isOpen_compl G.opened
    (he _ (mem_range_self half)) (B.p j).2.continuous ht

omit [ChartedSpace Plane S] in
theorem combine_total (H : Good vol U) (G : Good vol V) (hs : Vᶜ ⊆ U)
    (A : Family (frontier U)) (B : Family (frontier V))
    (he : frontier (U ∩ V) = frontier U ∪ frontier V)
    (hd : Disjoint (frontier U) (frontier V))
    (ha : ContinuousOn ρ (frontier U)) (hb : ContinuousOn ρ (frontier V))
    (hc : ContinuousOn ρ (frontier (U ∩ V))) :
    (H.remove G hs).total (A.combine B he hd) hc = H.total A ha + G.total B hb := by
  let D := A.combine B he hd
  let K := H.remove G hs
  have hl (i : A.Idx) : K.spin D (.inl i) = H.spin A i := by
    apply K.spin_agree H _ _ _ _ rfl
    intro y hy
    have hv : y ∈ V := by_contra fun hn ↦
      (A.subset i hy).2 (by rw [H.opened.interior_eq]; exact hs hn)
    filter_upwards [G.opened.mem_nhds hv] with z hz
    exact and_iff_left hz
  have hr (i : B.Idx) : K.spin D (.inr i) = G.spin B i := by
    apply K.spin_agree G _ _ _ _ rfl
    intro y hy
    have hu : y ∈ U := hs (fun hn ↦
      (B.subset i hy).2 (by rw [G.opened.interior_eq]; exact hn))
    filter_upwards [H.opened.mem_nhds hu] with z hz
    exact and_iff_right hz
  change ∑ i : A.Idx ⊕ B.Idx, sign (K.spin D i) • loopClass ℤ (D.mapped hc i).2 = _
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun i _ ↦ by rw [hl]; rfl))
    (Finset.sum_congr rfl (fun i _ ↦ by rw [hr]; rfl))

theorem all (vol : TopForm X) : Good vol univ := by
  refine ⟨⟨isOpen_univ,?_,?_⟩,?_⟩ <;> simp

end Good

variable {S ι : Type*} [MetricSpace S] [ChartedSpace Plane S] {ρ : X → S}
  {p : ι → X} {s : Finset ι}

structure Hole (vol : TopForm X) (p : ι → X) (i : ι) where
  U : Set X
  good : Good vol U
  contains : Encloses p U {i}
  family : Family (frontier U)

omit [ChartedSpace Plane S] in
def Hole.value {i : ι} (R : Hole vol p i) (h : ContinuousOn ρ (range p)ᶜ) : H1 ℤ S :=
  R.good.total R.family (h.mono (R.contains.away R.good.opened))

variable [IsManifold J ∞ X] [CompactSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]

/-- 给定任意开邻域 O，删去一个包含 x 的闭小块，其补集 V 仍有正则边界。 -/
theorem small_hole (hv : Orientation vol) {x : X} {O : Set X} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set X, Good vol V ∧ x ∉ closure V ∧ Vᶜ ⊆ O := by
  have hs : ({x} : Set X) ⊆ interior O := by rwa [ho.interior_eq,singleton_subset_iff]
  obtain ⟨f,hf,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) isClosed_singleton hs
  obtain ⟨t,ht,hV,_⟩ := (Good.all vol).cut hv f.contMDiff zero_lt_one
  rw [univ_inter] at hV
  refine ⟨{y | f y < t},hV,?_,?_⟩
  · have hsub : closure {y | f y < t} ⊆ {y | f y ≤ t} :=
      closure_minimal (fun y h ↦ (show f y < t from h).le)
        (isClosed_le f.contMDiff.continuous continuous_const)
    intro h
    have hi : f x = 1 := hf.self_of_nhdsSet x (mem_singleton _)
    exact ht.2.not_ge (hi.ge.trans (hsub h))
  · intro y hy
    by_contra hn
    exact hy ((hz y hn).trans_lt ht.1)


/-- 每个内点极点贡献一次局部边界类。对同一组奇点可以任意更换参考域。 -/
theorem total_poles (hv : Orientation vol) (R : ∀ i, Hole vol p i) (h : ContinuousOn ρ (range p)ᶜ)
    (H : Good vol U) (A : Family (frontier U)) (hs : Encloses p U s) :
    H.total A (h.mono (hs.away H.opened)) = ∑ i ∈ s, (R i).value h := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have he : closure U ⊆ (range p)ᶜ := by
      rintro _ hx ⟨i,rfl⟩
      exact Finset.notMem_empty i (hs.only i hx)
    rw [Finset.sum_empty]
    exact Good.total_zero hv H A (h.mono he)
  | @insert i s hi ih =>
    let D := R i
    have hx := hs.hit i (Finset.mem_insert_self i s)
    have hx' := D.contains.hit i (Finset.mem_singleton_self i)
    obtain ⟨V,G,hout,hsub⟩ := small_hole hv (H.opened.inter D.good.opened) ⟨hx,hx'⟩
    have hu : Vᶜ ⊆ U := hsub.trans inter_subset_left
    have hd : Vᶜ ⊆ D.U := hsub.trans inter_subset_right
    have hrest : ∀ j, j ≠ i → p j ∈ V := by
      intro j hj
      by_contra he
      exact hj (Finset.mem_singleton.mp (D.contains.only j (subset_closure (hd he))))
    have hs' : Encloses p (U ∩ V) s := by
      constructor
      · intro j hj
        exact ⟨hs.hit j (Finset.mem_insert_of_mem hj),hrest j (fun he ↦ hi (he ▸ hj))⟩
      · intro j hj
        rcases Finset.mem_insert.mp (hs.only j (closure_mono inter_subset_left hj)) with he|he
        · subst j
          exact (hout (closure_mono inter_subset_right hj)).elim
        exact he
    have hzero : closure (D.U ∩ V) ⊆ (range p)ᶜ := by
      rintro _ hj ⟨j,rfl⟩
      have he := Finset.mem_singleton.mp (D.contains.only j (closure_mono inter_subset_left hj))
      subst j
      exact hout (closure_mono inter_subset_right hj)
    have haway : frontier V ⊆ (range p)ᶜ := by
      rintro _ hj ⟨j,rfl⟩
      by_cases he : j = i
      · subst j
        exact hout hj.1
      exact hj.2 (by rw [G.opened.interior_eq]; exact hrest j he)
    obtain ⟨B⟩ := G.family
    obtain ⟨eu,du⟩ := inside_boundary H.opened G.opened hu
    obtain ⟨ed,dd⟩ := inside_boundary D.good.opened G.opened hd
    have h₁ := ih (H.remove G hu) (A.combine B eu du) hs'
    have h₂ := Good.total_zero hv (D.good.remove G hd) (D.family.combine B ed dd) (h.mono hzero)
    rw [H.combine_total G hu A B eu du (h.mono (hs.away H.opened)) (h.mono haway)] at h₁
    rw [D.good.combine_total G hd D.family B ed dd (h.mono (D.contains.away D.good.opened))
      (h.mono haway)] at h₂
    have hb : (R i).value h = -G.total B (h.mono haway) :=
      eq_neg_of_add_eq_zero_left h₂
    rw [Finset.sum_insert hi,hb,← h₁]
    abel

end BKP.Coarea.Oriented
