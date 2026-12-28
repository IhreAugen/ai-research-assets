module

public import BKP.IntersectionSeam

/-!
# 局部侧别在开嵌入下的自然性

若两个开嵌入把同一个闭集带到局部可分侧的曲线，抽回的局部侧别可相差换标。
在稠密补集上比较两者，再用原函数的差在图之间局部常值来延拓。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Topology
open scoped Topology

variable {X Y Z ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


namespace Sides

variable {C : Set X} {D : Set Y} {F : Set Z}
  (S : Sides D ι) (f : C(X,Y)) (hf : IsOpenEmbedding f)
  (he : ∀ x, x ∈ C ↔ f x ∈ D)

include hf he in
/-- 小邻域中的两侧从目标空间拉回，开性保证不会丢掉任何一侧。 -/
def pull : Sides C ι where
  U i := f ⁻¹' S.U i
  isOpen i := (S.isOpen i).preimage f.continuous
  cover x := S.cover (f x)
  side i x := S.side i (f x)
  off i x hi hx := by
    filter_upwards [f.continuous.continuousAt.eventually (S.off i _ hi (mt (he _).mpr hx))]
      with y hy
    exact ⟨mt (he _).mp hy.1,hy.2⟩
  split i x hi hx W hw := by
    obtain ⟨V,hv,hW,hV⟩ := S.split i (f x) hi ((he x).mp hx)
      (f '' W) (hf.isOpenMap.image_mem_nhds hw)
    refine ⟨f ⁻¹' V,f.continuous.continuousAt.preimage_mem_nhds hv,?_,?_⟩
    · rintro y hy
      obtain ⟨z,hz,heq⟩ := hW hy
      exact hf.injective heq ▸ hz
    intro a
    let U := {y | y ∈ f ⁻¹' V ∧ y ∉ C ∧ S.side i (f y) = a}
    have hu : f '' U = {y | y ∈ V ∧ y ∉ D ∧ S.side i y = a} := by
      ext y
      constructor
      · rintro ⟨z,⟨hz,hc,ha⟩,rfl⟩
        exact ⟨hz,mt (he _).mpr hc,ha⟩
      rintro ⟨hy,hc,ha⟩
      obtain ⟨z,_,rfl⟩ := hW hy
      exact ⟨z,⟨hy,mt (he _).mp hc,ha⟩,rfl⟩
    have H : IsConnected (f '' U) := hu.symm ▸ hV a
    exact ⟨Set.image_nonempty.mp H.nonempty,hf.isEmbedding.isInducing.isPreconnected_image.mp
      H.isPreconnected⟩

/-- 不同指标集的标记并成一套，以便在同一个点比较两者。 -/
def combine (A : Sides C ι) (B : Sides C κ) : Sides C (ι ⊕ κ) where
  U := Sum.elim A.U B.U
  isOpen i := by cases i with
    | inl j => exact A.isOpen j
    | inr j => exact B.isOpen j
  cover x := by
    obtain ⟨i,hi⟩ := A.cover x
    exact ⟨.inl i,hi⟩
  side := Sum.elim A.side B.side
  off i := by cases i with
    | inl j => exact A.off j
    | inr j => exact B.off j
  split i := by cases i with
    | inl j => exact A.split j
    | inr j => exact B.split j

end Sides

namespace Potential

variable (A : Potential X ι F₂) (B : Potential X κ F₂)

/-- 仅知两套原函数的差在稠密集上局部常值，就能选取一个任意点函数，
使它们相差此函数和一个局部常数。 -/
theorem correction {W : Set X} (hw : Dense W)
    (h : ∀ i j x, x ∈ A.U i → x ∈ B.U j → ∃ r,
      ∀ᶠ y in 𝓝 x, y ∈ W → A.value i y - B.value j y = r) :
    ∃ g : X → F₂, ∀ i j x, x ∈ A.U i → x ∈ B.U j →
      ∀ᶠ y in 𝓝 x, A.value i y - B.value j y - g y = A.value i x - B.value j x - g x := by
  have hex (x : X) : ∃ a : F₂, ∀ i j, x ∈ A.U i → x ∈ B.U j →
      ∀ᶠ y in 𝓝 x, y ∈ W → A.value i y - B.value j y = A.value i x - B.value j x - a := by
    obtain ⟨u,hu⟩ := A.cover x
    obtain ⟨v,hv⟩ := B.cover x
    obtain ⟨r,hr⟩ := h u v x hu hv
    refine ⟨A.value u x - B.value v x - r,?_⟩
    intro i j hi hj
    filter_upwards [hr,A.shifts i u x hi hu,B.shifts j v x hj hv] with y hy h₁ h₂ hy'
    linear_combination h₁ - h₂ + hy hy'
  choose g hg using hex
  refine ⟨g,?_⟩
  intro i j x hi hj
  filter_upwards [eventually_eventually_nhds.mpr (hg x i j hi hj),
    (A.isOpen i).mem_nhds hi,(B.isOpen j).mem_nhds hj] with y hy hi' hj'
  obtain ⟨z,hz,h₁,h₂⟩ := hw.inter_nhds_nonempty ((hg y i j hi' hj').and hy)
  exact (h₁ hz).symm.trans (h₂ hz)

def pull (P : Potential Y ι F₂) (f : C(X,Y)) : Potential X ι F₂ where
  U i := f ⁻¹' P.U i
  isOpen i := (P.isOpen i).preimage f.continuous
  cover x := P.cover (f x)
  value i x := P.value i (f x)
  shifts i j _ hi hj := f.continuous.continuousAt.eventually (P.shifts i j _ hi hj)

end Potential

namespace Potential

theorem image_increment (P : Potential Y ι F₂) (f : C(X,Y))
    {a b : X} (p : Path a b) {i : ι} (hp : ∀ t, p t ∈ (P.pull f).U i) :
    P.onChains (pushChains F₂ f (edge F₂ p.toContinuousMap)) =
      (P.pull f).value i b - (P.pull f).value i a := by
  rw [push_edge,P.eval_edge,integral,P.inc_chart _ isPreconnected_univ
    (i := i) (fun t _ => hp t) (mem_univ _) (mem_univ _)]
  change P.value i (f (p 1)) - P.value i (f (p 0)) = _
  rw [p.target,p.source]
  rfl

/-- 两个映射在同一开域内所给的局部增量若在稠密集上仅相差常数，
则对每个奇异循环的读数一致。 -/
theorem induced_of_dense (P : Potential Y ι F₂) (Q : Potential Z κ F₂)
    (f : C(X,Y)) (g : C(X,Z)) {W : Set X} (hw : Dense W)
    (h : ∀ i j x, f x ∈ P.U i → g x ∈ Q.U j → ∃ r,
      ∀ᶠ y in 𝓝 x, y ∈ W → P.value i (f y) - Q.value j (g y) = r) (u : H1 F₂ X) :
    P.functional (induced F₂ f u) = Q.functional (induced F₂ g u) := by
  let A := P.pull f
  let B := Q.pull g
  obtain ⟨k,hk⟩ := A.correction B hw h
  let E := (P.onChains.comp (pushChains F₂ f)) - (Q.onChains.comp (pushChains F₂ g))
  apply sub_eq_zero.mp
  change E u.val = 0
  refine Germ.zero_on_cycles E k ?_ u
  intro x
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨j,hj⟩ := B.cover x
  let V := {y | A.value i y - B.value j y - k y = A.value i x - B.value j x - k x}
  refine ⟨V ∩ (A.U i ∩ B.U j),inter_mem (hk i j x hi hj)
    (inter_mem ((A.isOpen i).mem_nhds hi) ((B.isOpen j).mem_nhds hj)),?_⟩
  intro a b p hp
  have ha : a ∈ V := p.source ▸ (hp 0).1
  have hb : b ∈ V := p.target ▸ (hp 1).1
  unfold E
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    P.image_increment f p (i := i) (fun t => (hp t).2.1),
    Q.image_increment g p (i := j) (fun t => (hp t).2.2)]
  change A.value i b - A.value i a - (B.value j b - B.value j a) = _
  change A.value i a - B.value j a - k a = _ at ha
  change A.value i b - B.value j b - k b = _ at hb
  linear_combination hb - ha

end Potential

namespace Sides

/-- 一条内点曲线在两个环境中的交点泛函一致。
不需映射可微，也不要求待测循环是单条闭路。 -/
theorem transported {C : Set X} {D : Set Y} {F : Set Z}
    (S : Sides D ι) (T : Sides F κ) (f : C(X,Y)) (g : C(X,Z))
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (he : ∀ x, x ∈ C ↔ f x ∈ D) (he' : ∀ x, x ∈ C ↔ g x ∈ F) (u : H1 F₂ X) :
    S.parity (induced F₂ f u) = T.parity (induced F₂ g u) := by
  let R := combine (S.pull f hf he) (T.pull g hg he')
  apply S.potential.induced_of_dense T.potential f g R.dense_off _ u
  intro i j x hi hj
  obtain ⟨r,hr⟩ := R.overlap (.inl i) (.inr j) x hi hj
  refine ⟨r,?_⟩
  filter_upwards [hr,f.continuous.continuousAt.eventually ((S.isOpen i).eventually_mem hi),
    g.continuous.continuousAt.eventually ((T.isOpen j).eventually_mem hj)] with y hy hy' hy'' hn
  change S.potentialValue i (f y) - T.potentialValue j (g y) = _
  rw [S.value_off i _ hy' (mt (he y).mpr hn),T.value_off j _ hy'' (mt (he' y).mpr hn)]
  exact hy hn

end Sides

end BKP.Intersection
