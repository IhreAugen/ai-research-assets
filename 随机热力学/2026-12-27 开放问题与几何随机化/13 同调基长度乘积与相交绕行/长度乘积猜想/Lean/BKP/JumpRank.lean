module

public import BKP.Germ

/-!
# 穿过一条缝最多增加一个读数

固定一链读数 E。假设全部避缝路径的读数为零。每张坐标图上的原函数
在缝的每一侧局部常值，两侧值之差是读数跨过这条缝的跳变量。
换侧只改变符号，在模二系数下连单侧缝也给出一个不依赖局部坐标的跳变量。
若全部跳变量被另一个线性映射消去，则复合后的读数在每个一循环上为零。
-/

@[expose] public noncomputable section
namespace BKP.Germ
open Set Filter Function unitInterval Singular Intersection
open scoped Topology
variable {X V W ι : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
  {E : ChainsMod F₂ X →ₗ[F₂] V} {C : Set X}

def Silent (E : ChainsMod F₂ X →ₗ[F₂] V) (C : Set X) : Prop :=
  ∀ {x y : X} (p : Path x y), (∀ t, p t ∉ C) → E (edge F₂ p.toContinuousMap) = 0

namespace Atlas

variable (P : Atlas E) (S : Sides C ι)

def JumpAt (x : X) (z : V) : Prop :=
  ∃ i, x ∈ P.U i ∧ ∃ j, x ∈ S.U j ∧ ∃ v : F₂ → V, v 1 - v 0 = z ∧
    ∀ᶠ y in 𝓝 x, y ∉ C → P.val i y = v (S.side j y)

theorem quiet (hc : IsClosed C) (h : Silent E C) (i x : X)
    (hi : x ∈ P.U i) (hx : x ∉ C) : ∀ᶠ y in 𝓝 x, P.val i y = P.val i x := by
  obtain ⟨U,⟨hu,hw,hp⟩,hs⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
    (inter_mem ((P.isOpen i).mem_nhds hi) (hc.isOpen_compl.mem_nhds hx))
  filter_upwards [hu.mem_nhds hw] with y hy
  let w := hp.joinedIn x hw y hy
  apply sub_eq_zero.mp
  rw [← P.inc i w.somePath (fun t => (hs (w.somePath_mem t)).1)]
  exact h _ (fun t => (hs (w.somePath_mem t)).2)

theorem exists_jump (hc : IsClosed C) (h : Silent E C) (x : X) (hx : x ∈ C) :
    ∃ z, P.JumpAt S x z := by
  obtain ⟨j,hj⟩ := S.cover x
  obtain ⟨U,hu,hs,hU⟩ := S.split j x hj hx (P.U x) ((P.isOpen x).mem_nhds (P.center x))
  choose y hy using fun a => (hU a).nonempty
  let v := fun a => P.val x (y a)
  refine ⟨v 1 - v 0,x,P.center x,j,hj,v,rfl,?_⟩
  filter_upwards [hu] with z hz
  intro hn
  apply constant_on (hU (S.side j z)).isPreconnected (P.val x) _
    (show z ∈ _ from ⟨hz,hn,rfl⟩) (hy _)
  intro w hw
  exact (P.quiet hc h x w (hs hw.1) hw.2.1).filter_mono nhdsWithin_le_nhds

omit [Module F₂ V] in
private theorem swap_sub (v : F₂ → V) (a b : F₂) (hab : a ≠ b)
    (hv : ∀ t : V, -t = t) : v a - v b = v 1 - v 0 := by
  rcases (show ∀ u : F₂, u = 0 ∨ u = 1 by decide) a with rfl | rfl <;>
    rcases (show ∀ u : F₂, u = 0 ∨ u = 1 by decide) b with rfl | rfl
  · exact (hab rfl).elim
  · rw [← neg_sub (v 1) (v 0), hv]
  · rfl
  · exact (hab rfl).elim

theorem jump_unique (x : X) (hx : x ∈ C) {a b : V}
    (ha : P.JumpAt S x a) (hb : P.JumpAt S x b) : a = b := by
  obtain ⟨i,hi,j,hj,v,rfl,hv⟩ := ha
  obtain ⟨k,hk,l,hl,w,rfl,hw⟩ := hb
  obtain ⟨c,hc⟩ := S.overlap j l x hj hl
  have h := (P.shifts i k x hi hk).and (hv.and (hw.and hc))
  obtain ⟨_,_,hs,hu⟩ := S.split j x hj hx _ h
  choose z hz using fun m => (hu m).nonempty
  have H (m : F₂) : v m - P.val i x = w (S.side l (z m)) - P.val k x ∧
      m - S.side l (z m) = c := by
    obtain ⟨t,r,s,u⟩ := hs (hz m).1
    rw [r (hz m).2.1,s (hz m).2.1,(hz m).2.2] at t
    refine ⟨t,?_⟩
    simpa only [(hz m).2.2] using u (hz m).2.1
  have hd : S.side l (z 1) ≠ S.side l (z 0) := by
    intro he
    have hs' := (H 1).2.trans (H 0).2.symm
    rw [he] at hs'
    exact one_ne_zero (sub_left_inj.mp hs')
  have hm (t : V) : -t = t := by
    rw [← neg_one_smul F₂,show (-1 : F₂) = 1 by decide, one_smul]
  rw [← swap_sub w _ _ hd hm,← sub_sub_sub_cancel_right (v 1) (v 0) (P.val i x),
    (H 1).1,(H 0).1,sub_sub_sub_cancel_right]

variable (hc : IsClosed C) (h : Silent E C)

/- 缝上点的跳变，缝外取零。 -/
open Classical in
def jump (hc : IsClosed C) (h : Silent E C) (x : X) : V :=
  if hx : x ∈ C then Classical.choose (P.exists_jump S hc h x hx) else 0

theorem jump_at (x : X) (hx : x ∈ C) : P.JumpAt S x (P.jump S hc h x) := by
  unfold jump
  rw [dite_eq_left hx]
  exact Classical.choose_spec (P.exists_jump S hc h x hx)

theorem jump_constant {D : Set X} (hd : IsPreconnected D) (hs : D ⊆ C)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) : P.jump S hc h x = P.jump S hc h y := by
  apply constant_on hd _ _ hx hy
  intro z hz
  obtain ⟨i,hi,j,hj,v,hv,hh⟩ := P.jump_at S hc h z (hs hz)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((P.isOpen i).mem_nhds hi),
    mem_nhdsWithin_of_mem_nhds ((S.isOpen j).mem_nhds hj),
    mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hh)] with w hw hi' hj' hh'
  exact P.jump_unique S w (hs hw) (P.jump_at S hc h w (hs hw)) ⟨i,hi',j,hj',v,hv,hh'⟩

variable (T : V →ₗ[F₂] W) (hk : ∀ x ∈ C, T (P.jump S hc h x) = 0)

include hk in
theorem collapsed (x : X) :
    ∃ d : W, ∀ᶠ y in 𝓝 x, y ∉ C → T (P.val x y) = d := by
  by_cases hx : x ∈ C
  · obtain ⟨i,hi,j,hj,v,he,hv⟩ := P.jump_at S hc h x hx
    have hz := hk x hx
    rw [← he,map_sub,sub_eq_zero] at hz
    have hw (a : F₂) : T (v a) = T (v 0) := by
      rcases (show ∀ u : F₂, u = 0 ∨ u = 1 by decide) a with rfl|rfl
      · rfl
      · exact hz
    refine ⟨T (v 0) - T (P.val i x) + T (P.val x x),?_⟩
    filter_upwards [P.shifts x i x (P.center x) hi,hv] with y hy hv'
    intro hn
    have ht := congrArg T hy
    rw [map_sub,map_sub,hv' hn,hw] at ht
    exact sub_eq_iff_eq_add.mp ht
  refine ⟨T (P.val x x),?_⟩
  filter_upwards [P.quiet hc h x x (P.center x) hx] with y hy
  exact fun _ => congrArg T hy

/- 每张图的常值部分减去后，新原函数在稠密的开补集上取零。
在任意交叠点附近找一个这样的点，便得到两个原函数在交叠点本身也相等。 -/
include hk in
theorem collapsed_potential :
    ∃ g : X → W, (∀ x, x ∉ C → g x = 0) ∧
      ∀ x, ∃ U ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) →
        (T.comp E) (edge F₂ p.toContinuousMap) = g b - g a := by
  choose d hd using P.collapsed S hc h T hk
  let g := fun x => T (P.val x x) - d x
  have hv (x : X) : ∀ᶠ y in 𝓝 x, y ∈ P.U x ∧ g y = T (P.val x y) - d x := by
    filter_upwards [(P.isOpen x).mem_nhds (P.center x),
      eventually_eventually_nhds.mpr (hd x)] with y hy hd'
    refine ⟨hy,?_⟩
    obtain ⟨z,hz,hx',hy',he⟩ := S.dense_off.inter_nhds_nonempty
      (hd'.and ((hd y).and (P.shifts x y y hy (P.center y))))
    have ht := congrArg T he
    rw [map_sub,map_sub,hx' hz,hy' hz] at ht
    simpa only [neg_sub,g] using congrArg Neg.neg ht.symm
  refine ⟨g,?_,?_⟩
  · intro x hx
    exact sub_eq_zero.mpr ((hd x).self_of_nhds hx)
  intro x
  refine ⟨{z | z ∈ P.U x ∧ g z = T (P.val x z) - d x},hv x,?_⟩
  intro a b p hp
  have ha : a ∈ {z | z ∈ P.U x ∧ g z = T (P.val x z) - d x} := by simpa using hp 0
  have hb : b ∈ {z | z ∈ P.U x ∧ g z = T (P.val x z) - d x} := by simpa using hp 1
  rw [LinearMap.comp_apply,P.inc x p (fun t => (hp t).1),map_sub,ha.2,hb.2,
    sub_sub_sub_cancel_right]

include hk in
theorem collapsed_zero (u : H1 F₂ X) : T (E u.val) = 0 := by
  obtain ⟨g,_,hg⟩ := P.collapsed_potential S hc h T hk
  exact zero_on_cycles (T.comp E) g hg u

include hk in
theorem collapsed_arc {a b : X} (ha : a ∉ C) (hb : b ∉ C) (p : Path a b) :
    T (E (edge F₂ p.toContinuousMap)) = 0 := by
  obtain ⟨g,ho,hg⟩ := P.collapsed_potential S hc h T hk
  exact (path_local (T.comp E) g hg p).trans (by rw [ho a ha,ho b hb,sub_zero])

/- 每个连通分量只贡献一个可能的跳变量。 -/
include S hc h P in
theorem rank_data {κ : Type*} (D : κ → Set X)
    (hd : ∀ i, IsConnected (D i)) (hu : C = ⋃ i, D i) :
    ∃ b : κ → V, LinearMap.range (E.domRestrict (cyclesMod F₂ X)) ≤
      Submodule.span F₂ (range b) ∧
      ∀ {a d : X}, a ∉ C → d ∉ C → ∀ p : Path a d,
        E (edge F₂ p.toContinuousMap) ∈ Submodule.span F₂ (range b) := by
  choose x hx using fun i => (hd i).nonempty
  let b := fun i => P.jump S hc h (x i)
  let W := Submodule.span F₂ (range b)
  have hk (y : X) (hy : y ∈ C) : W.mkQ (P.jump S hc h y) = 0 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hu ▸ hy : y ∈ ⋃ i, D i)
    have hs : D i ⊆ C := by rw [hu]; exact subset_iUnion D i
    rw [P.jump_constant S hc h (hd i).isPreconnected hs hi (hx i)]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨b,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).mp (P.collapsed_zero S hc h W.mkQ hk u)
  intro a d ha hd' p
  exact (Submodule.Quotient.mk_eq_zero W).mp (P.collapsed_arc S hc h W.mkQ hk ha hd' p)

include S hc h P in
theorem rank_bound {κ : Type*} [Fintype κ] (D : κ → Set X)
    (hd : ∀ i, IsConnected (D i)) (hu : C = ⋃ i, D i) :
    Module.finrank F₂ (LinearMap.range (E.domRestrict (cyclesMod F₂ X))) ≤ Fintype.card κ := by
  obtain ⟨b,hb,_⟩ := P.rank_data S hc h D hd hu
  let _ := Module.Finite.span_of_finite F₂ (finite_range b)
  exact (Submodule.finrank_mono hb).trans (finrank_range_le_card b)

end Atlas

end BKP.Germ
