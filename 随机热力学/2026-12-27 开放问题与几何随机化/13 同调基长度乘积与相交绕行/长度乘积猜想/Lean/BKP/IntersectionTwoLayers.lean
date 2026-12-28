module

public import BKP.IntersectionTwoEnds

/-!
# 有限横截开集族的优先级分区

按顺序在闭集补上停下。若一个点同时属于三块，则两个较早的标号在该点相交，
因此每一对公共边都可以在嵌入圈上应用端点界。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

open scoped Classical

namespace Mosaic


variable {X ι : Type*} [MetricSpace X] [Fintype ι] [LinearOrder ι]

/-- 条件只涉及旧轮廓与新轮廓两两相交，可递归实现。 -/
structure Layers (U : ι → Set X) : Prop where
  opened : ∀ i, IsOpen (U i)
  charts : ∀ i, Line.Charts ↥(frontier (U i))
  pair : ∀ i j, i < j → (frontier (U i) ∩ frontier (U j)).Finite
  avoid : ∀ i j k, i < j → j < k → ∀ x ∈ frontier (U i), x ∈ frontier (U j) →
    x ∉ frontier (U k)
  sides : ∀ i j, i < j → ∀ x ∈ frontier (U i), x ∈ frontier (U j) →
    x ∈ closure (frontier (U i) ∩ U j) ∧
    x ∈ closure (frontier (U i) \ closure (U j)) ∧
    x ∈ closure (frontier (U j) \ closure (U i))

def layer (U : ι → Set X) (i : ι) : Set X :=
  {x | x ∉ U i ∧ ∀ j, j < i → x ∈ closure (U j)}

namespace Layers
variable {U : ι → Set X} (H : Layers U) {x : X} {i j k : ι}

include H in
omit [Fintype ι] in
theorem closed (i : ι) : IsClosed (layer U i) := by
  rw [show layer U i = (U i)ᶜ ∩ ⋂ j < i, closure (U j) from
    Set.ext (fun _ => by simp [layer])]
  exact (H.opened i).isClosed_compl.inter
    (isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_closure)))

theorem cover (hc : ∀ x, ∃ i, x ∉ U i) (x : X) : ∃ i, x ∈ layer U i := by
  let s := Finset.univ.filter (fun i => x ∉ U i)
  obtain ⟨j,hj⟩ := hc x
  have h : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨s.min' h,(Finset.mem_filter.mp (s.min'_mem h)).2,?_⟩
  intro k hk
  exact subset_closure (by_contra fun hn => hk.not_ge (s.min'_le k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))

include H

omit [Fintype ι] in
theorem front (hij : i < j) (hi : x ∈ layer U i) (hj : x ∈ layer U j) :
    x ∈ frontier (U i) := by
  rw [(H.opened i).frontier_eq]
  exact ⟨hj.2 _ hij,hi.1⟩

omit [Fintype ι] in
theorem avoids_four (a b c d : ι) (ha : a < b) (hb : b < c) (hc : c < d)
    (h₁ : x ∈ layer U a) (h₂ : x ∈ layer U b) (h₃ : x ∈ layer U c) (h₄ : x ∈ layer U d) :
    False :=
  H.avoid a b c ha hb x (H.front ha h₁ h₂) (H.front hb h₂ h₃) (H.front hc h₃ h₄)

omit [Fintype ι] in
theorem three (h : ordered (layer U) x (i,j,k)) {a : ι} (ha : x ∈ layer U a) :
    a = i ∨ a = j ∨ a = k := by
  obtain ⟨h₁,h₂,hi,hj,hk⟩ := h
  change i < j at h₁
  change j < k at h₂
  rcases lt_trichotomy a i with hl | rfl | hl
  · exact (H.avoids_four a i j k hl h₁ h₂ ha hi hj hk).elim
  · exact .inl rfl
  rcases lt_trichotomy a j with hm | rfl | hm
  · exact (H.avoids_four i a j k hl hm h₂ hi ha hj hk).elim
  · exact .inr (.inl rfl)
  rcases lt_trichotomy a k with hn | rfl | hn
  · exact (H.avoids_four i j a k h₁ hm hn hi hj ha hk).elim
  · exact .inr (.inr rfl)
  exact (H.avoids_four i j k a h₁ h₂ hn hi hj hk ha).elim


omit [Fintype ι] in
theorem unique (x : X) (a b : ι × ι × ι) (ha : ordered (layer U) x a)
    (hb : ordered (layer U) x b) : a = b := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨i',j',k'⟩ := b
  have hi := H.three ha hb.2.2.1
  have hj := H.three ha hb.2.2.2.1
  have hk := H.three ha hb.2.2.2.2
  unfold ordered at ha hb
  grind

theorem finite : (triple (layer U)).Finite := by
  let P := {p : ι × ι // p.1 < p.2}
  apply (Set.finite_iUnion (fun q : P => H.pair _ _ q.property)).subset
  rintro x ⟨⟨a,b,c⟩,h₁,h₂,ha,hb,hc⟩
  exact mem_iUnion.mpr ⟨⟨(a,b),h₁⟩,H.front h₁ ha hb,H.front h₂ hb hc⟩

omit [Fintype ι] in
theorem endpoint (hij : i < j) (ht : x ∈ triple (layer U))
    (hx : x ∈ layer U i ∩ layer U j) :
    x ∈ closure (frontier (U i) \ (layer U i ∩ layer U j)) := by
  obtain ⟨⟨a,b,c⟩,h⟩ := ht
  have hi := H.three h hx.1
  have hj := H.three h hx.2
  have h₁ : a < b := h.1
  have h₂ : b < c := h.2.1
  have h₃ := H.front h₁ h.2.2.1 h.2.2.2.1
  have h₄ := H.front h₂ h.2.2.2.1 h.2.2.2.2
  have he : i = a ∧ j = b ∨ i = a ∧ j = c ∨ i = b ∧ j = c := by grind
  obtain ⟨h₅,h₆,h₇⟩ := H.sides a b h₁ x h₃ h₄
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply closure_mono _ h₅
    exact fun _ hy => ⟨hy.1,fun hh => hh.2.1 hy.2⟩
  · apply closure_mono _ h₆
    exact fun _ hy => ⟨hy.1,fun hh => hy.2 (hh.2.2 _ h₂)⟩
  apply closure_mono _ h₇
  exact fun _ hy => ⟨hy.1,fun hh => hy.2 (hh.1.2 _ h₁)⟩


variable [CompactSpace X]

theorem patches (hc : ∀ x, ∃ i, x ∉ U i) :
    ∃ D : Patches X ι (Set (X × X)), D.K = layer U := by
  have h (a b : ι) : ∃ g : X → Set (X × X), a < b →
      (∀ x ∈ layer U a ∩ layer U b, ∀ᶠ y in 𝓝[layer U a ∩ layer U b] x, g y = g x) ∧
      ∀ l, Set.ncard {x | x ∈ triple (layer U) ∧ x ∈ layer U a ∧ x ∈ layer U b ∧ g x = l} ≤ 2 := by
    by_cases hab : a < b
    · obtain ⟨g,hg,hg'⟩ := edge_labels isClosed_frontier ((H.closed a).inter (H.closed b))
        (fun _ hx => H.front hab hx.1 hx.2) (H.charts a) H.finite
        (fun _ ht hx => H.endpoint hab ht hx)
      exact ⟨g,fun _ => ⟨hg,by simpa only [mem_inter_iff,and_assoc] using hg'⟩⟩
    exact ⟨fun _ => ∅,fun h => (hab h).elim⟩
  choose g hg using h
  exact ⟨⟨layer U,H.closed,cover hc,H.unique,H.finite,g,
    fun a b h => (hg a b h).1,fun a b h => (hg a b h).2⟩,rfl⟩

end Layers

end Mosaic
end BKP.Intersection
