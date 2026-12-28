module
public import BKP.TubeAnnulus

/-!
# 切开与封帽的拓扑粘合

封帽面由开补集和每一边的闭单位盘组成。拓扑由开补集及扩展到开环
的帽坐标共同决定。这里验证两类坐标确实都是开嵌入。
-/

@[expose] public noncomputable section
open scoped Classical Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open Topology BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

/-- 立体投影闭半球，包括赤道。 -/
def Disc : Set Point := {p | rad p ≤ 1}

namespace System

inductive Capped (S : System A) where
  | base (x : ↥(Seam.space A))
  | disk (a : S.Side) (p : ↥Disc)

variable (S : System A)

lemma base_injective : Function.Injective (Capped.base (S := S)) := by
  intro x y h
  cases h
  rfl

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

def attach (a : S.Side) (p : Point) : S.Capped :=
  if hp : rad p ≤ 1 then Capped.disk a ⟨p,hp⟩
  else if h : p ∈ S.shell a then Capped.base ⟨S.ann a p,S.shell_inside a h⟩
  else Capped.disk a ⟨0,show rad 0 ≤ 1 by simp [rad]⟩

lemma attach_disk (a : S.Side) (p : Point) (hp : rad p ≤ 1) :
    S.attach a p = Capped.disk a ⟨p,hp⟩ := by simp [attach,hp]

lemma attach_base (a : S.Side) (p : Point) (hp : p ∈ S.shell a) :
    S.attach a p = Capped.base ⟨S.ann a p,S.shell_inside a hp⟩ := by
  have hn := not_le.mpr ((S.height_pos _).mp hp.1)
  simp [attach,hp,hn]

lemma cases_patch (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    rad p ≤ 1 ∨ p ∈ S.shell a := by
  rcases le_or_gt (rad p) 1 with h | h
  · exact Or.inl h
  exact Or.inr ⟨(S.height_pos _).mpr h,hp⟩

lemma attach_unique {a b : S.Side} {p q : Point} (hp : p ∈ S.patch a)
    (hq : q ∈ S.patch b) (he : S.attach a p = S.attach b q) : a = b ∧ p = q := by
  rcases S.cases_patch a hp with h | h <;> rcases S.cases_patch b hq with h' | h'
  · rw [S.attach_disk _ _ h,S.attach_disk _ _ h'] at he
    injection he with ha hb
    exact ⟨ha,congrArg Subtype.val hb⟩
  · rw [S.attach_disk _ _ h,S.attach_base _ _ h'] at he
    cases he
  · rw [S.attach_base _ _ h,S.attach_disk _ _ h'] at he
    cases he
  rw [S.attach_base _ _ h,S.attach_base _ _ h'] at he
  exact S.shell_unique h h' (congrArg Subtype.val (S.base_injective he))

lemma attach_inj (a : S.Side) : Set.InjOn (S.attach a) (S.patch a) :=
  fun _ hp _ hq he => (S.attach_unique hp hq he).2

/-- 使用两类坐标共同给出的终拓扑。 -/
instance cappedTopology : TopologicalSpace S.Capped where
  IsOpen D := IsOpen ((Capped.base (S := S)) ⁻¹' D) ∧
    ∀ a, IsOpen (S.patch a ∩ S.attach a ⁻¹' D)
  isOpen_univ := ⟨isOpen_univ,fun a => by simpa using S.patch_open a⟩
  isOpen_inter := by
    intro D E hD hE
    refine ⟨hD.1.inter hE.1,fun a => ?_⟩
    rw [preimage_inter,inter_inter_distrib_left]
    exact (hD.2 a).inter (hE.2 a)
  isOpen_sUnion := by
    intro D hD
    constructor
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun d hd => (hD d hd).1
    intro a
    simp only [preimage_sUnion,inter_iUnion]
    exact isOpen_biUnion fun d hd => (hD d hd).2 a

lemma open_iff (D : Set S.Capped) : IsOpen D ↔
    IsOpen ((Capped.base (S := S)) ⁻¹' D) ∧
      ∀ a, IsOpen (S.patch a ∩ S.attach a ⁻¹' D) := Iff.rfl

lemma base_cont : Continuous (Capped.base (S := S)) :=
  continuous_def.mpr (fun D hD => ((S.open_iff D).mp hD).1)

lemma attach_cont (a : S.Side) : ContinuousOn (S.attach a) (S.patch a) :=
  (continuousOn_open_iff (S.patch_open _)).mpr (fun D hD => ((S.open_iff D).mp hD).2 a)

lemma attach_base_pre (a : S.Side) (D : Set ↥(Seam.space A)) :
    S.patch a ∩ S.attach a ⁻¹' (Capped.base '' D) =
      S.shell a ∩ S.ann a ⁻¹' (Subtype.val '' D) := by
  ext p
  constructor
  · rintro ⟨hp,x,hx,he⟩
    rcases S.cases_patch a hp with h | h
    · rw [S.attach_disk _ _ h] at he
      cases he
    rw [S.attach_base _ _ h] at he
    exact ⟨h,x,hx,congrArg Subtype.val (S.base_injective he)⟩
  rintro ⟨hp,x,hx,he⟩
  refine ⟨hp.2,x,hx,?_⟩
  rw [S.attach_base _ _ hp]
  exact congrArg Capped.base (Subtype.ext he)

lemma base_attach_pre (a : S.Side) {D : Set Point} (hD : D ⊆ S.patch a) :
    (Capped.base (S := S)) ⁻¹' (S.attach a '' D) =
      Subtype.val ⁻¹' (S.ann a '' (S.shell a ∩ D)) := by
  ext x
  constructor
  · rintro ⟨p,hp,he⟩
    rcases S.cases_patch a (hD hp) with h | h
    · rw [S.attach_disk _ _ h] at he
      cases he
    rw [S.attach_base _ _ h] at he
    exact ⟨p,⟨h,hp⟩,congrArg Subtype.val (S.base_injective he)⟩
  rintro ⟨p,⟨hp,hp'⟩,he⟩
  refine ⟨p,hp',?_⟩
  rw [S.attach_base _ _ hp]
  exact congrArg Capped.base (Subtype.ext he)

lemma base_open : IsOpenEmbedding (Capped.base (S := S)) := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨S.base_cont,S.base_injective,?_⟩
  intro D hD
  rw [S.open_iff,Set.preimage_image_eq _ S.base_injective]
  refine ⟨hD,fun a => ?_⟩
  rw [S.attach_base_pre]
  have hc : ContinuousOn (S.ann a) (S.shell a) :=
    fun _ hp => (S.shell_regular a hp).1.continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (S.shell_open a) ((Seam.space_open A).isOpenMap_subtypeVal D hD)

lemma attach_image_open (a : S.Side) {D : Set Point} (ho : IsOpen D) (hD : D ⊆ S.patch a) :
    IsOpen (S.attach a '' D) := by
  rw [S.open_iff,S.base_attach_pre a hD]
  refine ⟨(S.shell_image_open a ((S.shell_open a).inter ho)
    inter_subset_left).preimage continuous_subtypeVal,?_⟩
  intro b
  by_cases hb : a = b
  · subst b
    have he : S.patch a ∩ S.attach a ⁻¹' (S.attach a '' D) = D := by
      ext p
      constructor
      · rintro ⟨hp,q,hq,he⟩
        exact (S.attach_inj a (hD hq) hp he) ▸ hq
      intro hp
      exact ⟨hD hp,p,hp,rfl⟩
    rwa [he]
  have he : S.patch b ∩ S.attach b ⁻¹' (S.attach a '' D) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨hp,q,hq,he⟩
    exact hb (S.attach_unique (hD hq) hp he).1
  rw [he]
  exact isOpen_empty

def attach_chart (a : S.Side) : OpenPartialHomeomorph Point S.Capped :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((S.attach_inj a).toPartialEquiv (S.attach a) (S.patch a)) (S.attach_cont a)
    (by
      intro D hD
      change IsOpen ((S.patch a).domRestrict (S.attach a) '' D)
      have he : (S.patch a).domRestrict (S.attach a) '' D =
          S.attach a '' (Subtype.val '' D) := by rw [Set.image_image]; rfl
      rw [he]
      exact S.attach_image_open a ((S.patch_open a).isOpenMap_subtypeVal _ hD)
        (fun _ ⟨p,_,hp⟩ => hp ▸ p.property))
    (S.patch_open a)

@[simp] lemma attach_chart_source (a : S.Side) : (S.attach_chart a).source = S.patch a := rfl

lemma attach_chart_target (a : S.Side) :
    (S.attach_chart a).target = S.attach a '' S.patch a := rfl

@[simp] lemma attach_chart_apply (a : S.Side) (p : Point) :
    S.attach_chart a p = S.attach a p := rfl

lemma disk_target (a : S.Side) (p : ↥Disc) :
    Capped.disk a p ∈ (S.attach_chart a).target := by
  rw [← S.attach_disk a p.val p.property]
  exact (S.attach_chart a).map_source (S.patch_mem a p.property)

lemma chart_apart {a b : S.Side} (h : a ≠ b) :
    Disjoint (S.attach_chart a).target (S.attach_chart b).target := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact h (S.attach_unique hp hq he.symm).1

lemma attach_in_base_iff (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.attach a p ∈ range (Capped.base (S := S)) ↔ p ∈ S.shell a := by
  constructor
  · rintro ⟨x,hx⟩
    rcases S.cases_patch a hp with h | h
    · rw [S.attach_disk _ _ h] at hx
      cases hx
    exact h
  intro h
  exact ⟨_,(S.attach_base a p h).symm⟩

end System
end BKP.Tube
