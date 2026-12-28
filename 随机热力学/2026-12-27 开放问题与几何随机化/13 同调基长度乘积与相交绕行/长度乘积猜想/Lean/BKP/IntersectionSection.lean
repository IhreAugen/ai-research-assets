module

public import BKP.IntersectionSard

/-!
# 由模二局部势构造实线丛的正则截面

势差在交叠处局部常值，故其符号给出实线丛的转移函数。按有限覆盖逐项加入带符号的鼓包平方。
每次利用同时正则值选择处理新鼓包非零的区域，零处保持原有的一阶微分。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle MeasureTheory
open scoped Topology

open scoped Bundle ContDiff
open Transversal

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)

variable {M ι κ : Type*} [MetricSpace M]


namespace Potential

variable (A : Potential M ι F₂)

def transition (i j : ι) (x : M) : ℝ :=
  if A.value i x = A.value j x then 1 else -1

@[simp] theorem transition_self (i : ι) (x : M) : A.transition i i x = 1 := by
  simp [transition]

theorem transition_ne (i j : ι) (x : M) : A.transition i j x ≠ 0 := by
  unfold transition
  split <;> norm_num

theorem transition_mul (i j k : ι) (x : M) :
    A.transition i j x * A.transition j k x = A.transition i k x := by
  by_cases h : A.value i x = A.value j x
  · simp [transition,h]
  by_cases e : A.value j x = A.value k x
  · simp [transition,e]
  have d := (show ∀ a b c : F₂, a ≠ b → b ≠ c → a = c by decide) _ _ _ h e
  rw [transition,transition,transition,ite_eq_right h,ite_eq_right e,ite_eq_left d]
  norm_num

theorem locally_constant {i j : ι} {x : M} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    ∀ᶠ y in 𝓝 x, A.transition i j y = A.transition i j x := by
  filter_upwards [A.shifts i j x hi hj] with y hy
  have he : A.value i y - A.value j y = A.value i x - A.value j x := by
    linear_combination hy
  have he' : A.value i y = A.value j y ↔ A.value i x = A.value j x := by
    rw [← sub_eq_zero,he,sub_eq_zero]
  simp only [transition,he']

variable [ChartedSpace Plane M]

/-- 截面只要求在相应的开集上光滑并满足转移律。 -/
structure Signed where
  f : ι → M → ℝ
  smooth : ∀ i x, x ∈ A.U i → ContMDiffAt J L₁ ∞ (f i) x
  glue : ∀ i j x, x ∈ A.U i → x ∈ A.U j → f i x = A.transition i j x * f j x

structure Bump where
  index : ι
  b : M → ℝ
  smooth : ContMDiff J L₁ ∞ b
  supported : tsupport b ⊆ A.U index

variable {A}

namespace Signed

variable (s : A.Signed) (B : A.Bump) (a : ℝ)

/-- 零集与局部标架无关。 -/
def zeros : Set M := {x | ∀ i, x ∈ A.U i → s.f i x = 0}

theorem mem_zeros {i : ι} {x : M} (hx : x ∈ A.U i) : x ∈ s.zeros ↔ s.f i x = 0 := by
  refine ⟨fun h => h i hx,fun h j hj => ?_⟩
  rw [s.glue j i x hj hx,h,mul_zero]

theorem closed : IsClosed s.zeros := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i,hi⟩ := A.cover x
  have hn := mt (s.mem_zeros hi).mpr hx
  filter_upwards [(A.isOpen i).mem_nhds hi,(s.smooth i x hi).continuousAt.eventually_ne hn]
    with y hy he
  exact mt (s.mem_zeros hy).mp he

/-- 在有支撑的那张图中使用普通的标量扰动。其他图中按照转移律改变符号。 -/
def adjust : A.Signed where
  f i y := s.f i y - a * A.transition i B.index y * (B.b y * B.b y)
  smooth i x hi := by
    by_cases hx : x ∈ A.U B.index
    · let k := a * A.transition i B.index x
      have ht : ContMDiffAt J L₁ ∞ (fun y => s.f i y - k * (B.b y * B.b y)) x :=
        (s.smooth i x hi).sub (contMDiffAt_const.mul ((B.smooth x).mul (B.smooth x)))
      apply ht.congr_of_eventuallyEq
      filter_upwards [A.locally_constant hi hx] with y hy
      rw [hy]
    apply (s.smooth i x hi).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport B.b from fun h => hx (B.supported h))] with y hy
    change B.b y = 0 at hy
    simp [hy]
  glue i j x hi hj := by
    rw [s.glue i j x hi hj,← A.transition_mul i j B.index]
    ring

theorem adjust_index (x : M) :
    (s.adjust B a).f B.index x = s.f B.index x - a * (B.b x * B.b x) := by
  simp [adjust]

/-- 在零集的每一点选一个同时横截的标架。 -/
def Good (G : κ → ℝ → M) (x : M) : Prop :=
  x ∈ s.zeros → ∃ i, x ∈ A.U i ∧ Regular G (s.f i) x

variable {G : κ → ℝ → M} (hG : ∀ i t, MDifferentiableAt L₁ J (G i) t)

include hG in
theorem keep {x : M} (hb : B.b x = 0) (h : s.Good G x) :
    (s.adjust B a).Good G x := by
  intro hz
  have hz' : x ∈ s.zeros := by
    intro i hi
    have h' := hz i hi
    simpa [adjust,hb] using h'
  obtain ⟨i,hi,hr⟩ := h hz'
  refine ⟨i,hi,?_⟩
  by_cases hx : x ∈ A.U B.index
  · apply Regular.congr hG
      (Regular.unchanged hG hr (s.smooth i x hi) (B.smooth x) hb
        (a * A.transition i B.index x))
    filter_upwards [A.locally_constant hi hx] with y hy
    simp only [adjust,hy]
  apply Regular.congr hG hr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport B.b from fun h => hx (B.supported h))] with y hy
  change B.b y = 0 at hy
  simp [adjust,hy]

include hG in
theorem improve [IsManifold J ∞ M] [CompactSpace M] [Countable κ] :
    ∃ a : ℝ, ∀ x, B.b x ≠ 0 → (s.adjust B a).Good G x := by
  have hh (x : M) (hx : B.b x ≠ 0) : x ∈ A.U B.index :=
    B.supported (subset_tsupport B.b hx)
  obtain ⟨a,ha⟩ := pick hG (fun x hx => s.smooth B.index x (hh x hx)) B.smooth
  refine ⟨a,fun x hx hz => ⟨B.index,hh x hx,?_⟩⟩
  have he := hz B.index (hh x hx)
  rw [adjust_index] at he
  rw [show (s.adjust B a).f B.index = _ from funext (s.adjust_index B a)]
  exact ha x hx he

end Signed

variable [IsManifold J ∞ M] [CompactSpace M]

theorem bump_exists (A : Potential M ι F₂) (x : M) : ∃ B : A.Bump, B.b x ≠ 0 := by
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨K,hx,hc,hK⟩ := exists_mem_nhds_isClosed_subset ((A.isOpen i).mem_nhds hi)
  obtain ⟨b,hb,hs,_⟩ := isOpen_interior.exists_contMDiff_support_eq J
    (s := interior K) (n := ⊤)
  have ht : tsupport b ⊆ A.U i := by
    change closure (Function.support b) ⊆ _
    rw [hb]
    exact (closure_minimal interior_subset hc).trans hK
  refine ⟨⟨i,b,hs,ht⟩,?_⟩
  change x ∈ Function.support b
  rw [hb]
  exact mem_interior_iff_mem_nhds.mpr hx

variable {G : κ → ℝ → M} (hG : ∀ i t, MDifferentiableAt L₁ J (G i) t)

include hG in
theorem finite_selection [Countable κ] (A : Potential M ι F₂) (B : M → A.Bump) (F : Finset M) :
    ∃ s : A.Signed, ∀ j ∈ F, ∀ x, (B j).b x ≠ 0 → s.Good G x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ _ => 0,fun _ _ _ => contMDiffAt_const,by simp⟩,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨a,ha⟩ := s.improve (B i) hG
    refine ⟨s.adjust (B i) a,?_⟩
    intro j hj x hx
    by_cases hb : (B i).b x = 0
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hx hb).elim
      exact s.keep (B i) a hG hb (hs j hj x hx)
    exact ha x hb

include hG in
/-- 对有限或可数个曲线同时构造一个横截截面。 -/
theorem transverse_section [Countable κ] (A : Potential M ι F₂) :
    ∃ s : A.Signed, ∀ x, s.Good G x := by
  choose B hB using A.bump_exists
  have hn (x : M) : {y | (B x).b y ≠ 0} ∈ 𝓝 x :=
    (B x).smooth.continuous.continuousAt.eventually_ne (hB x)
  obtain ⟨F,_,hF⟩ := isCompact_univ.elim_nhds_subcover _ (fun x _ => hn x)
  obtain ⟨s,hs⟩ := finite_selection hG A B F
  refine ⟨s,fun x => ?_⟩
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact hs j hj x hx

end Potential

section Represent

/-- 从一链线性泛函的局部原函数构造模二势。 -/
def potential_of_atlas [LocallyPathConnectedSpace M]
    {E : ChainsMod F₂ M →ₗ[F₂] F₂} (P : Germ.Atlas E) : Potential M M F₂ where
  U := P.U
  isOpen := P.isOpen
  cover x := ⟨x,P.center x⟩
  value := P.val
  shifts := P.shifts

theorem atlas_eval [LocallyPathConnectedSpace M] {E : ChainsMod F₂ M →ₗ[F₂] F₂}
    (P : Germ.Atlas E) (u : H1 F₂ M) : (potential_of_atlas P).functional u = E u.val := by
  let A := potential_of_atlas P
  apply sub_eq_zero.mp
  change (A.onChains - E) u.val = 0
  refine Germ.zero_on_cycles _ (fun _ => 0) ?_ u
  intro x
  refine ⟨P.U x,(P.isOpen x).mem_nhds (P.center x),?_⟩
  intro a b p hp
  rw [LinearMap.sub_apply,A.eval_edge,P.inc x p hp,Potential.integral,
    A.inc_chart _ isPreconnected_univ (i := x) (fun t _ => hp t) (mem_univ _) (mem_univ _)]
  change P.val x (p 1) - P.val x (p 0) - (P.val x b - P.val x a) = _
  rw [p.target,p.source,sub_self,sub_self]

/-- 任意模二同调泛函都有局部势表示，不要求选定具体的同调基。 -/
theorem potential_exists [ChartedSpace Plane M] [CompactSpace M]
    (L : H1 F₂ M →ₗ[F₂] F₂) : ∃ A : Potential M M F₂, A.functional = L := by
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨E,hE⟩ := LinearMap.exists_extend L
  refine ⟨potential_of_atlas (Germ.atlas E),?_⟩
  apply LinearMap.ext
  intro u
  rw [atlas_eval,← hE]
  rfl

end Represent

end BKP.Intersection
