module

public import BKP.CoareaPolarModRow

/-!
# 树上实际候选和整数行列式

弦只用对应的缝。费用至少为一的树边列出被分开的缝，低费用树边
列出全部源圈。列表本身可以为空。按行展开行列式时，模二满秩保证
每条标记边都能选到一个候选。单项费用界、层状性与整系数可逆性
对同一选择同时成立。
-/

@[expose] public noncomputable section

open Set MeasureTheory Manifold Bundle BKP.Singular BKP.Tree BKP.Tree.Paired
open BKP.Tree.Paired.Boundary BKP.Lattice BKP.Graph Matrix
open scoped Classical Topology ENNReal Bundle ContDiff

namespace BKP.Coarea.Motion.Geometry

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [ChartedSpace Plane X] {ν : Measure X} {F : Finset X} {W : ℝ}
  {T : Terminals X m} {Z : Construction T ν W F} (G : Geometry Z)
  {o : X} {p n : Fin k → Fin m} {l : Fin k → ℝ}

/-- 候选有且只有两种来源，分别保存产生该项长度上界的证据。 -/
def Cheap (o : X) (p : Fin k → Fin m) (l : Fin k → ℝ) (e : Edge Z.a T.J k)
    (D : Set X) : Prop :=
  (∃ j, D = {T.p (p j)} ∧ l j ≤ edgeCost Z l e) ∨
  ∃ i : G.CircleIndex, D = G.inside o i ∧ e = .inl i.1 ∧ edgeCost Z l e < 1

structure Row (o : X) (p n : Fin k → Fin m) (l : Fin k → ℝ) (e : Edge Z.a T.J k) where
  Idx : Type
  enum : Fintype Idx
  D : Idx → Set X
  budget : ∀ j, G.Cheap o p l e (D j)
  code : ∑ j, seamCode (D j) (T.p ∘ p) (T.p ∘ n) = dualRow p n e

attribute [instance] Row.enum

variable [PreconnectedSpace X]

theorem rows (ho : o ∈ F) (hp : Function.Injective (T.p ∘ p))
    (hn : ∀ j i, T.p (n j) ≠ T.p (p i)) (hl : ∀ i, l i ≤ 1)
    (hs : ∀ i : G.CircleIndex, edgeCost Z l (.inl i.1) < 1 → ¬ IsConnected (G.traceOf i)ᶜ)
    (e : Edge Z.a T.J k) : Nonempty (G.Row o p n l e) := by
  cases e with
  | inr j =>
    refine ⟨⟨Unit,inferInstance,fun _ ↦ {T.p (p j)},fun _ ↦ Or.inl ⟨j,rfl,le_rfl⟩,?_⟩⟩
    rw [Fintype.sum_unique]
    exact funext (singleton_code (m := T.p ∘ n) hp hn j)
  | inl e =>
    by_cases h : edgeCost Z l (.inl e) < 1
    · exact ⟨⟨Fin (G.circles e).count,inferInstance,fun i ↦ G.inside o ⟨e,i⟩,
        fun i ↦ Or.inr ⟨⟨e,i⟩,rfl,rfl,h⟩,
        G.inside_rows ho p n e (fun i ↦ hs ⟨e,i⟩ h)⟩⟩
    let U := Z.domain (depth e) (below e)
    let A := Finset.univ.filter fun i ↦ splitBy U (T.p (p i)) (T.p (n i))
    refine ⟨⟨↥A,inferInstance,fun i ↦ {T.p (p i.val)},
      fun i ↦ Or.inl ⟨i.val,rfl,(hl i.val).trans (le_of_not_gt h)⟩,?_⟩⟩
    rw [dualRow_domain Z]
    exact (Finset.sum_attach A (fun i ↦ seamCode {T.p (p i)} (T.p ∘ p) (T.p ∘ n))).trans
      (split_list_sum hp (m := T.p ∘ n) hn U)

/-- 同一组被选中的开域同时具有显式的来源和整数行列式。 -/
theorem select (ho : o ∈ F) (hp : Function.Injective (T.p ∘ p))
    (hn : ∀ j i, T.p (n j) ≠ T.p (p i)) (hl : ∀ i, l i ≤ 1)
    (hs : ∀ i : G.CircleIndex, edgeCost Z l (.inl i.1) < 1 → ¬ IsConnected (G.traceOf i)ᶜ)
    (P : Output Z p n l) :
    ∃ D : Fin k → Set X, (∀ i, G.Cheap o p l (P.mark i) (D i)) ∧ Laminar D ∧
      IsUnit (signed D (T.p ∘ p) (T.p ∘ n)).det := by
  let R i := Classical.choice (G.rows ho hp hn hl hs (P.mark i))
  let s := fun i ↦ (R i).D
  have he : sumSigned s (T.p ∘ p) (T.p ∘ n) = dualMatrix p n P.mark :=
    Matrix.ext fun i j ↦ congrFun (R i).code j
  obtain ⟨B,_,_,hu,hd⟩ := integral_and_triangular p n P
  rw [← he] at hu hd
  obtain ⟨f,hf⟩ := select_from_triangular s _ _ (modTwo B) hu hd
  let D i := s i (f i)
  have hb (i) : G.Cheap o p l (P.mark i) (D i) := (R i).budget (f i)
  have hD : Laminar D := by
    apply G.inside_singletons ho
    intro i
    rcases hb i with ⟨j,h,_⟩ | ⟨a,h,_⟩
    · exact Or.inr ⟨_,h⟩
    exact Or.inl ⟨a,h⟩
  exact ⟨D,hb,hD,(Matrix.isUnit_iff_isUnit_det _).mp (laminar_unit_of_modTwo hD hf)⟩


local notation "J" => 𝓘(ℝ, Plane)

variable [BorelSpace X] [IsManifold J ∞ X] [CompactSpace X]
  [SecondCountableTopology X] [Nonempty X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X] {w : X → ℝ≥0∞}

/-- 直接以带权几何树、封帽面的单位模二收缩长和图的消元证书为输入。 -/
theorem select_laminar (ho : o ∈ F) (hp : Function.Injective (T.p ∘ p))
    (hn : ∀ j i, T.p (n j) ≠ T.p (p i)) (hl : ∀ i, l i ≤ 1)
    (hν : ν = weighted w) (hw : Measurable w) (h₁ : ∀ x ∉ F, 1 ≤ w x)
    (hY : UnitSystole X) (P : Output Z p n l) :
    ∃ D : Fin k → Set X, (∀ i, G.Cheap o p l (P.mark i) (D i)) ∧ Laminar D ∧
      IsUnit (signed D (T.p ∘ p) (T.p ∘ n)).det :=
  G.select ho hp hn hl (fun i h ↦ G.source_separates hν hw h₁ hY i h) P

end BKP.Coarea.Motion.Geometry
