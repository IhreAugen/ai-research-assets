module

public import BKP.CoareaPolarAxes

/-!
# 封帽面上每个低费用源圈都分离

把带角边界的弧图、例外点和一组光滑测试圈合并，选一次横截截面。
它的零集既实现给定同调类，又能同原始的连续参数源圈交换交数。
源圈一旦零调，补集就不能连通，否则可用仅相交一次的闭路检测。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle MeasureTheory
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Intersection BKP.Intersection.Transversal
open BKP.Singular BKP.Rounding BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Classical Topology ContDiff Bundle ENNReal

namespace BKP.Coarea.Nest

local notation "J" => 𝓘(ℝ, Plane)
local notation "E" => 𝓘(ℝ, ℝ)

variable {X ι κ : Type*} [MetricSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]
  [CompactSpace X] [SecondCountableTopology X] [Nonempty X] {U : Set X}
  {a : X} (H : Tame U) (p : Path a a) (hp : InjOn p (Iio 1)) (hb : range p ⊆ frontier U)

include H hp hb in
theorem marked [Countable κ] (A : Potential X ι F₂) (c : κ → TestLoop X) :
    ∃ s : A.Signed, (∀ x ∈ s.zeros, ∃ i, x ∈ A.U i ∧ mvfderiv J (s.f i) x ≠ 0) ∧
      (∀ j, TestLoop.Meets s (c j)) ∧ Meets s p := by
  obtain ⟨g,hg,hg'⟩ := lines H.opened
  let D := {x ∈ frontier U | ¬ Side U x}
  let _ : Countable ↥D := H.finite.countable.to_subtype
  let K := κ ⊕ κ ⊕ ℕ ⊕ ↥D ⊕ Unit
  let G : K → ℝ → X := Sum.elim (fun j ↦ run (c j).path)
    (Sum.elim (fun j _ ↦ (c j).base) (Sum.elim g (Sum.elim (fun x _ ↦ x.val) (fun _ _ ↦ a))))
  have hG (k : K) (u : ℝ) : MDifferentiableAt E J (G k) u := by
    rcases k with i | i | i | i | _
    · exact (c i).diff u
    · exact mdifferentiableAt_const
    · exact (hg i u).mdifferentiableAt (by simp)
    · exact mdifferentiableAt_const
    · exact mdifferentiableAt_const
  obtain ⟨s,hs⟩ := A.transverse_section hG
  have he (j : K) (x : X) (hx : G j = fun _ ↦ x) : x ∉ s.zeros := by
    intro h
    obtain ⟨i,_,hr⟩ := hs _ h
    have hj := hr.2 j
    rw [hx] at hj
    exact hj 0 rfl (mvfderiv_const _)
  refine ⟨s,?_,?_,hp,he (.inr (.inr (.inr (.inr ())))) a rfl,?_⟩
  · intro x hx
    obtain ⟨i,hi,hr⟩ := hs x hx
    exact ⟨i,hi,hr.1⟩
  · intro j
    refine ⟨he (.inr (.inl j)) (c j).base rfl,?_⟩
    intro t ht
    obtain ⟨i,hi,hr⟩ := hs _ ht
    have hct : G (.inl j) t = (c j).path t := Rounding.run_eq _ t
    have hd : MDifferentiableAt J E (s.f i) (G (.inl j) t) := by
      rw [hct]
      exact (s.smooth i _ hi).mdifferentiableAt (by simp)
    exact ⟨i,hi,(line_deriv (hd.comp _ (hG (.inl j) t)).differentiableAt).mp (hr.2 _ _ hct)⟩
  intro x hx hz
  have hside : Side U x := by
    by_contra hn
    exact he (.inr (.inr (.inr (.inl ⟨x,hb hx,hn⟩)))) x rfl hz
  obtain ⟨j,hj⟩ := hg' x (hb hx) hside
  obtain ⟨i,hi,hr⟩ := hs _ hz
  obtain ⟨V,hv,hinj⟩ := hj.inj (hg j) (s.smooth i _ hi) (hr.2 (.inr (.inr (.inl j))))
  exact ⟨i,hi,V,hv,hinj.mono (inter_subset_inter_right _ hb)⟩

variable [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X]

include H hp hb in
theorem parity (S : Sides (range p) ι) :
    S.parity = surfaceForm X (loopClass F₂ p) := by
  let B := Classical.choice (geodesic_basis (M := X))
  let b := fun i ↦ TestLoop.ofSeam (geodesicLoop (B.loop i) (B.simple i))
  apply LinearMap.ext
  intro z
  obtain ⟨A,hA⟩ := potential_exists (B.form z)
  obtain ⟨s,hs,ht,hr⟩ := marked H p hp hb A b
  obtain ⟨D⟩ := Contours.of_charts (Potential.Signed.zero_charts hs) s.closed.isCompact
  have hd : D.cls = z := by
    apply B.duality.injective
    change B.form D.cls = B.form z
    refine B.realizes ?_
    intro i
    rw [← B.cls i,← hA]
    exact (ht i).eval D (B.flat i).sides (b i).simple
  rw [surfaceForm_symmetric,surfaceForm_basis B,← hA,← hr.eval D S,hd]

include H hp hb in
theorem separates (hf : LocallyFlat (range p)) (hz : loopClass F₂ p = 0) :
    ¬ IsConnected (range p)ᶜ := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  intro hc
  obtain ⟨a,q,_,_,he⟩ := hf.dual (isCompact_range p.continuous).isClosed
    ⟨p 0,mem_range_self _⟩ hc
  rw [parity H p hp hb,hz,map_zero,LinearMap.zero_apply] at he
  exact zero_ne_one he

end BKP.Coarea.Nest

namespace BKP.Coarea.Motion.Geometry

local notation "J" => 𝓘(ℝ, Plane)

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace Plane X] [IsManifold J ∞ X] [CompactSpace X]
  [SecondCountableTopology X] [Nonempty X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : X ↦ TangentSpace J x)]
  [IsRiemannianManifold J X]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X m}
  {Z : Construction T ν W F} (G : Geometry Z) {w : X → ℝ≥0∞}

/-- 原文 §6，低费用选项中逐个源圈的分离性。 -/
theorem source_separates (hν : ν = weighted w) (hw : Measurable w)
    (h₁ : ∀ x ∉ F, 1 ≤ w x) (hY : UnitSystole X) (i : G.CircleIndex)
    {l : Fin k → ℝ} (hc : edgeCost Z l (.inl i.1) < 1) :
    ¬ IsConnected (G.traceOf i)ᶜ :=
  Nest.separates (tame_of_piecewise (G.piecewise i.1)) (G.source i).2
    ((G.circles i.1).simple i.2) ((G.circles i.1).boundary i.2)
    (G.traceOf_flat i) (G.source_zero hν hw h₁ hY i hc)

end BKP.Coarea.Motion.Geometry
