module

public import BKP.CoareaPolarNest
public import BKP.IntersectionSeam

/-!
# 低费用树边的源圈

投影以前也要控制源圈的长度。因为这些圈不通过极点，权重在其上至少为一。
实际单元的展平图同时给出各个源圈的局部平直性，包括角点。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory BKP.Lattice BKP.Tree BKP.Tree.Paired
open BKP.Tree.Paired.Boundary BKP.Intersection BKP.Singular
open scoped Classical Topology ENNReal

namespace BKP.Coarea.Motion

variable {m k : ℕ} {X : Type*} [MetricSpace X] {U : Set X}

def Circles.contours (C : Circles U) : Contours (frontier U) where
  n := C.count
  base := fun i ↦ (C.loop i).1
  p := fun i ↦ (C.loop i).2
  simple := C.simple
  apart := C.separate
  cover := C.exact_union

theorem Circles.near (C : Circles U) {i : Fin C.count} {x : X}
    (hx : x ∈ range (C.loop i).2) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier U ↔ y ∈ range (C.loop i).2 := by
  filter_upwards [C.contours.near (i := i) hx] with y hy
  exact ⟨hy,fun h ↦ C.boundary i h⟩

theorem Circles.flat [ChartedSpace Plane X] (C : Circles U) (H : Piecewise U)
    (i : Fin C.count) : LocallyFlat (range (C.loop i).2) := by
  intro x hx
  obtain ⟨B⟩ := H.half (C.boundary i hx)
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp (C.near hx)
  let e := (B.e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)).restrOpen V ho
  exact ⟨e,⟨B.mem,hm⟩,fun y hy ↦ (hv hy.2).symm.trans (B.boundary H.opened hy.1)⟩

namespace Geometry

variable [MeasurableSpace X] [ChartedSpace Plane X]
  {ν : Measure X} {F : Finset X} {W : ℝ} {T : Terminals X m}
  {Z : Construction T ν W F} (G : Geometry Z)

theorem traceOf_flat (i : G.CircleIndex) : LocallyFlat (G.traceOf i) :=
  (G.circles i.1).flat (G.piecewise i.1) i.2

variable [BorelSpace X] {w : X → ℝ≥0∞}

theorem source_length (hν : ν = weighted w) (hw : Measurable w)
    (h₁ : ∀ x ∉ F, 1 ≤ w x) (i : G.CircleIndex) :
    (G.source i).2.length ≤ ν (frontier (Z.domain (depth i.1) (below i.1))) := by
  have he : μH[1] (G.traceOf i) = (G.source i).2.length :=
    simple_length _ ((G.circles i.1).simple i.2) ((G.circles i.1).rect i.2)
  rw [← he]
  apply le_trans _ (measure_mono ((G.circles i.1).boundary i.2))
  change _ ≤ ν (G.traceOf i)
  rw [congrArg (fun μ : Measure X ↦ μ (G.traceOf i)) hν,weighted,withDensity_apply w (G.traceOf_closed i).measurableSet]
  have hl : ∫⁻ _ in G.traceOf i, (1 : ℝ≥0∞) ∂μH[1] ≤ ∫⁻ x in G.traceOf i, w x ∂μH[1] :=
    setLIntegral_mono hw (fun x hx ↦ h₁ x (G.avoids i.1 i.2 hx))
  simpa using hl

theorem source_zero (hν : ν = weighted w) (hw : Measurable w)
    (h₁ : ∀ x ∉ F, 1 ≤ w x) (hY : UnitSystole X)
    (i : G.CircleIndex) {l : Fin k → ℝ} (hc : edgeCost Z l (.inl i.1) < 1) :
    loopClass F₂ (G.source i).2 = 0 := by
  apply hY
  apply (G.source_length hν hw h₁ i).trans_lt
  exact (ENNReal.toReal_lt_toReal (Z.perimeter_finite (below_mem i.1))
    ENNReal.one_ne_top).mp (by rw [ENNReal.toReal_one]; exact hc)

end Geometry
end BKP.Coarea.Motion
