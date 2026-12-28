module

public import BKP.IntersectionSmoothContours
public import BKP.IntersectionSeam

/-!
# 光滑嵌入闭路族的同调实现

周期重参数化通过实参数的直线同伦保持任意系数的同调类。利用正则零截面得到模二类的有限不交光滑闭路分解。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding Parameter
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)


variable {M : Type*} [MetricSpace M]

/-- 新旧闭路满足平均参数的重参数化公式时，实直线上的凸组合给出自由同伦。
因平均参数一周增一，首、尾两条横边完全相同。 -/
theorem class_of_periodic (R : Type*) [CommRing R] {x y : M}
    {p : Path x x} {q : Path y y} {h : ℝ → ℝ} (hc : Continuous h)
    (hs : h 1 = h 0 + 1) (he : ∀ t, run q (h t) = run p t) :
    loopClass R p = loopClass R q := by
  let a := fun z : I × I => (1-(z.1:ℝ)) * h z.2 + (z.1:ℝ) * (z.2:ℝ)
  have ha : Continuous a := by unfold a; fun_prop
  let H : C(I × I, M) := ⟨_,(run_continuous q).comp ha⟩
  apply free_homotopy R H
  · intro t
    change run q (a (0,t)) = p t
    simp [a,he,run_eq]
  · intro t
    change run q (a (1,t)) = q t
    simp [a,run_eq]
  · intro t
    change run q (a (t,0)) = run q (a (t,1))
    have h : a (t,1) = a (t,0) + 1 := by
      simp [a,hs]
      ring
    rw [h]
    apply run_congr
    exact (AddCircle.coe_add_period (1 : ℝ) _).symm

variable [ChartedSpace Plane M]

theorem Parameter.Clock.trace_class (R : Type*) [CommRing R] {x y : M}
    {p : Path x x} {q : Path y y} (P : Clock (run p))
    (hq : run q = P.trace (run_continuous p)) : loopClass R p = loopClass R q := by
  apply class_of_periodic R (P.toTick.continuous (run_continuous p))
    (by simpa using P.shift_one 0)
  intro t
  rw [hq,P.trace_apply]

variable {κ : Type*} [CompactSpace M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [Nonempty M]

/-- 任意模二类可以写成两两不交的光滑圈之和，且这些圈同时横截可数多条测试圈。
还给出交集的有限性，便于用实际交点而非参数计数。 -/
theorem TestLoop.represent_smooth [Countable κ] (u : H1 F₂ M) (c : κ → TestLoop M) :
    ∃ (n : ℕ) (d : Fin n → Seam.Loop M),
      Pairwise (fun i j => Disjoint (Seam.carrier (d i)) (Seam.carrier (d j))) ∧
      (∑ i, Seam.cls (d i)) = u ∧
      ∀ i j, (range (c i).path ∩ Seam.carrier (d j)).Finite ∧
        ∀ {ι : Type*} (S : Sides (range (c i).path) ι) t,
          t < 1 → (d j).path t ∈ range (c i).path → S.Crosses (d j).path t := by
  let B := Classical.choice (geodesic_basis (M := M))
  let b := fun i => TestLoop.ofSeam (geodesicLoop (B.loop i) (B.simple i))
  let e := Sum.elim b c
  obtain ⟨A,hA⟩ := potential_exists (B.form u)
  obtain ⟨s,hs,ht⟩ := marked_section A e
  obtain ⟨P⟩ := Contours.of_charts (Potential.Signed.zero_charts hs) s.closed.isCompact
  have hgood : ∀ x, s.Good (fun i : Empty => (Empty.elim i : ℝ → M)) x := by
    intro x hx
    obtain ⟨i,hi,hh⟩ := hs x hx
    exact ⟨i,hi,hh,fun j => Empty.elim j⟩
  obtain ⟨d,hd⟩ := Potential.Signed.smooth_contours hgood P
  have hdis : Pairwise (fun i j => Disjoint (Seam.carrier (d i)) (Seam.carrier (d j))) := by
    intro i j h
    rw [hd,hd]
    exact P.apart h
  have hcov : s.zeros = ⋃ i, Seam.carrier (d i) := by simp only [hd,P.cover]
  let D : Contours s.zeros :=
    ⟨P.n,fun i => (d i).base,fun i => (d i).path,fun i => (ofSeam (d i)).simple,hdis,hcov⟩
  refine ⟨_,d,hdis,?_,?_⟩
  · apply B.duality.injective
    change B.form D.cls = B.form u
    refine B.realizes ?_
    intro i
    rw [← B.cls i,← hA]
    exact (ht (.inl i)).eval D (B.flat i).sides (b i).simple
  intro i j
  exact ⟨(ht (.inr i)).finite.subset (inter_subset_inter_right _ (D.subset j)),
    fun S => (ht (.inr i)).crosses D S j⟩

theorem exists_smooth_contours (u : H1 F₂ M) :
    ∃ (n : ℕ) (d : Fin n → Seam.Loop M),
      Pairwise (fun i j => Disjoint (Seam.carrier (d i)) (Seam.carrier (d j))) ∧
      (∑ i, Seam.cls (d i)) = u := by
  obtain ⟨n,d,hd,hu,_⟩ := TestLoop.represent_smooth.{_,0,0} u
    (fun i : Empty => (Empty.elim i : TestLoop M))
  exact ⟨n,d,hd,hu⟩

end BKP.Intersection
