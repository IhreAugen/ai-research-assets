module

public import BKP.IntersectionOrient
public import BKP.Represent

/-!
# 以简单闭测地线分解任意闭路

起点允许移动，系数环任意。每次在原同调类中取单条最短代表，若有真自交，切开的两段各自同调非零，
因而长度至少是局部零同调半径。对可切次数归纳，保留总长度上界。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Geodesic
open scoped Topology

open scoped ContDiff Bundle ENNReal


variable {X : Type*} [MetricSpace X] {R : Type*} [CommRing R]

/-- 一次真自交分成两条严格更短的闭路。 -/
theorem split_self (R : Type*) [CommRing R] (c : ClosedGeodesic X) (h : ¬ Pair.Simple c) :
    ∃ y : X, ∃ p q : Path y y,
      loopClass R p + loopClass R q = loopClass R c.path ∧
      p.length + q.length = c.path.length ∧
      p.length < c.path.length ∧ q.length < c.path.length := by
  unfold Pair.Simple Set.InjOn at h
  push Not at h
  obtain ⟨s,hs,t,ht,he,hne⟩ := h
  have hex : ∃ s t : I, s < t ∧ t < 1 ∧ c.path s = c.path t := by
    rcases hne.lt_or_gt with hst | hst
    · exact ⟨s,t,hst,ht.2,he⟩
    · exact ⟨t,s,hst,hs.2,he.symm⟩
  obtain ⟨a,b,hab,hb,he⟩ := hex
  have hv : Speed c.len c.path := by
    intro u v
    rw [Subtype.dist_eq,Real.dist_eq]
    exact Pair.geodesic_speed c u v
  have h₁ : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have h₂ : (b : ℝ) - a < 1 :=
    (sub_le_self _ a.property.1).trans_lt (show (b : ℝ) < 1 from hb)
  have hlt {r : ℝ} (hr : r < 1) : ENNReal.ofReal (c.len * r) < c.path.length := by
    have hp : c.len * r < c.len := (mul_lt_mul_of_pos_left hr c.len_pos).trans_eq (mul_one _)
    exact (ENNReal.ofReal_lt_ofReal_iff c.len_pos).mpr hp |>.trans_eq
      (ENNReal.ofReal_toReal c.rectifiable)
  refine ⟨c.path a, (c.path.subpath a b).cast rfl he, (across c.path a b).cast he rfl,
    Subtype.ext (across_add R c.path a b), across_length_add c.path hab.le, ?_, ?_⟩
  · exact (hv.interval c.len_pos.le hab.le).trans_lt (hlt h₂)
  · exact (hv.across_length c.len_pos.le a b).trans_lt (hlt (sub_lt_self _ h₁))


/-- 简单且在指定系数环下非零的闭测地线。 -/
def SimpleCycle (R X : Type*) [CommRing R] [MetricSpace X] :=
  {c : ClosedGeodesic X // Pair.Simple c ∧ loopClass R c.path ≠ 0}

namespace SimpleCycle

def cls (c : SimpleCycle R X) := loopClass R c.val.path
def mass (c : SimpleCycle R X) := c.val.path.length

theorem nonzero (c : SimpleCycle R X) : c.cls ≠ 0 := c.property.2
theorem mass_ge (c : SimpleCycle R X) {r : ℝ} (h : ShortTrivial R X r) :
    ENNReal.ofReal r ≤ c.mass := le_of_not_gt fun hl => c.nonzero (h _ _ hl)

end SimpleCycle

variable [CompactSpace X] {r : ℝ}

private theorem shorten_steps (hi : Intrinsic X) (hr : 0 < r) (h : ShortTrivial R X r)
    (n : ℕ) {x : X} (p : Path x x) (hp : p.length < ENNReal.ofReal (n*r)) :
    ∃ l : List (SimpleCycle R X), (l.map SimpleCycle.cls).sum = loopClass R p ∧
      (l.map SimpleCycle.mass).sum ≤ p.length := by
  induction n generalizing x with
  | zero => simp at hp
  | succ n ih =>
    by_cases hn : loopClass R p = 0
    · exact ⟨[], by simp [hn], by simp⟩
    obtain ⟨c,he,hmin⟩ := geodesic_minimizer hi ⟨r,hr,h⟩ p
      (ne_top_of_lt hp) hn
    have hle := hmin p rfl
    by_cases hs : Pair.Simple c
    · let g : SimpleCycle R X := ⟨c,hs,by rwa [he]⟩
      exact ⟨[g], by rw [List.map_singleton,List.sum_singleton]; exact he,
        by rw [List.map_singleton,List.sum_singleton]; exact hle⟩
    obtain ⟨y,s,t,hst,hl,hs,ht⟩ := split_self R c hs
    have hs' : ENNReal.ofReal r ≤ s.length := by
      by_contra! hlt
      rw [h _ _ hlt, zero_add] at hst
      exact ht.not_ge (hmin t (hst.trans he))
    have ht' : ENNReal.ofReal r ≤ t.length := by
      by_contra! hlt
      rw [h _ _ hlt, add_zero] at hst
      exact hs.not_ge (hmin s (hst.trans he))
    rw [Nat.cast_succ,add_mul,one_mul,ENNReal.ofReal_add (by positivity) hr.le] at hp
    have hl' := hl.le.trans hle
    obtain ⟨l₁,h₁,h₁'⟩ := ih s (lt_of_not_ge fun hb =>
      hp.not_ge (le_trans (add_le_add hb ht') hl'))
    obtain ⟨l₂,h₂,h₂'⟩ := ih t (lt_of_not_ge fun hb =>
      hp.not_ge (le_trans ((add_le_add hb hs').trans_eq (add_comm _ _)) hl'))
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [List.map_append,List.sum_append,h₁,h₂,hst,he]
    · rw [List.map_append,List.sum_append]
      exact (add_le_add h₁' h₂').trans hl'


/-- 任何有限长闭路都同调于简单、非零的闭测地线之和，总长度不增加。 -/
theorem simple_decomposition (hi : Intrinsic X)
    (h : ∃ r > 0, ShortTrivial R X r)
    {x : X} (p : Path x x) (hp : p.length ≠ ⊤) :
    ∃ l : List (SimpleCycle R X), (l.map SimpleCycle.cls).sum = loopClass R p ∧
      (l.map SimpleCycle.mass).sum ≤ p.length := by
  obtain ⟨r,hr,hr'⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (p.length.toReal / r)
  exact shorten_steps hi hr hr' n p ((ENNReal.lt_ofReal_iff_toReal_lt hp).mpr
    ((div_lt_iff₀ hr).mp hn))

/-- 一维奇异同调由简单闭测地线张成，无需每个同调类都有单条闭路代表。 -/
theorem simple_span [Nonempty X] (hi : Intrinsic X)
    (h : ∃ r > 0, Represent.BallTrivial R X r) :
    Submodule.span R (Set.range (SimpleCycle.cls (R := R) (X := X))) = ⊤ := by
  obtain ⟨r,hr,hh⟩ := h
  let T := Submodule.span R (Set.range (SimpleCycle.cls (R := R) (X := X)))
  let b := Classical.arbitrary X
  have hle : cyclesMod R X ≤ Submodule.map (cyclesMod R X).subtype T := by
    apply Represent.cycles_le hi hr hh b
    intro p hp
    obtain ⟨l,he,_⟩ := simple_decomposition hi ⟨r,hr,hh.short⟩ p hp
    refine ⟨loopClass R p, ?_, rfl⟩
    rw [← he]
    exact T.list_sum_mem (fun _ hu => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      exact Submodule.subset_span (Set.mem_range_self a))
  apply top_unique
  intro u _
  obtain ⟨v,hv,he⟩ := hle u.property
  exact (show v = u from Subtype.ext he) ▸ hv


variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) M]

theorem surface_simple_decomposition (R : Type*) [CommRing R] {x : M}
    (p : Path x x) (hp : p.length ≠ ⊤) :
    ∃ l : List (SimpleCycle R M), (l.map SimpleCycle.cls).sum = loopClass R p ∧
      (l.map SimpleCycle.mass).sum ≤ p.length :=
  simple_decomposition riemannian_intrinsic (local_null_length R) p hp

theorem surface_simple_span (R : Type*) [CommRing R] [Nonempty M] :
    Submodule.span R (Set.range (SimpleCycle.cls (R := R) (X := M))) = ⊤ :=
  simple_span riemannian_intrinsic (local_null_ball R)

variable [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
  (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]

/-- 即使系数环不是域，光滑简单闭路也张成整个一维同调。 -/
theorem surface_seam_span (R : Type*) [CommRing R] [Nonempty M] :
    Submodule.span R (Set.range (fun c : Seam.Loop M => loopClass R c.path)) = ⊤ := by
  apply top_unique
  rw [← surface_simple_span (M := M) R]
  apply Submodule.span_mono
  rintro _ ⟨c,rfl⟩
  exact ⟨geodesicLoop c.val c.property.1,rfl⟩

omit [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
  (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)] in
/-- 整同调的每个类都是有向简单闭测地线的有限和。 -/
theorem integral_sum [Nonempty M] (a : H1 ℤ M) :
    ∃ l : List (SimpleCycle ℤ M), (l.map SimpleCycle.cls).sum = a := by
  obtain ⟨p,hp,he⟩ := loop_of_class_int riemannian_intrinsic (local_null_ball ℤ)
    (Classical.arbitrary M) a
  obtain ⟨l,hl,_⟩ := surface_simple_decomposition ℤ p hp
  exact ⟨l,hl.trans he⟩

end BKP.Intersection
