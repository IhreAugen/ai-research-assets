module

public import BKP.IntersectionCrossingRead

/-!
# 双侧缝的整数局部势

在管带中以正侧为 −1，负侧为 0。管带外的坐标取在整条缝的开补集上，势恒为 0。
两个坐标的重叠处势差局部常数；因此任意交换环上的边积分都消去三角边界。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical


variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A) (i : ↥A)

/-- 管带展开参数中横坐标为正的一半。 -/
def plusRegion : Set M := (S.band i).U '' {z : Strip | z.2 ∈ Ioo 0 S.width}

variable (hi : (S.band i).sign = 1)

include hi in
/-- 双侧缝的正侧不会同负侧重合。这一步不能用于单侧缝。 -/
theorem plus_iff (s r : ℝ) (hr : |r| < S.width) :
    (S.band i).U (s,r) ∈ S.plusRegion i ↔ 0 < r := by
  constructor
  · rintro ⟨⟨t,u⟩,hu,h⟩
    change u ∈ Ioo 0 S.width at hu
    have hn : r ≠ 0 := S.away (i := i) (s := s)
      (h ▸ S.inside (i := i) (s := t) (r := u) (by rw [abs_of_pos hu.1]; exact hu.2) hu.1.ne')
    rcases lt_or_gt_of_ne hn with h'|h'
    · have hneg : -r ∈ Ioo 0 S.width := ⟨neg_pos.mpr h',by rwa [abs_of_neg h'] at hr⟩
      have he : S.sheet (S.front i) (t,u) = S.sheet (S.back i hi) (s,-r) := by
        simpa [sheet,front,back,dir,S.turns_one i hi] using h
      exact False.elim (S.front_ne_back i hi (S.sheet_unique hu hneg he).1)
    exact h'
  exact fun h => ⟨(s,r),⟨h,by rwa [abs_of_pos h] at hr⟩,rfl⟩

include hi in
theorem plus_local {x : M} (hx : x ∈ S.zone i) (hn : x ∉ Seam.carrier i.val) :
    ∀ᶠ y in 𝓝 x, y ∈ S.plusRegion i ↔ x ∈ S.plusRegion i := by
  obtain ⟨⟨s,r⟩,hr,rfl⟩ := hx
  change |r| < S.width at hr
  have h₀ : r ≠ 0 := by
    rintro rfl
    apply hn
    rw [(S.band i).center]
    exact run_mem _ _
  have hsign : ∀ᶠ z : Strip in 𝓝 (s,r), 0 < z.2 ↔ 0 < r := by
    rcases lt_or_gt_of_ne h₀ with h|h
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with z hz
      exact iff_of_false (not_lt.mpr hz.le) (not_lt.mpr h.le)
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact iff_of_true hz h
  have hdom : ∀ᶠ z : Strip in 𝓝 (s,r), |z.2| < S.width :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hr)
  filter_upwards [((S.band i).diffeo (s,r) (hr.trans (S.small i))).image_mem
    (hsign.and hdom)] with y hy
  obtain ⟨z,⟨ha,hb⟩,rfl⟩ := hy
  rw [S.plus_iff i hi s r hr,S.plus_iff i hi z.1 z.2 hb]
  exact ha

variable (R : Type*) [CommRing R]

/-- 选定正侧。局部势差可以跨越缝，但在两个图的交上必须局部常值。 -/
def seamPotential (hi : (S.band i).sign = 1) : Potential M Bool R where
  U b := if b then S.zone i else (Seam.carrier i.val)ᶜ
  isOpen b := by
    cases b
    · exact (isCompact_range i.val.path.continuous).isClosed.isOpen_compl
    exact S.opened _
  cover x := by
    by_cases hx : x ∈ Seam.carrier i.val
    · exact ⟨true,S.center i hx⟩
    exact ⟨false,hx⟩
  value b x := if b then (if x ∈ S.plusRegion i then -1 else 0) else 0
  shifts b d x hb hd := by
    cases b <;> cases d
    · exact Eventually.of_forall (fun _ => rfl)
    · filter_upwards [S.plus_local i hi hd hb] with y hy
      simp [hy]
    · filter_upwards [S.plus_local i hi hb hd] with y hy
      simp [hy]
    exact Eventually.of_forall (fun _ => rfl)

def seamRead (hi : (S.band i).sign = 1) : H1 R M →ₗ[R] R :=
  (S.seamPotential i R hi).functional

theorem potential_away {x y : M} (p : Path x y)
    (hp : ∀ t, p t ∉ Seam.carrier i.val) :
    (S.seamPotential i R hi).integral p.toContinuousMap = 0 := by
  let T := S.seamPotential i R hi
  change T.inc _ 0 1 = 0
  rw [T.inc_chart _ isPreconnected_univ (i := false) (fun t _ => hp t)
    (mem_univ _) (mem_univ _)]
  exact sub_self _

theorem seamRead_away {x : M} (p : Path x x) (hp : Set.range p ⊆ Seam.space A) :
    S.seamRead i R hi (loopClass R p) = 0 := by
  rw [seamRead,Potential.eval_loop]
  apply S.potential_away
  exact fun t h => hp (mem_range_self t) (mem_iUnion₂.mpr ⟨i.val,i.property,h⟩)

/-- 用整数局部势读出的有向边积分，沿唯一的整数环同态换系数。 -/
theorem potential_cast (p : C(I,M)) :
    ((S.seamPotential i ℤ hi).integral p : R) = (S.seamPotential i R hi).integral p := by
  let Z := S.seamPotential i ℤ hi
  let T := S.seamPotential i R hi
  have hv (b : Bool) (z : M) : (Z.value b z : R) = T.value b z := by
    cases b <;> simp [Z,T,seamPotential]
  let f := fun t : I => (Z.primitive p t : R) - T.primitive p t
  have hf (t : I) : ∀ᶠ u in 𝓝 t, f u = f t := by
    obtain ⟨b,hb⟩ := Z.cover (p t)
    filter_upwards [Z.primitive_fits p t b hb, T.primitive_fits p t b hb] with u hu hu'
    have h := congrArg (Int.cast : ℤ → R) hu
    rw [Int.cast_sub,Int.cast_sub,hv,hv] at h
    unfold f
    linear_combination h - hu'
  have he := constant_of_local f hf 1 0
  change ((Z.primitive p 1 - Z.primitive p 0 : ℤ) : R) = T.primitive p 1 - T.primitive p 0
  rw [Int.cast_sub]
  unfold f at he
  linear_combination he

theorem seamRead_cast {x : M} (p : Path x x) :
    (S.seamRead i ℤ hi (loopClass ℤ p) : R) = S.seamRead i R hi (loopClass R p) := by
  rw [seamRead,seamRead,Potential.eval_loop,Potential.eval_loop]
  exact S.potential_cast i hi R _

theorem seamRead_interior {U : Set M} (hu : U ⊆ (Seam.carrier i.val)ᶜ)
    (z : H1 R ↥U) : S.seamRead i R hi (induced R (Seam.into U) z) = 0 := by
  let T := S.seamPotential i R hi
  change T.onChains (pushChains R (Seam.into U) z.val) = 0
  obtain ⟨e,he⟩ := (boundaries R ↥U).mkQ_surjective z.val
  rw [← he,push_mk]
  change Finsupp.linearCombination R T.integral (pushEdges R (Seam.into U) e) = 0
  clear he
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single p a =>
    let q : Path (p 0).val (p 1).val := ⟨(Seam.into U).comp p,rfl,rfl⟩
    have h : T.integral ((Seam.into U).comp p) = 0 :=
      S.potential_away i hi R q (fun t => hu (p t).property)
    simp [pushEdges,h]

/-- 对整组原缝，双侧缝的有向读数都为零，包含自配对。 -/
theorem seamRead_seam (j : ↥A) : S.seamRead i R hi (loopClass R j.val.path) = 0 := by
  rw [seamRead,Potential.eval_loop]
  by_cases h : i = j
  · subst j
    let T := S.seamPotential i R hi
    change T.inc _ 0 1 = 0
    rw [T.inc_chart _ isPreconnected_univ (i := true)
      (fun t _ => S.center i (mem_range_self t)) (mem_univ _) (mem_univ _)]
    change T.value true (i.val.path 1) - T.value true (i.val.path 0) = 0
    rw [i.val.path.target,i.val.path.source,sub_self]
  apply S.potential_away
  exact fun t he => h (S.unique (S.center i he) (S.center j (mem_range_self t)))

end BKP.Tube.System
