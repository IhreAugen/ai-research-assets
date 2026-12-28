module

public import BKP.IntersectionCrossingModTwo

/-!
# 管带内将路径推到正侧的奇异方形

同一块宽度内，沿每条径向纤维把路径推向固定正侧。用奇异方形的边界公式，
把任意小弧的读数还原为两端径向移动的读数差。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical


variable {M V : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A) (i : ↥A)
  {R : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {u : ℝ} (hu : u ∈ Ioo 0 S.width)

def stripStep (u r : ℝ) (t : I) : ℝ := (1 - (t:ℝ))*u + (t:ℝ)*r

include hu in
lemma strip_bound {r : ℝ} (hr : |r| < S.width) (t : I) :
    |stripStep u r t| < S.width := by
  have h := convex_Ioo (-S.width) S.width (abs_lt.mp (show |u| < S.width by
    rw [abs_of_pos hu.1]; exact hu.2)) (abs_lt.mp hr) (sub_nonneg.mpr t.property.2)
    t.property.1 (sub_add_cancel 1 (t:ℝ))
  exact abs_lt.mpr h

def fromFront (z : Strip) (hz : |z.2| < S.width) : C(I,M) where
  toFun t := (S.band i).U (z.1,stripStep u z.2 t)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((S.band i).diffeo (z.1,stripStep u z.2 t)
      ((S.strip_bound hu hz t).trans (S.small i))).1.continuousAt.comp
      (f := fun t => (z.1,stripStep u z.2 t)) (by unfold stripStep; fun_prop)

def inBand (v : C(I,Strip)) (hv : ∀ t, |(v t).2| < S.width) : C(I,M) where
  toFun t := (S.band i).U (v t)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((S.band i).diffeo (v t) ((hv t).trans (S.small i))).1.continuousAt.comp
      v.continuous.continuousAt

def Silent (E : ChainsMod R M →ₗ[R] V) (U : Set M) : Prop :=
  ∀ p : C(I,M), (∀ t, p t ∈ U) → E (edge R p) = 0

variable (E : ChainsMod R M →ₗ[R] V) (hE : Silent E (Seam.space A))

include hE in
theorem radial_difference (v : C(I,Strip)) (hv : ∀ t, |(v t).2| < S.width) :
    E (edge R (S.inBand i v hv)) =
    E (edge R (S.fromFront i hu (v 1) (hv 1))) - E (edge R (S.fromFront i hu (v 0) (hv 0))) := by
  let G := fun w : I × I => ((v w.2).1,stripStep u (v w.2).2 w.1)
  have hg : Continuous G := by unfold G stripStep; fun_prop
  have hc : Continuous ((S.band i).U ∘ G) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ((S.band i).diffeo (G w)
      ((S.strip_bound hu (hv w.2) w.1).trans (S.small i))).1.continuousAt.comp
      hg.continuousAt
  let H : C(I × I,M) := ⟨(S.band i).U ∘ G,hc⟩
  let q : C(I,M) := ⟨fun t => H (0,t),by fun_prop⟩
  have he (t : I) : H (1,t) = S.inBand i v hv t := by
    change (S.band i).U ((v t).1,stripStep u (v t).2 1) = (S.band i).U (v t)
    simp [stripStep]
  have hq : E (edge R q) = 0 := by
    apply hE
    intro t
    change (S.band i).U ((v t).1,stripStep u (v t).2 0) ∈ Seam.space A
    rw [show stripStep u (v t).2 0 = u by simp [stripStep]]
    exact S.inside (by rw [abs_of_pos hu.1]; exact hu.2) hu.1.ne'
  have h := homotopy_square R H (f := q) (fun _ => rfl) he (.id I)
  simp only [boundary_generator,map_sub,tracks,Finsupp.linearCombination_single,one_smul] at h
  have h' := congrArg E h
  rw [map_sub,map_sub] at h'
  change E (edge R (S.inBand i v hv)) - E (edge R q) = _ at h'
  rw [hq,sub_zero] at h'
  exact h'

include hu in
lemma neg_in_width : |-u| < S.width := by
  rw [abs_neg,abs_of_pos hu.1]
  exact hu.2

def coreFiber : C(I,M) :=
  S.fromFront i hu (0,-u) (S.neg_in_width hu)

include hE in
/-- 其余法向段由水平同伦方形移至固定横弧。负侧同正侧分别处理，避免相对链穿过缝。 -/
theorem fromFront_off (h₀ : E (edge R (S.coreFiber i hu)) = 0)
    (z : Strip) (hz : |z.2| < S.width) (hn : z.2 ≠ 0) :
    E (edge R (S.fromFront i hu z hz)) = 0 := by
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · let v : C(I,Strip) := ⟨fun t => ((t:ℝ)*z.1,stripStep (-u) z.2 t),by
      unfold stripStep; fun_prop⟩
    have he (t : I) : (v t).2 ∈ Ioo (-S.width) (0:ℝ) := by
      have h₁ : -u ∈ Ioo (-S.width) (0:ℝ) := ⟨neg_lt_neg hu.2,neg_lt_zero.mpr hu.1⟩
      have h₂ : z.2 ∈ Ioo (-S.width) (0:ℝ) := ⟨(abs_lt.mp hz).1,hneg⟩
      exact convex_Ioo _ _ h₁ h₂ (sub_nonneg.mpr t.property.2) t.property.1
        (sub_add_cancel 1 (t:ℝ))
    have hv (t : I) : |(v t).2| < S.width :=
      abs_lt.mpr ⟨(he t).1,(he t).2.trans S.pos⟩
    have ha := S.radial_difference i hu E hE v hv
    have hq : E (edge R (S.inBand i v hv)) = 0 :=
      hE _ (fun t => S.inside (hv t) (he t).2.ne)
    rw [hq,eq_comm,sub_eq_zero] at ha
    have h₁ : v 1 = z := by simp [v,stripStep]
    have h₂ : v 0 = (0,-u) := by simp [v,stripStep]
    have hc : ∀ (a b : Strip) (ha : |a.2| < S.width) (hb : |b.2| < S.width), a = b →
        S.fromFront i hu a ha = S.fromFront i hu b hb := by
      rintro _ _ _ _ rfl
      rfl
    rw [hc _ z _ hz h₁,hc _ (0,-u) _ (S.neg_in_width hu) h₂] at ha
    exact ha.trans h₀
  apply hE
  intro t
  have h : 0 < stripStep u z.2 t :=
    convex_Ioi (0:ℝ) hu.1 hpos (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel 1 (t:ℝ))
  exact S.inside (S.strip_bound hu hz t) h.ne'

include hu in
lemma center_width : |(0:ℝ)| < S.width := by rw [abs_zero]; exact hu.1.trans hu.2

def axisLift (s : ℝ) : C(I,M) := S.fromFront i hu (s,0) (S.center_width hu)

/-- 双侧条件保证同一轴点的法向路径与所取展开参数无关。 -/
theorem axisLift_eq (hi : (S.band i).sign = 1) {s t : ℝ}
    (he : run i.val.path s = run i.val.path t) :
    S.axisLift i hu s = S.axisLift i hu t := by
  have h : (s:Circle) = t := (simple_iff.mpr i.val.simple) he
  ext a
  have ha := S.sheet_congr (S.front i) h (stripStep u 0 a)
  change (S.band i).U (s,stripStep u 0 a) = (S.band i).U (t,stripStep u 0 a)
  simpa [sheet,front,dir,S.turns_one i hi] using ha

/-- 把值只留在轴上。选取原闭路的任意原像作参数。 -/
def axisValue (x : M) :=
  if h : x ∈ Seam.carrier i.val then E (edge R (S.axisLift i hu h.choose)) else 0

theorem axisValue_at (hi : (S.band i).sign = 1) (s : ℝ) :
    S.axisValue i hu E (run i.val.path s) = E (edge R (S.axisLift i hu s)) := by
  have hx : run i.val.path s ∈ Seam.carrier i.val := run_mem _ _
  rw [axisValue,dite_eq_left hx]
  have h : run i.val.path hx.choose = run i.val.path s :=
    (run_eq _ _).trans hx.choose_spec
  rw [S.axisLift_eq i hu hi h]

def sumValue (x : M) := ∑ j : ↥A, S.axisValue j hu E x

theorem sumValue_off {x : M} (hx : x ∈ Seam.space A) : S.sumValue hu E x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact dite_eq_right (fun h => hx (mem_iUnion₂.mpr ⟨j.val,j.property,h⟩))

include hE in
theorem fromFront_eq (hi : (S.band i).sign = 1) (h₀ : E (edge R (S.coreFiber i hu)) = 0)
    (z : Strip) (hz : |z.2| < S.width) :
    E (edge R (S.fromFront i hu z hz)) = S.sumValue hu E ((S.band i).U z) := by
  obtain ⟨s,r⟩ := z
  change |r| < S.width at hz
  by_cases hr : r = 0
  · subst r
    rw [(S.band i).center,sumValue,Finset.sum_eq_single i,S.axisValue_at i hu E hi]
    · rfl
    · intro j _ hne
      have h : run i.val.path s ∉ Seam.carrier j.val :=
        fun hm => hne (S.unique (S.center j hm) (S.center i (run_mem _ _)))
      rw [axisValue,dite_eq_right h]
    exact fun h => False.elim (h (Finset.mem_univ _))
  rw [S.sumValue_off hu E (S.inside hz hr)]
  exact S.fromFront_off i hu E hE h₀ (s,r) hz hr

/-- 只在展开管带的一张图内取逆，不需要连续选取全局实数角度。 -/
theorem lift_near {x : M} (hx : x ∈ Seam.carrier i.val) :
    ∃ U ∈ 𝓝 x, ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ U) →
      ∃ v : C(I,Strip), (∀ t, |(v t).2| < S.width) ∧
        ∀ t, (S.band i).U (v t) = p t := by
  obtain ⟨s,rfl⟩ := hx
  rw [← run_eq i.val.path s,← (S.band i).center]
  obtain ⟨_,e,hs,he,_⟩ := (S.band i).diffeo (s,0) (by simpa using (S.band i).pos)
  have ht : Tendsto e.symm (𝓝 ((S.band i).U (s,0))) (𝓝 ((s:ℝ),0)) := by
    rw [he.self_of_nhds]
    simpa only [e.left_inv hs] using (e.continuousAt_symm (e.map_source hs)).tendsto
  have hb : ∀ᶠ z : Strip in 𝓝 ((s:ℝ),0), |z.2| < S.width :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using S.pos))
  have hs' : (S.band i).U (s,0) ∈ e.target := he.self_of_nhds.symm ▸ e.map_source hs
  refine ⟨_,inter_mem (e.open_target.mem_nhds hs') (ht.eventually (hb.and he)),?_⟩
  intro a b p hp
  let v : C(I,Strip) := ⟨e.symm ∘ p,e.symm.continuousOn.comp_continuous p.continuous
    (fun t => (hp t).1)⟩
  exact ⟨v,fun t => (hp t).2.1,fun t => (hp t).2.2.trans (e.right_inv (hp t).1)⟩

include hE in
theorem local_difference (hs : ∀ j, (S.band j).sign = 1)
    (h₀ : ∀ j, E (edge R (S.coreFiber j hu)) = 0) (x : M) :
    ∃ W ∈ 𝓝 x, ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ W) →
      E (edge R p.toContinuousMap) = S.sumValue hu E b - S.sumValue hu E a := by
  by_cases hx : x ∈ Seam.space A
  · refine ⟨_,(Seam.space_open A).mem_nhds hx,?_⟩
    intro a b p hp
    have ha : a ∈ Seam.space A := by simpa using hp 0
    have hb : b ∈ Seam.space A := by simpa using hp 1
    rw [S.sumValue_off hu E ha,S.sumValue_off hu E hb,sub_self]
    exact hE _ hp
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp (show x ∈ Seam.removed A from not_not.mp hx)
  let j : ↥A := ⟨c,hc⟩
  obtain ⟨W,hW,hw⟩ := S.lift_near j hx
  refine ⟨W,hW,?_⟩
  intro a b p hp
  obtain ⟨v,hv,he⟩ := hw p hp
  have he' : p.toContinuousMap = S.inBand j v hv := ContinuousMap.ext fun t => (he t).symm
  rw [he',S.radial_difference j hu E hE,S.fromFront_eq j hu E hE (hs j) (h₀ j),
    S.fromFront_eq j hu E hE (hs j) (h₀ j),he,he,p.target,p.source]

include hE in
/-- 避缝边与每条固定横弧都读零，则所有奇异循环也读零。
推广到任意交换环，不要求整同调预先自由。 -/
theorem vanishes (hs : ∀ j, (S.band j).sign = 1)
    (h₀ : ∀ j, E (edge R (S.coreFiber j hu)) = 0) (z : H1 R M) : E z.val = 0 := by
  let g := S.sumValue hu E
  have hg (p : C(I,M)) : E (edge R p) = g (p 1) - g (p 0) := by
    let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
    let D (s t : I) := E (edge R (q.subpath s t).toContinuousMap) = g (q t) - g (q s)
    have ht : IsTrans I D := by
      constructor
      intro a b c hab hbc
      unfold D at *
      rw [← split_path R q a b c,map_add,hab,hbc]
      abel
    have hn (s : I) : ∀ᶠ t in 𝓝 s, D s t ∧ D t s := by
      obtain ⟨W,hW,hp⟩ := S.local_difference hu E hE hs h₀ (q s)
      obtain ⟨l,r,h₁,h₂,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
        (q.continuous.continuousAt.preimage_mem_nhds hW)
      have h (a b : I) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) : D a b := by
        apply hp
        apply range_subset_iff.mp
        rw [Path.range_subpath]
        exact image_subset_iff.mpr ((uIcc_subset_Icc ha hb).trans hsub)
      filter_upwards [h₂] with t h'
      exact ⟨h _ _ h₁ h',h _ _ h' h₁⟩
    have he := PreconnectedSpace.induction₂' D hn ht 0 1
    unfold D at he
    rw [Path.subpath_zero_one] at he
    exact he
  let T := Finsupp.linearCombination R g
  have he : E.comp (boundaries R M).mkQ = T.comp (boundary R M) := by
    apply Finsupp.lhom_ext
    intro p r
    rw [show Finsupp.single p r = r • generator R p by simp [generator],
      map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,boundary_generator]
    rw [show E ((boundaries R M).mkQ (generator R p)) = _ from hg p]
    simp [T]
  obtain ⟨e,hz,he'⟩ := z.property
  rw [← he',← LinearMap.comp_apply,he,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]

local notation "J" => 𝓘(ℝ, Plane)
variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

theorem coreFiber_eq (hi : (S.band i).sign = 1) :
    S.coreFiber i hu = (S.normalArc i hi hu).toContinuousMap := by
  ext t
  change (S.band i).U (0,stripStep u (-u) t) = (S.band i).U (0,crossCoord u t)
  rw [show stripStep u (-u) t = crossCoord u t by unfold stripStep crossCoord; ring]

end BKP.Tube.System
