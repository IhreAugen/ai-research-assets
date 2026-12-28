module
public import BKP.EdgeFrame

/-!
# 在闭集外相对地选择正则截面

保留图上每个截面值，同时保留指定交点一整块邻域内的函数。
只在其余点应用正则值选择。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Singular BKP.Intersection BKP.CoreIntegral BKP.Segments BKP.Graph
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.EdgeDual

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000

open BKP.Intersection.Transversal

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J ∞ M] [CompactSpace M] (P : Potential M M F₂)
    {K : Set M}

def blank (M : Type*) : Empty → ℝ → M := fun i => nomatch i

theorem vanishing_bumps (hk : IsClosed K) :
    ∃ B : M → P.Bump, (∀ i, ∀ x ∈ K, (B i).b x = 0) ∧
      ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∉ K → (B x).b y ≠ 0 := by
  obtain ⟨g,hg,hs,_⟩ := hk.isOpen_compl.exists_contMDiff_support_eq J (n := ⊤)
  choose B hB using P.bump_exists
  let C (i : M) : P.Bump :=
    { index := (B i).index
      b := fun y => (B i).b y * g y
      smooth := (B i).smooth.mul hs
      supported := (closure_mono (show Function.support (fun y => (B i).b y * g y) ⊆
        Function.support (B i).b from fun y hy hz => hy (by simp [hz]))).trans
          (B i).supported }
  refine ⟨C,?_,?_⟩
  · intro i y hy
    have h : g y = 0 := by
      by_contra h'
      exact (show y ∈ Kᶜ by rw [← hg]; exact h') hy
    simp [C,h]
  intro x
  refine ⟨{y | (B x).b y ≠ 0},(B x).smooth.continuous.continuousAt.eventually_ne (hB x),?_⟩
  intro y hy hyk
  exact mul_ne_zero hy (show y ∈ Function.support g from hg.symm ▸ show y ∈ Kᶜ from hyk)

variable {P}

omit [IsManifold J ∞ M] [CompactSpace M] in
theorem blank_diff : ∀ i t, MDifferentiableAt L₁ J (blank M i) t := fun i => nomatch i

theorem transverse_off (q : P.Signed) (hk : IsClosed K)
    (hgood : ∀ x ∈ K, q.Good (blank M) x) :
    ∃ r : P.Signed, (∀ i x, x ∈ K → r.f i x = q.f i x) ∧
      ∀ x, r.Good (blank M) x := by
  obtain ⟨B,hzero,hcov⟩ := vanishing_bumps P hk
  choose U hU hn using hcov
  obtain ⟨F,hF,hc⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  suffices ∃ r : P.Signed, (∀ i x, x ∈ K → r.f i x = q.f i x) ∧
      ∀ x, x ∈ K ∨ (∃ j ∈ F, (B j).b x ≠ 0) → r.Good (blank M) x by
    obtain ⟨r,hr,h⟩ := this
    refine ⟨r,hr,fun x => h x (or_iff_not_imp_left.mpr ?_)⟩
    obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (hc (mem_univ x))
    exact fun h' => ⟨j,hj,hn j x hu h'⟩
  clear hF hc
  induction F using Finset.induction_on with
  | empty => exact ⟨q,fun _ _ _ => rfl,by simpa⟩
  | @insert i F _ ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨a,ha⟩ := r.improve (B i) blank_diff
    refine ⟨r.adjust (B i) a,?_,?_⟩
    · intro u x hx
      simp [Potential.Signed.adjust,hzero i x hx,hr u x hx]
    intro x hx
    by_cases hb : (B i).b x = 0
    · apply r.keep (B i) a blank_diff hb
      apply h
      simpa [hb] using hx
    exact ha x hb

/-- 在保留原函数的邻域上，零集恰是一个小正则水平。 -/
theorem finish_section (q : P.Signed) {a z : M} (ha : z ∈ P.U a)
    {f : M → ℝ} (hg : q.f a =ᶠ[𝓝 z] f)
    (hreg : ∀ᶠ y in 𝓝 z, mfderiv J L₁ f y ≠ 0)
    (hk : IsClosed K) (hfree : ∀ x ∈ K, x ≠ z → x ∉ q.zeros) :
    ∃ r : P.Signed, (∀ x, r.Good (blank M) x) ∧
      (∀ᶠ y in 𝓝 z, y ∈ r.zeros ↔ f y = 0) ∧
      ∀ x ∈ K, x ≠ z → x ∉ r.zeros := by
  have h : ∀ᶠ x in 𝓝 z, q.Good (blank M) x := by
    filter_upwards [(P.isOpen a).mem_nhds ha,hreg,eventually_eventually_nhds.mpr hg] with x hx hn he
    intro _
    refine ⟨a,hx,?_,fun i => nomatch i⟩
    have heq : q.f a =ᶠ[𝓝 x] f := he
    rw [derivative_eq heq]
    intro hh
    apply hn
    ext v
    exact DFunLike.congr_fun hh v
  obtain ⟨C,hc,ht,hU⟩ := exists_mem_nhds_isClosed_subset h
  obtain ⟨r,hr,hrg⟩ := transverse_off q (hk.union ht) (by
    intro x hx
    rcases hx with hx | hx
    · by_cases he : x = z
      · exact he ▸ h.self_of_nhds
      exact fun h' => (hfree x hx he h').elim
    exact hU hx)
  refine ⟨r,hrg,?_,?_⟩
  · filter_upwards [hc,hg,(P.isOpen a).mem_nhds ha] with y hy he hy'
    rw [r.mem_zeros hy',hr a y (.inr hy),he]
  intro x hx hne hzero
  exact hfree x hx hne fun i hi => (hr i x (.inl hx)).symm.trans (hzero i hi)

variable {V E : Type*} [Fintype E] (D : Drawing M V E) (e : E) (s : I)

theorem marked_zero (hr : Geometric.Regular D) (hs : s ∈ Ioo (0:I) 1)
    (hd : Injective (D.graph.pathMap F₂ D.pos D.path))
    {f : M → ℝ} (hf : ∀ᶠ y in 𝓝 (D.path e s), ContMDiffAt J L₁ ∞ f y ∧ mfderiv J L₁ f y ≠ 0)
    (hfz : f (D.path e s) = 0)
    (hsign : ∀ᶠ t in 𝓝 s, (t < s → f (D.path e t) < 0) ∧ (s < t → 0 < f (D.path e t))) :
    ∃ (A : Potential M M F₂) (r : A.Signed), (∀ x, r.Good (blank M) x) ∧
      (∀ᶠ y in 𝓝 (D.path e s), y ∈ r.zeros ↔ f y = 0) ∧
      ∀ x ∈ support D, x ≠ D.path e s → x ∉ r.zeros := by
  obtain ⟨B⟩ := gauge_exists D e s hr hs hd
  obtain ⟨q,hq,hk⟩ := B.prescribe hr hs (hf.mono fun _ h => h.1) hfz hsign
  exact ⟨B.P,finish_section q B.chart hq (hf.mono fun _ h => h.2)
    (support_compact D).isClosed hk⟩

end BKP.EdgeDual
