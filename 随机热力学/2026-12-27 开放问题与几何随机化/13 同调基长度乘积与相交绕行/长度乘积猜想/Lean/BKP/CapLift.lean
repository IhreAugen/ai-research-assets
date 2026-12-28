module
public import BKP.CapRoutes
public import BKP.IntersectionContacts

/-!
# 从封帽面的非零闭路得到共同开集中的闭路

先在闭底面上选基点，再作有限接触近似。逐段换弧后的闭路和原路在
封帽面上同调。最后用领圈推移把闭底面送入开补集，长度只多任意小量。
-/
@[expose] public noncomputable section
namespace BKP.Tree.Paired.Caps
open Set Function unitInterval Singular Manifold Bundle Filter
open scoped Topology ENNReal Classical ContDiff Bundle
variable {X M C : Type*} [MetricSpace X] [MetricSpace M] {m : ℕ}
  {T : Terminals X m} {B : Caps T C M} {x y : X} (R : Type) [CommRing R]

theorem Rims.hit (H : B.Rims) (p : Path x x) (hz : loopClass R p ≠ 0) :
    ∃ t, p t ∈ B.base := by
  by_contra! hh
  have hm := B.classify p (show (0 : I) < 1 from zero_lt_one)
    (fun t _ h => hh t (B.rings_base h))
  rw [Path.subpath_zero_one] at hm
  rcases hm with h | ⟨c,h⟩
  · exact hh 0 (h (mem_range_self _))
  exact hz (H.vanish R c p h)

theorem rotate (p : Path x x) (t : I) :
    ∃ q : Path (p t) (p t), loopClass R q = loopClass R p ∧ q.length = p.length := by
  refine ⟨((p.subpath t 1).cast rfl p.target.symm).trans
    ((p.subpath 0 t).cast p.source.symm rfl),?_,?_⟩
  · apply Subtype.ext
    change edge R _ = edge R _
    rw [Singular.join,add_comm]
    exact split_whole R p t
  rw [Path.length_trans,add_comm]
  simpa only [Path.subpath_zero_one] using! subpath_add p (show (0 : I) ≤ t from t.property.1)
    (show t ≤ (1 : I) from t.property.2)

/-- 固定基点和一链等价类的有限接触近似。 -/
def Approximates (B : Caps T C M) : Prop :=
  ∀ {x y : X} (p : Path x y), p.length ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
    ∃ q : Path x y, edge R q.toContinuousMap = edge R p.toContinuousMap ∧
      q.length ≤ p.length + ENNReal.ofReal ε ∧ {t | q t ∈ B.rings}.Finite

theorem approximates_of_straight [Finite C] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℝ, Plane) ∞ X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
    [IsRiemannianManifold 𝓘(ℝ, Plane) X]
    (h : Contact.Straight B.rings) : B.Approximates R :=
  fun p hp _ hε => Contact.approximate R
    (isClosed_iUnion_of_finite (fun _ => isClosed_frontier)) h p hp hε

theorem Rims.bottom_loop (H : B.Rims) (ha : B.Approximates R)
    (p : Path x x) (hp : p.length ≠ ⊤) (hz : loopClass R p ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ↥B.base, ∃ q : Path a a,
      induced R (Seam.into B.base) (loopClass R q) = loopClass R p ∧
        B.cost (q.map continuous_subtypeVal) ≤ p.length + ENNReal.ofReal ε := by
  obtain ⟨t,ht⟩ := H.hit R p hz
  obtain ⟨r,hr,he⟩ := rotate R p t
  obtain ⟨s,hs,hl,hf⟩ := ha r (he.symm ▸ hp) ε hε
  obtain ⟨q,hq,hq',heq⟩ := H.replace R s hf ht ht
  let a : ↥B.base := ⟨p t,ht⟩
  let v : Path a a := ⟨⟨fun u => ⟨q u,hq (mem_range_self _)⟩,q.continuous.subtype_mk _⟩,
    Subtype.ext q.source,Subtype.ext q.target⟩
  refine ⟨a,v,?_,?_⟩
  · rw [induced_loop,← hr]
    exact Subtype.ext (heq.trans hs)
  rw [he] at hl
  exact hq'.trans hl

variable {U : Set M} {j : C(↥U,X)}

/-- 只要求按每条路径的实际费用控制推移。不要求回投在不同侧之间单射。 -/
structure Inset (B : Caps T C M) (j : C(↥U,X)) (F : C(↥B.base,↥U)) (r : ℝ) : Prop where
  same : induced R (j.comp F) = induced R (Seam.into B.base)
  length : ∀ {a b : ↥B.base} (q : Path a b), (q.map F.continuous).length ≤
    ENNReal.ofReal r * B.cost (q.map continuous_subtypeVal)

def Pushes (B : Caps T C M) (j : C(↥U,X)) : Prop :=
  ∀ r : ℝ, 1 < r → ∃ F : C(↥B.base,↥U), B.Inset R j F r

theorem stretch_small {L : ℝ≥0∞} (hL : L ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ ENNReal.ofReal r * L ≤ L + ENNReal.ofReal ε := by
  have ht : Tendsto (fun r : ℝ => r * L.toReal) (𝓝[>] (1:ℝ)) (𝓝 (1 * L.toReal)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  have he : 1 * L.toReal < L.toReal + ε := by simpa using hε
  obtain ⟨r,hr,hl⟩ := ((show ∀ᶠ r in 𝓝[>] (1:ℝ), r ∈ Ioi (1:ℝ) from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  change 1 < r at hr
  change r * L.toReal < L.toReal + ε at hl
  refine ⟨r,hr,?_⟩
  have h := ENNReal.ofReal_le_ofReal hl.le
  rwa [ENNReal.ofReal_mul (by linarith : 0 ≤ r),
    ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hL] at h

theorem Rims.lifts (H : B.Rims) (ha : B.Approximates R) (hi : B.Pushes R j) :
    Seam.Lifts j R := by
  intro x p hp hz ε hε
  have hd : 0 < ε/2 := by positivity
  obtain ⟨a,q,hq,hl⟩ := H.bottom_loop R ha p hp hz hd
  obtain ⟨r,hr,he⟩ := stretch_small (ENNReal.add_ne_top.mpr
    ⟨hp,ENNReal.ofReal_ne_top (r := ε/2)⟩) hd
  obtain ⟨F,hF⟩ := hi r hr
  refine ⟨F a,q.map F.continuous,?_,?_⟩
  · rw [← induced_loop,← induced_comp,hF.same,hq]
  refine (hF.length q).trans ((mul_le_mul_of_nonneg_left hl bot_le).trans (he.trans ?_))
  rw [add_assoc,← ENNReal.ofReal_add hd.le hd.le,add_halves]

end BKP.Tree.Paired.Caps
