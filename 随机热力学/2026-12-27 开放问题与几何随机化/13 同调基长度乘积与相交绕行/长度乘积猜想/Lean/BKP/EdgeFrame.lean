module
public import BKP.EdgeGauge

/-!
# 在图上选择符号一致的光滑截面

在指定开边点的邻域内使用给定标量函数，其余各点只需保持符号。
使用有限个非负截断函数相加，因而每增加一项都不会在图上引入新的零点。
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

variable {M : Type*} [MetricSpace M] (P : Potential M M F₂)

/-- 把局部的二值标号读为实数符号。 -/
def sign (a x : M) : ℝ := if P.value a x = 0 then 1 else -1

lemma signs (a b x : M) : sign P a x * P.transition a b x = sign P b x := by
  unfold sign Potential.transition
  have h : ∀ u v : F₂, (if u = 0 then (1:ℝ) else -1) *
      (if u = v then 1 else -1) = (if v = 0 then 1 else -1) := by
    intro u v
    fin_cases u <;> fin_cases v <;> norm_num [show (1:F₂) ≠ 0 from one_ne_zero]
  exact h _ _

variable [ChartedSpace Plane M]

def frame (a : M) (w : M → ℝ) (hw : ContMDiff J L₁ ∞ w)
    (ha : tsupport w ⊆ P.U a) : P.Signed where
  f i y := P.transition i a y * w y
  smooth i x hi := by
    by_cases hx : x ∈ P.U a
    · have ht : ContMDiffAt J L₁ ∞ (fun y => P.transition i a x * w y) x :=
        contMDiffAt_const.mul (hw x)
      apply ht.congr_of_eventuallyEq
      filter_upwards [P.locally_constant hi hx] with y hy
      rw [hy]
    have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@ha x) hx)
    refine (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hz] with y hy
    change w y = 0 at hy
    simp [hy]
  glue i j x _ _ := by rw [← mul_assoc,P.transition_mul]

variable {P}

lemma frame_value (a : M) (w : M → ℝ) (hw : ContMDiff J L₁ ∞ w)
    (ha : tsupport w ⊆ P.U a) (i y : M) :
    sign P i y * (frame P a w hw ha).f i y = sign P a y * w y := by
  change sign P i y * (P.transition i a y * w y) = _
  rw [← mul_assoc,signs]

variable [CompactSpace M] [IsManifold J ∞ M]

lemma cutoff {x : M} {U : Set M} (h : U ∈ 𝓝 x) :
    ∃ χ : M → ℝ, ContMDiff J L₁ ∞ χ ∧ tsupport χ ⊆ U ∧
      (∀ y, 0 ≤ χ y) ∧ ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨K,hx,hc,hK⟩ := exists_mem_nhds_isClosed_subset h
  obtain ⟨f,hf,hz,hp⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) isClosed_singleton
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hx))
  rw [nhdsSet_singleton] at hf
  refine ⟨f,f.contMDiff,?_,fun y => (hp y).1,hf⟩
  exact (closure_minimal (show Function.support f ⊆ K from
    fun y hy => by_contra fun hn => hy (hz y hn)) hc).trans hK

lemma local_section {a x : M} {K U : Set M} (hu : U ∈ 𝓝 x) {w : M → ℝ}
    (hx : x ∈ P.U a) (hw : ∀ᶠ y in 𝓝 x, ContMDiffAt J L₁ ∞ w y)
    (h : ∀ᶠ y in 𝓝 x, y ∈ K → 0 ≤ sign P a y * w y) :
    ∃ q : P.Signed, (∀ y ∈ K, ∀ i, 0 ≤ sign P i y * q.f i y) ∧
      (q.f a =ᶠ[𝓝 x] w) ∧
      (∀ᶠ y in 𝓝 x, ∀ i, sign P i y * q.f i y = sign P a y * w y) ∧
      ∀ i z, z ∉ U → q.f i =ᶠ[𝓝 z] 0 := by
  obtain ⟨χ,hχ,hs,hp,h1⟩ := cutoff (inter_mem hu (inter_mem ((P.isOpen a).mem_nhds hx) (inter_mem hw h)))
  have hU := fun {y} (hy : y ∈ tsupport χ) => (hs hy).2
  let v : M → ℝ := fun y => χ y * w y
  have hv : ContMDiff J L₁ ∞ v := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ y).mul (hU hy).2.1
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change χ z = 0 at hz
    simp [v,hz]
  have ht : tsupport v ⊆ P.U a := by
    refine Subset.trans ?_ (fun y hy => (hU hy).1)
    exact closure_mono (show Function.support v ⊆ Function.support χ from
      fun y hy hz => hy (show χ y * w y = 0 by rw [hz,zero_mul]))
  refine ⟨frame P a v hv ht,?_,?_,?_,?_⟩
  · intro y hy i
    rw [frame_value,show v y = χ y * w y from rfl,← mul_assoc,mul_comm _ (χ y),mul_assoc]
    by_cases hn : χ y = 0
    · simp [hn]
    exact mul_nonneg (hp _) ((hU (subset_tsupport χ hn)).2.2 hy)
  · filter_upwards [h1] with y hy
    simp [frame,v,hy]
  · filter_upwards [h1] with y hy i
    rw [frame_value]
    simp [v,hy]
  intro i z hz
  have hn : z ∉ tsupport χ := fun h' => hz (hs h').1
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
  change χ y = 0 at hy
  simp [frame,v,hy]

def bundleSum (T : Finset M) (q : M → P.Signed) : P.Signed where
  f i y := ∑ x ∈ T, (q x).f i y
  smooth i y hi := ContMDiffAt.sum fun x _ => (q x).smooth i y hi
  glue i j y hi hj := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (q x).glue i j y hi hj

lemma signed_cover {K : Set M} {z a : M} {f : M → ℝ}
    (hk : IsCompact K) (hz : z ∈ K)
    (hx : z ∈ P.U a) (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt J L₁ ∞ f y) (hfz : f z = 0)
    (hpos : ∀ᶠ y in 𝓝 z, y ∈ K → y ≠ z → 0 < sign P a y * f y)
    (hconst : ∀ x ∈ K, x ≠ z → ∀ i, x ∈ P.U i →
      ∀ᶠ y in 𝓝 x, y ∈ K → P.value i y = P.value i x) :
    ∃ q : P.Signed, q.f a =ᶠ[𝓝 z] f ∧ ∀ x ∈ K, x ≠ z → x ∉ q.zeros := by
  have hn : ∀ᶠ y in 𝓝 z, y ∈ K → 0 ≤ sign P a y * f y := by
    filter_upwards [hpos] with y hy hyK
    by_cases he : y = z
    · simp [he,hfz]
    exact (hy hyK he).le
  obtain ⟨q,hq,hqa,hval,_⟩ := local_section (U := univ) univ_mem hx hf hn
  have hlocal (x : M) (h : x ∈ K) : ∃ r : P.Signed,
      (∀ y ∈ K, ∀ i, 0 ≤ sign P i y * r.f i y) ∧
      (∀ᶠ y in 𝓝 x, y ∈ K → y ≠ z → ∀ i, 0 < sign P i y * r.f i y) ∧
      r.f a =ᶠ[𝓝 z] (if x = z then f else 0) := by
    by_cases he : x = z
    · subst x
      refine ⟨q,hq,?_,by simpa using hqa⟩
      filter_upwards [hpos,hval] with y hy hj hyK hyz i
      rw [hj]
      exact hy hyK hyz
    obtain ⟨j,hj⟩ := P.cover x
    have hc : ∀ᶠ y in 𝓝 x, y ∈ K → sign P j y * sign P j x = 1 := by
      filter_upwards [hconst x h he j hj] with y hy hyK
      unfold sign
      rw [hy hyK]
      split <;> norm_num
    have hu : {z}ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds he
    obtain ⟨r,hr,_,hh,hs⟩ := local_section (w := fun _ => sign P j x) (K := K)
      hu hj (Eventually.of_forall fun _ => contMDiffAt_const)
      (hc.mono (fun y hy hyK => by rw [hy hyK]; norm_num))
    refine ⟨r,hr,?_,?_⟩
    · filter_upwards [hc,hh] with y hy hm hyK _ i
      rw [hm,hy hyK]
      norm_num
    rw [ite_eq_right he]
    exact hs _ _ (by simp)
  let _ : Nonempty P.Signed := ⟨q⟩
  choose! r hr hnear hzero using hlocal
  let U (x : M) := {y : M | y ∈ K → y ≠ z → ∀ i, 0 < sign P i y * (r x).f i y}
  obtain ⟨F,hF,hcover⟩ := hk.elim_nhds_subcover U hnear
  let T := insert z F
  have ht : ∀ i ∈ T, i ∈ K := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact hz
    exact hF _ h
  refine ⟨bundleSum T r,?_,?_⟩
  · have hev : ∀ᶠ y in 𝓝 z, ∀ i ∈ T, (r i).f a y = (if i = z then f else 0) y :=
      (eventually_all_finset T).mpr fun i hi => hzero i (ht i hi)
    filter_upwards [hev] with y hy
    change ∑ i ∈ T, (r i).f a y = f y
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_insert_self _ _)]
    · simp [hy z (Finset.mem_insert_self _ _)]
    intro i hi hne
    simp [hy i hi,hne]
  intro y hy hne hm
  obtain ⟨x,hx,h₀⟩ := mem_iUnion₂.mp (hcover hy)
  obtain ⟨j,hj⟩ := P.cover y
  have hp : 0 < sign P j y * (bundleSum T r).f j y := by
    unfold bundleSum
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_pos' (fun i hi => hr i (ht i hi) y hy j)
      ⟨x,Finset.mem_insert_of_mem hx,h₀ hy hne j⟩
  rw [hm _ hj,mul_zero] at hp
  exact lt_irrefl _ hp

variable {V E : Type*} [Finite E] {D : Drawing M V E} {e : E} {s : I}

/-- 标点附近给定一个两侧异号的局部定义函数，其余图上没有零点。 -/
theorem Gauge.prescribe (A : Gauge D e s)
    (hr : Geometric.Regular D) (hs : s ∈ Ioo (0:I) 1)
    {f : M → ℝ} (hf : ∀ᶠ y in 𝓝 (D.path e s), ContMDiffAt J L₁ ∞ f y)
    (hfz : f (D.path e s) = 0)
    (hsign : ∀ᶠ t in 𝓝 s, (t < s → f (D.path e t) < 0) ∧ (s < t → 0 < f (D.path e t))) :
    ∃ q : A.P.Signed, q.f A.a =ᶠ[𝓝 (D.path e s)] f ∧
      ∀ x ∈ support D, x ≠ D.path e s → x ∉ q.zeros := by
  refine signed_cover (support_compact D) (mem_iUnion.mpr ⟨e,mem_range_self s⟩)
    A.chart hf hfz ?_ A.away
  apply on_edges D
  intro i u hu
  obtain ⟨rfl,rfl⟩ := mark_unique D e s hr hs hu
  filter_upwards [A.near,hsign] with t ht hw he
  rw [sign,ht]
  rcases lt_or_gt_of_ne (show t ≠ u from fun h => he (h ▸ rfl)) with hl|hl
  · simpa [not_lt_of_ge hl.le] using hw.1 hl
  simpa [hl] using hw.2 hl

end BKP.EdgeDual
