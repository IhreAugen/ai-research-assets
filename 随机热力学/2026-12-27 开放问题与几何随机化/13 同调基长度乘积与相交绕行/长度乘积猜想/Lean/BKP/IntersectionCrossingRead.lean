module

public import BKP.IntersectionCrossing

/-!
# 法向横弧与原缝的实际模二交数

取任意避缝回路闭合。唯一可能的交点在合并参数的四分之一处，
两侧标记在这里恰好跳一次。用实际同调交数的行公式得到对角矩阵。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical


local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  {u : ℝ}

def quarter : I := ⟨1/4,by constructor <;> norm_num⟩

def stepRadius (u : ℝ) (t : I) := u * (1 - 4 * (t:ℝ))

theorem stepRadius_bound (hu : 0 < u) {t : I} (ht : (t:ℝ) ≤ 1/2) :
    |stepRadius u t| ≤ u := by
  rw [stepRadius,abs_mul,abs_of_pos hu]
  apply mul_le_of_le_one_right hu.le
  rw [abs_le]
  constructor <;> linarith [t.property.1]

lemma stepRadius_zero (hu : 0 < u) (t : I) : stepRadius u t = 0 ↔ t = quarter := by
  rw [stepRadius,mul_eq_zero,or_iff_right hu.ne']
  constructor
  · intro h
    apply Subtype.ext
    change (t:ℝ) = 1/4
    linarith
  rintro rfl
  norm_num [quarter]

variable (i : ↥A) (hi : (S.band i).sign = 1) (hu : u ∈ Ioo 0 S.width)
  (q : Path (S.rim (S.back i hi) (0,u)) (S.rim (S.front i) (0,u)))

lemma normalArc_initial {t : I} (ht : (t:ℝ) ≤ 1/2) :
    ((S.normalArc i hi hu).trans q) t = (S.band i).U (0,stepRadius u t) := by
  rw [Path.trans_apply,dite_eq_left ht,S.normalArc_apply]
  congr 2
  unfold crossCoord stepRadius
  dsimp
  ring

/-- 沿任意避缝路径闭合后与全部切缝的精确相遇时刻。 -/
theorem normalArc_hits (hq : Set.range q ⊆ Seam.space A) (j : ↥A) (t : I) :
    ((S.normalArc i hi hu).trans q) t ∈ Seam.carrier j.val ↔
      t = quarter ∧ i = j := by
  have havoid (x : M) (h : x ∈ Seam.space A) : x ∉ Seam.carrier j.val :=
    fun he => h (mem_iUnion₂.mpr ⟨j.val,j.property,he⟩)
  by_cases ht : (t:ℝ) ≤ 1/2
  · rw [S.normalArc_initial i hi hu q ht]
    have h₁ := (stepRadius_bound hu.1 ht).trans_lt hu.2
    constructor
    · intro hx
      have hr : stepRadius u t = 0 := by
        by_contra hn
        exact havoid _ (S.inside (i := i) (s := 0) h₁ hn) hx
      exact ⟨(stepRadius_zero hu.1 t).mp hr,
        S.unique ⟨(0,stepRadius u t),h₁,rfl⟩ (S.center j hx)⟩
    rintro ⟨h,rfl⟩
    rw [(stepRadius_zero hu.1 t).mpr h,(S.band i).center]
    exact run_mem _ _
  rw [Path.trans_apply,dite_eq_right ht]
  constructor
  · intro hx
    exact False.elim (havoid _ (hq (mem_range_self _)) hx)
  rintro ⟨rfl,_⟩
  exact False.elim (ht (by norm_num [quarter]))

/-- 此处只需要闭合路径的端点；它在其余位置是否避缝与局部横截无关。 -/
theorem normalArc_crosses {ι : Type*} (T : Sides (Seam.carrier i.val) ι) :
    T.Crosses ((S.normalArc i hi hu).trans q) quarter := by
  obtain ⟨k,hk⟩ := T.cover (run i.val.path 0)
  obtain ⟨a,ha⟩ := (S.band i).sign_at T 0 k hk
  have h₀ : stepRadius u quarter = 0 := (stepRadius_zero hu.1 _).mpr rfl
  have ht : Tendsto (stepRadius u) (𝓝 quarter) (𝓝 (0:ℝ)) := by
    rw [← h₀]
    exact (show Continuous (stepRadius u) by unfold stepRadius; fun_prop).continuousAt
  have hnear : ∀ᶠ t : I in 𝓝 quarter, (t:ℝ) < 1/2 :=
    continuous_subtypeVal.continuousAt.eventually (gt_mem_nhds (by norm_num [quarter] :
      (quarter:ℝ) < 1/2))
  have hin : incoming quarter = quarter := by
    exact ite_eq_right (show quarter ≠ 0 by
      intro he
      have hh := congrArg Subtype.val he
      norm_num [quarter] at hh)
  have hside : ∀ᶠ t in 𝓝 quarter, stepRadius u t ≠ 0 →
      ((S.normalArc i hi hu).trans q) t ∉ Seam.carrier i.val ∧
      T.side k (((S.normalArc i hi hu).trans q) t) = a + PlaneRays.sign (stepRadius u t) := by
    filter_upwards [hnear,ht.eventually ha] with t h h' hn
    rw [S.normalArc_initial i hi hu q h.le]
    exact ⟨(S.band i).avoid 0 _ hn ((stepRadius_bound hu.1 h.le).trans_lt
      (hu.2.trans (S.small i))),h' hn⟩
  refine ⟨k,?_,a+1,?_,?_⟩
  · rw [S.normalArc_initial i hi hu q hnear.self_of_nhds.le,h₀,(S.band i).center]
    exact hk
  · rw [hin]
    filter_upwards [hside] with t ht h
    have hp : 0 < stepRadius u t := by
      change (t:ℝ) < 1/4 at h
      exact mul_pos hu.1 (by linarith)
    simpa only [PlaneRays.sign_pos hp] using ht hp.ne'
  filter_upwards [hside] with t ht h
  have hn : stepRadius u t < 0 := by
    change 1/4 < (t:ℝ) at h
    exact mul_neg_of_pos_of_neg hu.1 (by linarith)
  rw [show a + 1 + 1 = a from (show ∀ b : F₂, b+1+1 = b by decide) a]
  simpa only [PlaneRays.sign_neg hn,add_zero] using ht hn.ne

variable [CompactSpace M] [Nonempty M]

/-- 任意避缝路径闭合的横弧只与指定缝配对为一。 -/
theorem normalArc_read (hq : Set.range q ⊆ Seam.space A) (j : ↥A) :
    surfaceForm M (loopClass F₂ ((S.normalArc i hi hu).trans q)) (Seam.cls j.val) =
      if i = j then 1 else 0 := by
  rw [surfaceForm_symmetric,surfaceForm_seam j.val (Seam.markers j.val)]
  split
  · next he =>
      subst j
      have h₁ : quarter < 1 := by change (1:ℝ)/4 < 1; norm_num
      rw [(Seam.markers i.val).parity_count _ {quarter} (by
        intro t
        rw [Finset.mem_singleton,S.normalArc_hits i hi hu q hq]
        exact ⟨fun h => ⟨h.symm ▸ h₁,h,rfl⟩,fun h => h.2.1⟩) (by
          intro t ht
          rw [Finset.mem_singleton] at ht
          exact ht.symm ▸ S.normalArc_crosses i hi hu q _)]
      simp
  next hn =>
    apply (Seam.markers j.val).disjoint_zero
    exact fun t h => hn ((S.normalArc_hits i hi hu q hq j t).mp h).2

/-- 供实际锚点重写使用。端点等式只改变路径类型，不改变参数及交数。 -/
theorem normalArc_cast_read {x y : M}
    (hx : x = S.rim (S.front i) (0,u)) (hy : y = S.rim (S.back i hi) (0,u))
    (r : Path y x) (hr : Set.range r ⊆ Seam.space A) (j : ↥A) :
    surfaceForm M (loopClass F₂ (((S.normalArc i hi hu).cast hx hy).trans r)) (Seam.cls j.val) =
      if i = j then 1 else 0 := by
  subst x y
  exact S.normalArc_read i hi hu r hr j

/-- 反向横穿的模二读数相同。 -/
theorem normalArc_reverse_read (r : Path (S.rim (S.front i) (0,u)) (S.rim (S.back i hi) (0,u)))
    (hr : Set.range r ⊆ Seam.space A) (j : ↥A) :
    surfaceForm M (loopClass F₂ ((S.normalArc i hi hu).symm.trans r)) (Seam.cls j.val) =
      if i = j then 1 else 0 := by
  have he : loopClass F₂ ((S.normalArc i hi hu).symm.trans r) =
      -loopClass F₂ ((S.normalArc i hi hu).trans r.symm) := by
    apply Subtype.ext
    change edge F₂ _ = -edge F₂ _
    rw [Singular.join,Singular.join,Singular.reverse,Singular.reverse]
    abel
  rw [he,map_neg,LinearMap.neg_apply,S.normalArc_read i hi hu r.symm
    (by rwa [Path.symm_range])]
  split <;> decide

/-- 所有位于内点中的闭路都与原来的每条缝配对为零。 -/
theorem safe_read {x : M} (r : Path x x) (hr : Set.range r ⊆ Seam.space A) (j : ↥A) :
    surfaceForm M (loopClass F₂ r) (Seam.cls j.val) = 0 := by
  rw [surfaceForm_symmetric,surfaceForm_seam j.val (Seam.markers j.val)]
  apply (Seam.markers j.val).disjoint_zero
  exact fun t h => hr (mem_range_self t) (mem_iUnion₂.mpr ⟨j.val,j.property,h⟩)

end BKP.Tube.System
