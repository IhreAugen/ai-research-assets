module

public import BKP.CoareaMotionGeometry

/-!
# 展开稿 §3 全体原始单元的精确界面计数

原有树证明直接使用暴露界面的积分，所以可以跳过不含终端的单元。
现在补上含星号单元在内的整层等式，包含没有后继标签的情形。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Set Filter MeasureTheory Manifold Bundle BKP.Tree BKP.Coarea BKP.Coarea.Motion
open scoped Topology ENNReal Bundle ContDiff Classical

variable {m : ℕ} {M : Type*} {f : Fin m → M → ℝ}
  {σ : Equiv.Perm (Fin m)} {u R t : ℝ} {j N : ℕ} {x : M} {i : Fin m}

/-- none 是在当前尺度未被任何球覆盖的星号单元。 -/
def cell (f : Fin m → M → ℝ) (σ : Equiv.Perm (Fin m)) (u : ℝ) :
    Option (Fin m) → Set M
  | some i => labelCell f σ u 0 i
  | none => {x | ∀ i, u < f i x}

theorem in_label :
    x ∈ cell f σ u (some i) ↔ f i x < u ∧ ∀ k, σ k < σ i → u < f k x := by
  simp [cell,labelCell]

theorem unique {i k : Option (Fin m)} (h : x ∈ cell f σ u i) (h' : x ∈ cell f σ u k) :
    i = k := by
  cases i <;> cases k
  · rfl
  · exact False.elim ((h _).not_ge (in_label.mp h').1.le)
  · exact False.elim ((h' _).not_ge (in_label.mp h).1.le)
  · exact congrArg some (label_unique le_rfl h h')

/-- 甚至在多条水平集经过某点时，只要无暴露界面，仍有唯一严格胜者。 -/
theorem interior_label (h : ∀ k, x ∉ exposed f σ R t j k) :
    ∃ k, x ∈ cell f σ (t * radius R j) k := by
  let a := t * radius R j
  let S := Finset.univ.filter fun k ↦ f k x ≤ a
  rcases S.eq_empty_or_nonempty with he | hn
  · refine ⟨none,fun k ↦ lt_of_not_ge ?_⟩
    intro h
    exact Finset.notMem_empty k (he ▸ (show k ∈ S from Finset.mem_filter.mpr
      ⟨Finset.mem_univ k,h⟩))
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image σ hn
  refine ⟨some k,in_label.mpr ⟨?_,?_⟩⟩
  · refine lt_of_le_of_ne (Finset.mem_filter.mp hk).2 ?_
    intro he
    refine h k ⟨he,(first_rivals_iff ..).mpr ?_⟩
    intro l hl
    have hh := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hl.trans_eq he).le⟩)
    exact lt_of_le_of_ne hh (fun e ↦ hl.ne (by rw [σ.injective e]))
  · intro l hl
    exact lt_of_not_ge (fun h ↦ hl.not_ge (hmin l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))

section Local

variable [TopologicalSpace M]

theorem cell_open (hc : ∀ k, Continuous (f k)) (σ : Equiv.Perm (Fin m)) (u : ℝ)
    (k : Option (Fin m)) : IsOpen (cell f σ u k) := by
  cases k with
  | some k => exact labelCell_open hc
  | none =>
    simp only [cell,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hc i)

/-- 只有严格碰到暴露弧的点才会落在某个边界上。 -/
theorem exposed_of_frontier (hc : ∀ k, Continuous (f k)) {k : Option (Fin m)}
    (hx : x ∈ frontier (cell f σ (t * radius R j) k)) :
    ∃ i, x ∈ exposed f σ R t j i := by
  by_contra! hn
  obtain ⟨r,hr⟩ := interior_label hn
  rw [(cell_open hc _ _ _).frontier_eq] at hx
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx.1 _ (cell_open hc _ _ _) hr
  exact hx.2 (unique hy hy' ▸ hr)

/-- 在 q 的水平集右侧，记住第一个严格成功的后继，或者星号。
只有 q 的符号可能变化。 -/
theorem right_label (hc : ∀ k, Continuous (f k))
    (hq : f i x = u) (hone : ∀ k, f k x = u → k = i) :
    ∃ k : Option (Fin m), k ≠ some i ∧ ∀ᶠ y in 𝓝 x, u < f i y → y ∈ cell f σ u k := by
  let S := Finset.univ.filter fun k ↦ f k x < u
  have ht : ∀ᶠ y in 𝓝 x, ∀ k, u < f k x → u < f k y := by
    apply eventually_all.mpr
    intro k
    by_cases hk : u < f k x
    · exact ((hc k).continuousAt.eventually (lt_mem_nhds hk)).mono fun _ hy _ ↦ hy
    · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  rcases S.eq_empty_or_nonempty with he|hn
  · refine ⟨none,by simp,?_⟩
    filter_upwards [ht] with y hy hqi k
    by_cases hk : k = i
    · rwa [hk]
    refine hy k (lt_of_le_of_ne (le_of_not_gt ?_) (fun h ↦ hk (hone k h.symm)))
    intro hl
    exact Finset.notMem_empty k (he ▸ (show k ∈ S from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image σ hn
  have hk' : f k x < u := (Finset.mem_filter.mp hk).2
  refine ⟨some k,fun he ↦ hk'.ne (by rw [Option.some.inj he,hq]),?_⟩
  filter_upwards [ht,(hc k).continuousAt.eventually (gt_mem_nhds hk')] with y hy hy' hqi
  refine in_label.mpr ⟨hy',?_⟩
  intro r hr
  by_cases he : r = i
  · rwa [he]
  refine hy r (lt_of_le_of_ne (le_of_not_gt ?_) (fun h ↦ he (hone r h.symm)))
  exact fun hr' ↦ hr.not_ge (hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr'⟩))

/-- 只有当前标签能在左侧取胜。恰好等于阈值时无严格胜者。 -/
theorem exposed_local (hc : ∀ k, Continuous (f k))
    (hq : x ∈ exposed f σ R t j i)
    (hone : ∀ k, f k x = t * radius R j → k = i) :
    let a := t * radius R j
    ∃ r : Option (Fin m), r ≠ some i ∧ ∀ᶠ y in 𝓝 x, ∀ k,
      y ∈ cell f σ a k ↔ (f i y < a ∧ k = some i) ∨ (a < f i y ∧ k = r) := by
  intro a
  obtain ⟨r,hr,hr'⟩ := right_label (σ:=σ) hc hq.1 hone
  have hp : ∀ᶠ y in 𝓝 x, ∀ k, σ k < σ i → a < f k y := by
    apply eventually_all.mpr
    intro k
    by_cases hk : σ k < σ i
    · have h₀ : a < f k x := by
        refine lt_of_le_of_ne (le_of_not_gt ?_) (fun h ↦ hk.ne (congrArg σ (hone k h.symm)))
        intro h
        exact hk.not_gt ((first_rivals_iff ..).mp hq.2 k (h.trans_eq hq.1.symm))
      exact ((hc k).continuousAt.eventually (lt_mem_nhds h₀)).mono fun _ hy _ ↦ hy
    · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  refine ⟨r,hr,?_⟩
  filter_upwards [hp,hr'] with y hy hright k
  have hleft : f i y < a → y ∈ cell f σ a (some i) := fun h ↦ in_label.mpr ⟨h,hy⟩
  constructor
  · intro h
    rcases lt_trichotomy (f i y) a with h'|h'|h'
    · exact Or.inl ⟨h',unique h (hleft h')⟩
    · exfalso
      cases k with
      | none => exact (h i).ne h'.symm
      | some k =>
        obtain ⟨hl,hg⟩ := in_label.mp h
        rcases lt_trichotomy (σ k) (σ i) with hk|hk|hk
        · exact hl.not_gt (hy k hk)
        · exact hl.ne (by rw [σ.injective hk,h'])
        · exact (hg i hk).ne h'.symm
    · exact Or.inr ⟨h',unique h (hright h')⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact hleft h
    · exact hright h

end Local

section Count

variable [TopologicalSpace M]

/-- 每个水平点的任意邻域都同时遇到严格次水平集、严格超水平集。 -/
def TwoSides (f : Fin m → M → ℝ) (u : ℝ) : Prop :=
  ∀ i x, f i x = u → x ∈ closure {y | f i y < u} ∧ x ∈ closure {y | u < f i y}

theorem two_frontiers (hc : ∀ i, Continuous (f i))
    (hs : TwoSides f (t * radius R j)) (hq : x ∈ exposed f σ R t j i)
    (hone : ∀ k, f k x = t * radius R j → k = i) :
    ∃ r : Option (Fin m), r ≠ some i ∧ ∀ k,
      x ∈ frontier (cell f σ (t * radius R j) k) ↔ k = some i ∨ k = r := by
  obtain ⟨r,hr,ha⟩ := exposed_local hc hq hone
  obtain ⟨hl,hu⟩ := hs i x hq.1
  refine ⟨r,hr,fun k ↦ ?_⟩
  rw [(cell_open hc _ _ _).frontier_eq,Set.mem_sdiff]
  have hn : x ∉ cell f σ (t * radius R j) k := by
    rw [ha.self_of_nhds,hq.1]
    simp
  rw [and_iff_left hn,mem_closure_iff_frequently]
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := (h.and_eventually ha).exists
    exact ((hy' k).mp hy).imp And.right And.right
  · rintro (rfl|rfl)
    · exact ((mem_closure_iff_frequently.mp hl).and_eventually ha).mono fun y hy ↦
        (hy.2 _).mpr (.inl ⟨hy.1,rfl⟩)
    · exact ((mem_closure_iff_frequently.mp hu).and_eventually ha).mono fun y hy ↦
        (hy.2 _).mpr (.inr ⟨hy.1,rfl⟩)

/-- 整层恰好按每条暴露弧两次计数。只排除同层的水平集交点。 -/
theorem pointwise_count (hc : ∀ i, Continuous (f i))
    (hs : TwoSides f (t * radius R j))
    (hone : ∀ i k, f i x = t * radius R j → f k x = t * radius R j → i = k)
    (σ : Equiv.Perm (Fin m)) :
    (∑ k, (frontier (cell f σ (t * radius R j) k)).indicator (fun _ ↦ (1:ℝ)) x) =
    ∑ i, (exposed f σ R t j i).indicator (fun _ ↦ (2:ℝ)) x := by
  by_cases he : ∃ i, x ∈ exposed f σ R t j i
  · obtain ⟨i,hi⟩ := he
    obtain ⟨r,hr,hc'⟩ := two_frontiers hc hs hi (fun k h ↦ hone _ _ h hi.1)
    rw [Finset.sum_eq_single (s:=Finset.univ) (f:=fun q : Fin m ↦
      (exposed f σ R t j q).indicator (fun _ ↦ (2:ℝ)) x) i]
    · have hh (k : Option (Fin m)) :
          (frontier (cell f σ (t * radius R j) k)).indicator (fun _ ↦ (1:ℝ)) x =
            (if k = some i then 1 else 0) + (if k = r then 1 else 0) := by
        by_cases h : k = some i
        · subst k
          simp [Set.indicator,hc',hr.symm]
        simp [Set.indicator,hc',h]
      simp_rw [hh]
      rw [Finset.sum_add_distrib,Set.indicator_of_mem hi]
      norm_num
    · intro k _ h
      exact Set.indicator_of_notMem (fun hk : x ∈ exposed f σ R t j k ↦ h (hone k i hk.1 hi.1)) _
    · simp
  · push Not at he
    have hnone (k) : x ∉ frontier (cell f σ (t * radius R j) k) := by
      intro h
      obtain ⟨i,hi⟩ := exposed_of_frontier hc h
      exact he i hi
    simp [Set.indicator,he,hnone]

end Count

section Integrals

variable [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {ν : Measure M}

/-- 未作共细分的所有单元周长之和，星号单元也计入。 -/
def fullCost (ν : Measure M) (f : Fin m → M → ℝ) (R : ℝ) (j : ℕ)
    (σ : Equiv.Perm (Fin m)) (t : ℝ) : ℝ :=
  ∑ k, ν.real (frontier (cell f σ (t * radius R j) k))

/-- 与树证明中直接积分的同一个 raw 完全相等。 -/
theorem fullCost_eq (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hj : j ≤ N) (hs : TwoSides f (t * radius R j)) (σ : Equiv.Perm (Fin m)) :
    fullCost ν f R j σ t = ScalarCoarea.raw ν f R j σ t := by
  let P (k) := (frontier (cell f σ (t * radius R j) k)).indicator (fun _ ↦ (1:ℝ))
  let A (i) := (exposed f σ R t j i).indicator (fun _ ↦ (2:ℝ))
  have he : (fun x ↦ ∑ k, P k x) =ᵐ[ν] (fun x ↦ ∑ i, A i x) :=
    hr.unique.mono fun _ h ↦ pointwise_count hc hs
      (fun i k hi hk ↦ (h j hj j hj i k hi hk).2) σ
  have hmeas := exposed_measurable (fun i ↦ (hc i).measurable) σ R t j
  have hi (i) : Integrable (A i) ν := by
    refine (integrable_indicator_iff (hmeas i)).mpr (integrableOn_const ?_)
    exact ne_top_of_le_ne_top (hr.finite j hj i) (measure_mono fun _ h ↦ h.1)
  have hp (k) : Integrable (P k) ν := by
    apply (integrable_finsetSum _ (fun i _ ↦ hi i)).mono_nonneg
      (measurable_const.indicator isClosed_frontier.measurableSet).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [Set.indicator]; split <;> norm_num)
    filter_upwards [he] with x hx
    rw [← hx]
    exact Finset.single_le_sum (f:=fun i ↦ P i x)
      (fun _ _ ↦ by simp [P,Set.indicator]; split <;> norm_num) (Finset.mem_univ k)
  have h := integral_congr_ae he
  rw [integral_finsetSum _ (fun i _ ↦ hp i),integral_finsetSum _ (fun i _ ↦ hi i)] at h
  calc
    _ = ∑ k, ∫ x, P k x ∂ν := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold P
      rw [integral_indicator_const _ isClosed_frontier.measurableSet,smul_eq_mul,mul_one]
    _ = _ := h
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold A layer
      rw [integral_indicator_const _ (hmeas i),smul_eq_mul,mul_comm]

end Integrals

section Geometry

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  {c : ℝ} {s : Fin m → ℝ} {F : Finset M}

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- 光滑且避开临界值的门槛满足双侧出现条件。 -/
theorem level_two_sides (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hp : InPosition F f R c s t) (j : ℕ) :
    TwoSides (moved f c s) (t * radius R j) := by
  intro q x hx
  have hn : slope (f q) x ≠ 0 := fun he ↦ (hp.single q j x hx).1
    ((mfderiv J L₁ (f q) x).opNorm_zero_iff.mp he)
  obtain ⟨C,hx',hsm,ha⟩ := smooth_adapted (hf q) hn
  have he (y) (hy : y ∈ C.e.target) : f q y = (C.e.symm y).1 := by
    have h := ha _ (C.e.map_target hy)
    rwa [C.e.right_inv hy] at h
  let u := t * radius R j - c * s q
  have hv : (C.e.symm x).1 = u := (he x hx').symm.trans (eq_sub_iff_add_eq.mpr hx)
  have h₁ : Side {y | moved f c s q y < t * radius R j} x := by
    refine ⟨C,True,u,hx',hsm,by simp [signShift,hv],?_⟩
    filter_upwards [C.e.open_target.mem_nhds hx'] with y hy
    simp [moved,he y hy,signShift,u,lt_sub_iff_add_lt]
  have h₂ : Side {y | t * radius R j < moved f c s q y} x := by
    refine ⟨C,False,u,hx',hsm,by simp [signShift,hv],?_⟩
    filter_upwards [C.e.open_target.mem_nhds hx'] with y hy
    simp [moved,he y hy,signShift,u,sub_lt_iff_lt_add]
  obtain ⟨U⟩ := h₁.half
  obtain ⟨V⟩ := h₂.half
  exact ⟨U.in_closure U.mem U.zero.ge,V.in_closure V.mem V.zero.ge⟩

variable [MeasurableSpace M] [BorelSpace M] {ν : Measure M}

/-- 同一组平移函数的各层均可把暴露弧总价换成纸稿中的整层周长。 -/
theorem fullCost_moved (hf : ∀ i, ContMDiff J L₁ ∞ (f i))
    (hp : InPosition F f R c s t) (hr : RegularLevel ν (moved f c s) R t N)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    fullCost ν (moved f c s) R j σ t = ScalarCoarea.raw ν (moved f c s) R j σ t :=
  fullCost_eq (fun i ↦ (hf i).continuous.add continuous_const) hr hj
    (level_two_sides hf hp j) σ

end Geometry

section Averages

variable [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {ν μ : Measure M}

/-- 在 t 固定时先平均排列。右边保留带权弧长测度 ν，
完全对应纸稿中的 2∑ᵢ ∫_{fᵢ=tR} (w/rᵢ) ds。 -/
theorem conditional_mean (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hj : j ≤ N) (hs : TwoSides f (t * radius R j)) :
    (∑ σ, fullCost ν f R j σ t) / orderCount m =
    ∑ i, ∫ x in {x | f i x = t * radius R j},
      2 / ((rivals (fun k ↦ f k x) i).card : ℝ) ∂ν := by
  simp_rw [fullCost_eq hc hr hj hs, ScalarCoarea.raw]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let A (σ : Equiv.Perm (Fin m)) := (exposed f σ R t j i).indicator (fun _ ↦ (2:ℝ))
  have hm (σ) := exposed_measurable (fun q ↦ (hc q).measurable) σ R t j i
  have hi (σ) : Integrable (A σ) ν := by
    refine (integrable_indicator_iff (hm σ)).mpr (integrableOn_const ?_)
    exact ne_top_of_le_ne_top (hr.finite j hj i) (measure_mono fun _ h ↦ h.1)
  have he (σ) : layer ν f R j σ i t = ∫ x, A σ x ∂ν := by
    unfold A layer
    rw [integral_indicator_const _ (hm σ),smul_eq_mul,mul_comm]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun σ _ ↦ hi σ), ← integral_div,
    ← integral_indicator (measurableSet_eq_fun (hc i).measurable measurable_const)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f i x = t * radius R j
  · simpa [A,Set.indicator,exposed,firstPay,hx] using
      mean_firstPay (mem_rivals (fun k ↦ f k x) i) (2:ℝ)
  · simp [A,Set.indicator,exposed,hx]

variable {D : AreaData μ m}

/-- 单个尺度先用共面积再平均排列，得到同一个面积积分。
这里 [R,2R) 的左、右端点选择与跨尺度求和完全一致。 -/
theorem area_mean (hco : ScalarCoarea D ν R N) (hj : j ≤ N)
    (hc : ∀ i, Continuous (D.f i))
    (hr : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f R t N ∧
      TwoSides D.f (t * radius R j)) :
    radius R j * ((∑ σ, ∫ t, fullCost ν D.f R j σ t ∂shiftLaw) / orderCount m) =
      ∑ i, ∫ x, (if inBand R j (D.f i x) then
        2 * D.w x * D.g i x / ((rivals (fun k ↦ D.f k x) i).card : ℝ) else 0) ∂μ := by
  have he (σ) : radius R j * (∫ t, fullCost ν D.f R j σ t ∂shiftLaw) =
      ∑ i, ∫ x, D.density R j σ i x ∂μ := by
    rw [integral_congr_ae (show fullCost ν D.f R j σ =ᵐ[shiftLaw]
      ScalarCoarea.raw ν D.f R j σ from hr.mono fun _ h ↦ fullCost_eq hc h.1 hj h.2 σ)]
    unfold ScalarCoarea.raw
    rw [integral_finsetSum _ (fun i _ ↦ hco.layer_integrable hj σ i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hco.weighted_layer hj σ i
  rw [← mul_div_assoc,Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_finsetSum _ (fun σ _ ↦ D.density_integrable R j σ i), ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ fee_mean ..)

/-- 与纸稿的完整单元随机试验相同的谐和数估计，没有出现 J+1。 -/
theorem harmonic_cost (hco : ScalarCoarea D ν R N) (hR : 0 < R)
    (hc : ∀ i, Continuous (D.f i))
    (hr : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f R t N ∧
      ∀ j ≤ N, TwoSides D.f (t * radius R j)) :
    (∑ σ, ∫ t, ∑ j ∈ Finset.range (N+1), radius R j * fullCost ν D.f R j σ t ∂shiftLaw)
      / orderCount m ≤ 3 * H m * (∫ x, D.w x ∂μ) := by
  apply le_trans _ (hco.raw_le hR)
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply integral_congr_ae
  filter_upwards [hr] with t ht
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [fullCost_eq hc ht.1 h (ht.2 j h)]

end Averages

section Borel

variable [MeasurableSpace M]

/-- 排名函数可测，在并列点仍按严格较小者的数目定义。 -/
theorem measurable_rank (hf : ∀ i, Measurable (f i)) (i : Fin m) :
    Measurable (fun x ↦ (rivals (fun k ↦ f k x) i).card) := by
  have he (x) : (rivals (fun k ↦ f k x) i).card =
      (∑ k, {y | f k y < f i y}.indicator (fun _ ↦ (1:ℕ)) x) + 1 := by
    simp [card_rivals,closer,Set.indicator]
  simp_rw [he]
  exact (Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator
    (measurableSet_lt (hf k) (hf i))).add_const _

variable [MetricSpace M] [BorelSpace M] [CompactSpace M] [ChartedSpace Plane M]
local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [SecondCountableTopology M] {g : M → ℝ}

def critical (g : M → ℝ) : Set ℝ := g '' {x | slope g x = 0}

/-- 正文把临界值处的内积分赋零。该版本是实际 Borel 可测函数；
所有积分允许无穷，不需要事先有界。 -/
theorem coarea_zero (hg : ContMDiff J L₁ ∞ g) {h : M → ℝ≥0∞} (hh : Measurable h) :
    let I := (critical g)ᶜ.indicator (fun a ↦ ∫⁻ x in level g a, h x ∂μH[1])
    Measurable I ∧ (∫⁻ a : ℝ, I a) = ∫⁻ x, h x * ENNReal.ofReal (slope g x) ∂areaMeasure M := by
  intro I
  have A := Atlas.smooth hg
  have hc : MeasurableSet (critical g) := by
    have hs : IsClosed {x | slope g x = 0} := by
      rw [← isOpen_compl_iff]
      exact open_regular (hg.of_le (by simp))
    exact (hs.isCompact.image hg.continuous).measurableSet
  have he : I = (critical g)ᶜ.indicator (fun a ↦
      ∫⁻ x in regular (slope g) ∩ level g a, h x ∂μH[1]) := by
    funext a
    by_cases ha : a ∈ (critical g)ᶜ
    · have he' : regular (slope g) ∩ level g a = level g a :=
        inter_eq_self_of_subset_right (fun x hx hz ↦ ha ⟨x,hz,hx⟩)
      simp [I,ha,he']
    · simp [I,ha]
  have hae : ∀ᵐ a : ℝ, a ∈ (critical g)ᶜ := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h ↦ not_not.mp h) A.sard
  refine ⟨he.symm ▸ (A.regular_lintegral hh).1.indicator hc.compl,?_⟩
  exact (lintegral_congr_ae (hae.mono fun _ ha ↦ Set.indicator_of_mem ha
    (fun a ↦ ∫⁻ x in level g a, h x ∂μH[1]))).trans (A.coarea hh).2

omit [CompactSpace M] in
/-- 每个端点的面积侧加权梯度积分都是零，即使该纤维含有正面积平坦部分。 -/
theorem endpoint_zero (hg : ContMDiff J L₁ ∞ g) {h : M → ℝ≥0∞} (hh : Measurable h) (a : ℝ) :
    (∫⁻ x in level g a, h x * ENNReal.ofReal (slope g x) ∂areaMeasure M) = 0 := by
  have A := Atlas.smooth hg
  have hm := measurable_level A.f_meas a
  have he := (A.coarea (hh.indicator hm)).2
  rw [← lintegral_indicator hm]
  have eq : (level g a).indicator (fun x ↦ h x * ENNReal.ofReal (slope g x)) =
      fun x ↦ (level g a).indicator h x * ENNReal.ofReal (slope g x) := by
    funext x
    by_cases hx : x ∈ level g a <;> simp [hx]
  rw [eq,← he,← lintegral_zero_fun (μ:=volume) (α:=ℝ)]
  apply lintegral_congr_ae
  have hae : ∀ᵐ b : ℝ, b ≠ a := by rw [ae_iff]; simp
  filter_upwards [hae] with b hb
  rw [lintegral_indicator hm, Measure.restrict_restrict hm]
  have hdis : level g a ∩ level g b = ∅ := by
    exact eq_empty_of_forall_notMem fun _ h ↦ hb ((show _ = b from h.2).symm.trans h.1)
  simp [hdis]

end Borel

section Distances

variable [PseudoMetricSpace M] (T : Terminals M m)

/-- 从终端点推广到整个曲面的覆盖陈述。这里的全局粗尺度不等式
由 finite_scales 给出，比 Terminals.coarse 只比较各终端更强。 -/
theorem coarsest (hall : ∀ x y : M, 2 * dist x y < T.R) (ht : 1 ≤ t)
    (x : M) (i : Fin m) : T.f i x < t * radius T.R 0 := by
  have h := radius_antitone T.positive (Nat.zero_le T.J)
  rw [radius_zero] at h ⊢
  linarith [T.upper i x,hall (T.p i) x,mul_le_mul_of_nonneg_right ht T.positive.le,T.positive]

theorem in_ball (ht : t ≤ 2) (hx : x ∈ cell T.f σ (t * radius T.R j) (some i)) :
    x ∈ Metric.ball (T.p i) (2 * radius T.R j) := by
  rw [Metric.mem_ball,dist_comm]
  exact ((T.lower i x).trans (in_label.mp hx).1).trans_le
    (mul_le_mul_of_nonneg_right ht (radius_pos T.positive j).le)

theorem cell_diameter {y : M} (ht : t ≤ 2)
    (hx : x ∈ cell T.f σ (t * radius T.R j) (some i))
    (hy : y ∈ cell T.f σ (t * radius T.R j) (some i)) :
    dist x y < 4 * radius T.R j := by
  have hx' := Metric.mem_ball.mp (in_ball T ht hx)
  have hy' := Metric.mem_ball.mp (in_ball T ht hy)
  rw [dist_comm y] at hy'
  linarith [dist_triangle x (T.p i) y]

end Distances

end BKP.PaperTree
