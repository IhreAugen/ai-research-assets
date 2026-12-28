module

public import BKP.PaperTreeRefinement

/-!
# 展开稿 §3 全部历史的平均费用及确定样本

逐点重数还给出一个加强。在删掉无终端的历史之前，共细分周长恰为先前
各层周长之和。由此可直接验证纸稿中随机周长的可积性。选择样本时只需
整层的可测上界，不把依赖于样本的树顶点集合当成固定索引集。
-/

@[expose] public noncomputable section

namespace BKP.PaperTree

open Set Filter MeasureTheory Manifold Bundle BKP.Tree BKP.Tree.Paired
open BKP.Coarea BKP.Coarea.Motion
open scoped Topology ENNReal Bundle ContDiff Classical

variable {m : ℕ} {M : Type*} {f : Fin m → M → ℝ}
  {σ : Equiv.Perm (Fin m)} {R t : ℝ} {j N : ℕ} {x : M}

section Incidence
variable [TopologicalSpace M]

/-- 固定处在第 l 层某个边界上的点。其余层的选择在点的一个邻域中不变。 -/
theorem unchanged (hc : ∀ i, Continuous (f i)) (hx : singleLevel f R t N x)
    (hj : j ≤ N) {l : Fin (j+1)} {k : Option (Fin m)}
    (hl : x ∈ frontier (cell f σ (t * radius R l.val) k)) :
    ∃ a : History m j, ∀ᶠ y in 𝓝 x, ∀ d, d ≠ l →
      y ∈ cell f σ (t * radius R d.val) (a d) := by
  obtain ⟨i,hi⟩ := exposed_of_frontier hc hl
  have hh (d : Fin (j+1)) :
      ∃ u, d ≠ l → x ∈ cell f σ (t * radius R d.val) u := by
    by_cases he : d = l
    · exact ⟨none,fun h ↦ (h he).elim⟩
    obtain ⟨u,hu⟩ := interior_label (f:=f) (σ:=σ) (R:=R) (t:=t) (x:=x) (j:=d)
      (fun q h ↦ he (Fin.ext (hx _ ((Nat.le_of_lt_succ d.isLt).trans hj) _
        ((Nat.le_of_lt_succ l.isLt).trans hj) q i h.1 hi.1).1))
    exact ⟨u,fun _ ↦ hu⟩
  choose a ha using hh
  refine ⟨a,eventually_all.mpr fun d ↦ ?_⟩
  by_cases hd : d = l
  · exact Eventually.of_forall fun _ h ↦ (h hd).elim
  exact ((cell_open hc _ _ _).eventually_mem (ha d hd)).mono fun _ h _ ↦ h

theorem count_ge (hc : ∀ i, Continuous (f i)) (hx : singleLevel f R t N x)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    (∑ l ∈ Finset.range (j+1), ∑ k,
      (frontier (cell f σ (t * radius R l) k)).indicator (fun _ ↦ (1:ℝ)) x) ≤
    ∑ h : History m j, (frontier (refined f σ R t h)).indicator (fun _ ↦ (1:ℝ)) x := by
  let H := Finset.univ.filter fun h : History m j ↦ x ∈ frontier (refined f σ R t h)
  let A (l : ℕ) := Finset.univ.filter fun k ↦ x ∈ frontier (cell f σ (t * radius R l) k)
  suffices ∑ l ∈ Finset.range (j+1), ((A l).card : ℝ) ≤ (H.card : ℝ) by
    simpa [H,A,Set.indicator] using this
  by_cases he : ∃ l : Fin (j+1), (A l.val).Nonempty
  swap
  · have hz : ∀ d ∈ Finset.range (j+1), A d = ∅ :=
      fun d hd ↦ Finset.not_nonempty_iff_eq_empty.mp
        (fun h ↦ he ⟨⟨d,Finset.mem_range.mp hd⟩,h⟩)
    rw [Finset.sum_eq_zero (fun d hd ↦ by rw [hz d hd]; simp)]
    exact Nat.cast_nonneg _
  obtain ⟨l,k,hk⟩ := he
  have hl : x ∈ frontier (cell f σ (t * radius R l.val) k) := (Finset.mem_filter.mp hk).2
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr l.isLt)]
  · obtain ⟨a,ha⟩ := unchanged hc hx hj hl
    let g : Option (Fin m) → History m j := fun u d ↦ if d = l then u else a d
    have hg (u) : g u l = u := ite_eq_left rfl
    have hcard : (A l.val).card ≤ H.card := by
      apply Finset.card_le_card_of_injOn g
      · intro u hu
        have hb : x ∈ frontier (cell f σ (t * radius R l.val) u) :=
          (Finset.mem_filter.mp hu).2
        rw [(cell_open hc _ _ _).frontier_eq] at hb
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [(refined_open hc).frontier_eq,Set.mem_sdiff,mem_closure_iff_frequently]
        refine ⟨?_,fun h ↦ hb.2 (by simpa only [hg] using h l)⟩
        apply ((mem_closure_iff_frequently.mp hb.1).and_eventually ha).mono
        intro y hy d
        by_cases hd : d = l
        · subst d
          rw [hg]
          exact hy.1
        · simpa [g,hd] using hy.2 d hd
      · intro u _ v _ huv
        exact (hg u).symm.trans ((congrFun huv l).trans (hg v))
    exact_mod_cast hcard
  · intro d hd hd'
    have hz : A d = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨u,hu⟩
      have hu' : x ∈ frontier (cell f σ (t * radius R d) u) :=
        (Finset.mem_filter.mp hu).2
      exact hd' (congrArg Fin.val (unique_scale (l:=⟨d,Finset.mem_range.mp hd⟩) hc hx hj hu' hl))
    simp [hz]

end Incidence

section Trial
variable [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {ν μ : Measure M}

/-- 在去掉无终端的历史前，纸稿的共细分不等式实际为等式。 -/
theorem refinedCost_eq (hc : ∀ i, Continuous (f i)) (hr : RegularLevel ν f R t N)
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    refinedCost ν f σ R t j = ∑ l ∈ Finset.range (j+1), fullCost ν f R l σ t := by
  let P (h : History m j) := (frontier (refined f σ R t h)).indicator (fun _ ↦ (1:ℝ))
  let Q (l : ℕ) (k) := (frontier (cell f σ (t * radius R l) k)).indicator (fun _ ↦ (1:ℝ))
  have hp (h) : Integrable (P h) ν := (integrable_indicator_iff
    isClosed_frontier.measurableSet).mpr (integrableOn_const (refined_finite hc hr hj σ h))
  have hq (l) (hl : l ∈ Finset.range (j+1)) (k) : Integrable (Q l k) ν :=
    (integrable_indicator_iff isClosed_frontier.measurableSet).mpr (integrableOn_const
      (cell_finite hc hr ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hj) σ k))
  have hs (l) (hl : l ∈ Finset.range (j+1)) :
      Integrable (fun x ↦ ∑ k, Q l k x) ν :=
    integrable_finsetSum _ (fun k _ ↦ hq l hl k)
  have hh : (fun x ↦ ∑ h, P h x) =ᵐ[ν]
      (fun x ↦ ∑ l ∈ Finset.range (j+1), ∑ k, Q l k x) :=
    hr.unique.mono fun _ hx ↦ le_antisymm (count_le hc hx hj σ) (count_ge hc hx hj σ)
  have hb := integral_congr_ae hh
  rw [integral_finsetSum _ (fun h _ ↦ hp h),integral_finsetSum _ hs] at hb
  calc
    _ = ∑ h, ∫ x, P h x ∂ν := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      unfold P
      rw [integral_indicator_const _ isClosed_frontier.measurableSet,smul_eq_mul,mul_one]
    _ = _ := hb
    _ = _ := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [integral_finsetSum _ (fun k _ ↦ hq l hl k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold Q
      rw [integral_indicator_const _ isClosed_frontier.measurableSet,smul_eq_mul,mul_one]

variable {D : AreaData μ m}

theorem full_integrable (hco : ScalarCoarea D ν R N)
    (hc : ∀ i, Continuous (D.f i))
    (hr : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f R t N ∧
      ∀ j ≤ N, TwoSides D.f (t * radius R j))
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    Integrable (fullCost ν D.f R j σ) shiftLaw :=
  (hco.raw_integrable hj σ).congr (hr.mono fun _ h ↦ (fullCost_eq hc h.1 hj (h.2 _ hj) σ).symm)

theorem refined_integrable (hco : ScalarCoarea D ν R N)
    (hc : ∀ i, Continuous (D.f i))
    (hr : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f R t N ∧
      ∀ j ≤ N, TwoSides D.f (t * radius R j))
    (hj : j ≤ N) (σ : Equiv.Perm (Fin m)) :
    Integrable (fun t ↦ refinedCost ν D.f σ R t j) shiftLaw :=
  (integrable_finsetSum (Finset.range (j+1)) (fun _ h ↦
    full_integrable hco hc hr ((Nat.le_of_lt_succ (Finset.mem_range.mp h)).trans hj) σ)).congr
      (hr.mono fun _ h ↦ (refinedCost_eq hc h.1 hj σ).symm)

/-- 对完整共细分计算期望。保留节点是它的子族，因此此可测上界足以选样本。 -/
theorem expectation (hco : ScalarCoarea D ν R N) (hR : 0 < R)
    (hc : ∀ i, Continuous (D.f i))
    (hr : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f R t N ∧
      ∀ j ≤ N, TwoSides D.f (t * radius R j)) :
    (∑ σ, ∫ t, ∑ j ∈ Finset.range (N+1),
      4 * radius R j * refinedCost ν D.f σ R t j ∂shiftLaw) / orderCount m ≤
      24 * H m * (∫ x, D.w x ∂μ) := by
  have hb := harmonic_cost hco hR hc hr
  have hle (σ) :
      (∫ t, ∑ j ∈ Finset.range (N+1),
        4 * radius R j * refinedCost ν D.f σ R t j ∂shiftLaw) ≤
      8 * (∫ t, ∑ j ∈ Finset.range (N+1), radius R j * fullCost ν D.f R j σ t ∂shiftLaw) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ (fun _ hj ↦
      (refined_integrable hco hc hr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) σ).const_mul _))
      ((integrable_finsetSum _ (fun _ hj ↦
        (full_integrable hco hc hr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) σ).const_mul _)).const_mul _)
      (hr.mono fun t ht ↦ ?_)
    apply refined_cost_le (B:=fun j ↦ fullCost ν D.f R j σ t) hR
    · exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    · exact fun _ hj ↦ refinedCost_le hc ht.1 (Nat.le_of_lt_succ hj) σ
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ ↦ hle σ)
  rw [← Finset.mul_sum] at hh
  exact (div_le_div_of_nonneg_right hh (orderCount_pos m).le).trans
    (by rw [mul_div_assoc]; linarith only [hb])

/-- 在任意满测度正则条件中选择一个确定的样本，同一上界同时控制
所有标签历史和实际保留下来的节点，先选样本再建树。 -/
theorem trial (hco : ScalarCoarea D ν R N) (hR : 0 < R)
    (hc : ∀ i, Continuous (D.f i))
    (hr : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f R t N ∧
      ∀ j ≤ N, TwoSides D.f (t * radius R j))
    (P : Equiv.Perm (Fin m) → ℝ → Prop) (hP : ∀ σ, ∀ᵐ t ∂shiftLaw, P σ t) :
    ∃ σ t, t ∈ Set.Icc (1:ℝ) 2 ∧ P σ t ∧
      (∑ j ∈ Finset.range (N+1), radius R j * fullCost ν D.f R j σ t) ≤
        3 * H m * (∫ x, D.w x ∂μ) ∧
      (∑ j ∈ Finset.range (N+1), 4 * radius R j * refinedCost ν D.f σ R t j) ≤
        24 * H m * (∫ x, D.w x ∂μ) ∧
      ∀ a, treeCost ν D.f σ R t a N 0 ≤ 24 * H m * (∫ x, D.w x ∂μ) := by
  obtain ⟨σ,t,ht,⟨hp,hreg⟩,hb⟩ := select_regular (fullCost ν D.f R)
    (fun σ t ↦ P σ t ∧ RegularLevel ν D.f R t N)
    (fun _ hj σ ↦ full_integrable hco hc hr (Nat.le_of_lt_succ hj) σ)
    (fun σ ↦ (hP σ).and (hr.mono fun _ h ↦ h.1)) (harmonic_cost hco hR hc hr)
  have h₁ := refined_cost_le (n:=N+1) (B:=fun j ↦ fullCost ν D.f R j σ t)
    (C:=refinedCost ν D.f σ R t) hR (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (fun _ hj ↦ refinedCost_le hc hreg (Nat.le_of_lt_succ hj) σ)
  have h₂ : (∑ j ∈ Finset.range (N+1), 4 * radius R j * refinedCost ν D.f σ R t j) ≤
      24 * H m * (∫ x, D.w x ∂μ) := by linarith only [h₁,hb]
  refine ⟨σ,t,ht,hp,hb,h₂,fun a ↦ le_trans ?_ h₂⟩
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (retained_le ..)
    (mul_nonneg (by norm_num) (radius_pos hR j).le)

end Trial

section Shift
variable [MetricSpace M] [CompactSpace M]
  {a : ℕ → Fin m → Fin m} {i : Fin m}

/-- 整面单元是一个要单独保留的端点。若扰动前为全空间，
则所有小扰动后的单元仍为全空间。 -/
theorem preserve_whole (hc : ∀ i, Continuous (f i))
    (hi : region f σ R t a j i 0 = univ) :
    ∀ᶠ δ in 𝓝 (0:ℝ), region f σ R t a j i δ = univ := by
  let S : Set (ℝ × M) := {p | p.2 ∈ region f σ R t a j i p.1}
  have ho : IsOpen S := by
    simp only [S,region,Set.mem_iInter,labelCell,Set.mem_ofPred_eq]
    simp only [Set.ofPred_forall,Set.ofPred_and]
    refine isOpen_biInter_finset fun l _ ↦ ?_
    refine (isOpen_lt (((hc _).comp continuous_snd).add
      (continuous_const.mul continuous_fst)) continuous_const).inter ?_
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_const.add (continuous_const.mul continuous_fst))
        ((hc _).comp continuous_snd)
  have hzero (x : M) : ((0:ℝ),x) ∈ S := by
    change x ∈ region f σ R t a j i 0
    rw [hi]
    exact mem_univ _
  filter_upwards [compact_stable ho.isClosed_compl isOpen_empty
    (fun x hx ↦ (hx (hzero x)).elim)] with δ hd
  exact Set.eq_univ_of_forall fun x ↦ by_contra fun h ↦ hd x h

variable [MeasurableSpace M] [ChartedSpace Plane M] {ν : Measure M}

/-- 将任意小的正误差加在原始费用上，强于仅要求最终费用不超过 26 HₘW。
有限多个整面单元、禁点隶属关系、所有几何条件同时保留。 -/
theorem small_margin (F : Finset M) {ε : ℝ} (hε : 0 < ε)
    (hf : FiniteFibres ν f) (hc : ∀ i, Continuous (f i))
    (h : PerimeterLimit ν f σ R t a N)
    (hgeo : ∀ᶠ δ in 𝓝 0, ∀ j ≤ N, ∀ i, Good (region f σ R t a j i δ)) :
    ∃ δ > 0, treeCost ν f σ R t a N δ < treeCost ν f σ R t a N 0 + ε ∧
      (∀ j i, ν (frontier (region f σ R t a j i δ)) ≠ ⊤) ∧
      (∀ j ∈ Finset.range (N+1), ∀ i : Fin m, ∀ x ∈ F,
        (x ∈ region f σ R t a j i δ ↔ x ∈ region f σ R t a j i 0)) ∧
      (∀ j ≤ N, ∀ i, Good (region f σ R t a j i δ)) ∧
      ∀ j ∈ Finset.range (N+1), ∀ i, region f σ R t a j i 0 = univ →
        region f σ R t a j i δ = univ := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      treeCost ν f σ R t a N δ < treeCost ν f σ R t a N 0 + ε :=
    (treeCost_limit h).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hw : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ j ∈ Finset.range (N+1), ∀ i,
      region f σ R t a j i 0 = univ → region f σ R t a j i δ = univ := by
    refine (eventually_all_finset _).mpr fun _ _ ↦ eventually_all.mpr fun _ ↦
      eventually_all.mpr fun he ↦ preserve_whole hc he
  have h' := hsmall.and ((preserve_forbidden (f:=f) (σ:=σ) (R:=R)
    (t:=t) (a:=a) F N).and ((hgeo.and hw).filter_mono nhdsWithin_le_nhds))
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h'
  have hn : volume (Ioo (0:ℝ) u) ≠ 0 := by
    rw [Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr hu).ne'
  obtain ⟨δ,hd,hfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (ae_restrict_of_ae (moved_frontier_finite hf hc σ R t a))
  exact ⟨δ,hd.1,(hsub hd).1,hfin,(hsub hd).2⟩

end Shift

section Construction

variable [MetricSpace M] [CompactSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] {ν μ : Measure M} {F : Finset M} {T : Terminals M m}
  {W : ℝ}

/-- 固定的树连同扰动前后的两份数值、整面单元以及各级拓扑。 -/
structure Ledger (Z : Construction T ν W F) : Prop where
  sample : (∑ j ∈ Finset.range (T.J+1),
    radius T.R j * fullCost ν T.f T.R j Z.σ Z.t) ≤ 3 * H m * W
  refined : (∑ j ∈ Finset.range (T.J+1),
    4 * radius T.R j * refinedCost ν T.f Z.σ T.R Z.t j) ≤ 24 * H m * W
  original : treeCost ν T.f Z.σ T.R Z.t Z.a T.J 0 ≤ 24 * H m * W
  increase : treeCost ν T.f Z.σ T.R Z.t Z.a T.J Z.δ <
    treeCost ν T.f Z.σ T.R Z.t Z.a T.J 0 + 2 * H m * W
  whole : ∀ j ∈ Finset.range (T.J+1), ∀ i, region T.f Z.σ T.R Z.t Z.a j i 0 = univ →
    region T.f Z.σ T.R Z.t Z.a j i Z.δ = univ
  regular : RegularLevel ν T.f T.R Z.t T.J
  limit : PerimeterLimit ν T.f Z.σ T.R Z.t Z.a T.J
  cells : ∀ j ≤ T.J, ∀ i, Good (cell T.f Z.σ (Z.t * radius T.R j) i)
  histories : ∀ j ≤ T.J, ∀ h : History m j, Good (PaperTree.refined T.f Z.σ T.R Z.t h)
  final_geometry : Nonempty (Geometry Z)

/-- 在同一个正则样本上依次执行选择、共细分、删除无终端节点以及内移。
所有层共用一个排列、一个参数和一个内移量。 -/
theorem choose_tree (T : Terminals M m) (D : AreaData μ m) (hm : 0 < m)
    (F : Finset M) (hf : D.f = T.f) (hc : ∀ i, Continuous (T.f i))
    (hw : 0 < ∫ x, D.w x ∂μ)
    (hco : ScalarCoarea D ν T.R T.J) (hfinite : FiniteFibres ν T.f)
    (hreg : ∀ᵐ t ∂shiftLaw, RegularLevel ν T.f T.R t T.J ∧
      (∀ j ≤ T.J, TwoSides T.f (t * radius T.R j)) ∧
      ∀ σ : Equiv.Perm (Fin m),
        (∀ j ≤ T.J, ∀ i, Good (cell T.f σ (t * radius T.R j) i)) ∧
        (∀ j ≤ T.J, ∀ h : History m j, Good (refined T.f σ T.R t h)) ∧
        ∀ a, T.Labels σ t a → PerimeterLimit ν T.f σ T.R t a T.J ∧
          ∀ᶠ δ in 𝓝 0, ∀ j ≤ T.J, ∀ i, Good (region T.f σ T.R t a j i δ)) :
    ∃ Z : Construction T ν (∫ x, D.w x ∂μ) F, Ledger Z := by
  let P (σ : Equiv.Perm (Fin m)) (t : ℝ) :=
    T.Avoids t ∧ RegularLevel ν T.f T.R t T.J ∧
      (∀ j ≤ T.J, ∀ i, Good (cell T.f σ (t * radius T.R j) i)) ∧
      (∀ j ≤ T.J, ∀ h : History m j, Good (refined T.f σ T.R t h)) ∧
      ∀ a, T.Labels σ t a → PerimeterLimit ν T.f σ T.R t a T.J ∧
        ∀ᶠ δ in 𝓝 0, ∀ j ≤ T.J, ∀ i, Good (region T.f σ T.R t a j i δ)
  have hP : ∀ σ, ∀ᵐ t ∂shiftLaw, P σ t :=
    fun σ ↦ T.avoids_ae.and (hreg.mono fun _ ht ↦ ⟨ht.1,ht.2.2 σ⟩)
  have hh : ∀ᵐ t ∂shiftLaw, RegularLevel ν D.f T.R t T.J ∧
      ∀ j ≤ T.J, TwoSides D.f (t * radius T.R j) := by
    rw [hf]
    exact hreg.mono fun _ ht ↦ ⟨ht.1,ht.2.1⟩
  have hc' : ∀ i, Continuous (D.f i) := by rwa [hf]
  obtain ⟨σ,t,ht,⟨havo,hr,hcells,hhis,hlim⟩,hcost,hcost',hall⟩ :=
    trial hco T.positive hc' hh P hP
  rw [hf] at hcost hcost' hall
  obtain ⟨a,ha⟩ := T.labels_exist σ ht havo
  have he := mul_pos (mul_pos (two_pos : (0:ℝ) < 2) (H_pos hm)) hw
  obtain ⟨δ,hδ,hb,hfin,keep,geo,whole⟩ := small_margin (F ∪ Finset.univ.image T.p)
    he hfinite hc (hlim a ha).1 (hlim a ha).2
  let Z : Construction T ν (∫ x, D.w x ∂μ) F :=
    ⟨σ,t,a,δ,ht,ha,hδ,hc,keep,hfin,by linarith only [hall a,hb]⟩
  exact ⟨Z,hcost,hcost',hall a,hb,whole,hr,(hlim a ha).1,hcells,hhis,geometry_of_good Z geo⟩

end Construction

end BKP.PaperTree
