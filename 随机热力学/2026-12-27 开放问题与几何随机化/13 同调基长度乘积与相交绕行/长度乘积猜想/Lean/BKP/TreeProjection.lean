module

public import BKP.TreeBoundary
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# 投影边界的长度预算

每个源边界圆只要求除末端外单射。投影可以重合、回折、压缩。
先以局部伸缩常数和带权一维 Hausdorff 测度比较各小片，再以原参数
区间的互不相交分割叠加，故所得上界控制按投影参数计重的路径长度。
-/

@[expose] public noncomputable section

open MeasureTheory unitInterval Filter
open scoped Classical ENNReal NNReal Topology

namespace BKP.Tree.Paired.Boundary

variable {X S : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- 权重按实非负扩展值给出。 -/
def weighted (w : X → ℝ≥0∞) : Measure X := (μH[1]).withDensity w

/-- 原稿的局部度量比较所需的定量形式。对任意放宽因子 c>1，
在一个邻域中取统一伸缩常数 K，使其不超过该邻域内任一点权重的 c 倍。 -/
def ControlAt (ρ : X → S) (w : X → ℝ≥0∞) (x : X) : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (V : Set X) (K : ℝ≥0), IsOpen V ∧ x ∈ V ∧
    LipschitzOnWith K ρ V ∧ ∀ y ∈ V, (K : ℝ≥0∞) ≤ ENNReal.ofReal c * w y

section Chart
variable {w : X → ℝ≥0∞} {ρ : X → S} {c : ℝ}

/-- 在一张局部比较有效的图中测量投影像。 -/
theorem local_image {V s : Set X} {K : ℝ≥0}
    (hw : Measurable w) (hs : MeasurableSet s) (hsub : s ⊆ V)
    (hl : LipschitzOnWith K ρ V)
    (hk : ∀ y ∈ V, (K : ℝ≥0∞) ≤ ENNReal.ofReal c * w y) :
    μH[1] (ρ '' s) ≤ ENNReal.ofReal c * weighted w s := by
  have him : μH[1] (ρ '' s) ≤ (K : ℝ≥0∞) * μH[1] s := by
    simpa using (hl.mono hsub).hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1)
  apply him.trans
  rw [weighted, withDensity_apply w hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setLIntegral_const]
  exact setLIntegral_mono (measurable_const.mul hw) (fun y hy ↦ hk y (hsub hy))

/-- 有限开覆盖依次剥离交集，避免在重叠处对同一块源弧收费两次。 -/
theorem cover_image {ι : Type*} (V : ι → Set X) (K : ι → ℝ≥0)
    (hw : Measurable w) (ho : ∀ i, IsOpen (V i))
    (hl : ∀ i, LipschitzOnWith (K i) ρ (V i))
    (hk : ∀ i y, y ∈ V i → (K i : ℝ≥0∞) ≤ ENNReal.ofReal c * w y)
    (t : Finset ι) {s : Set X} (hs : MeasurableSet s)
    (hcover : s ⊆ ⋃ i ∈ t, V i) :
    μH[1] (ρ '' s) ≤ ENNReal.ofReal c * weighted w s := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have hh : s = ∅ := by simpa using hcover
    simp [hh]
  | @insert i t hne ih =>
    have hm := (ho i).measurableSet
    have ha := local_image hw (hs.inter hm) Set.inter_subset_right (hl i) (hk i)
    have hb : s \ V i ⊆ ⋃ j ∈ t, V j := by
      intro x hx
      obtain ⟨j, hj, hjx⟩ := Set.mem_iUnion₂.mp (hcover hx.1)
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact False.elim (hx.2 hjx)
      · exact Set.mem_iUnion₂.mpr ⟨j, h, hjx⟩
    have hdis := add_le_add ha (ih (hs.diff hm) hb)
    rw [← mul_add, measure_inter_add_sdiff s hm] at hdis
    refine le_trans ?_ hdis
    apply le_trans _ (measure_union_le _ _)
    rw [← Set.image_union, Set.inter_union_sdiff]


/-- 紧集上按局部伸缩图估计并令放宽因子趋于一。 -/
theorem compact_image {s : Set X} (hw : Measurable w) (hs : IsCompact s)
    (h : ∀ x ∈ s, ControlAt ρ w x) :
    μH[1] (ρ '' s) ≤ weighted w s := by
  by_cases hfin : weighted w s = ⊤
  · rw [hfin]
    exact le_top
  have ht : Tendsto (fun c : ℝ ↦ ENNReal.ofReal c * weighted w s)
      (𝓝[>] 1) (𝓝 (weighted w s)) := by
    have hc : Continuous (fun c : ℝ ↦ ENNReal.ofReal c * weighted w s) :=
      (ENNReal.continuous_mul_const hfin).comp ENNReal.continuous_ofReal
    simpa using (hc.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  choose V K ho hx hl hk using (fun x : s ↦ h x x.property c hc)
  obtain ⟨t, hsub⟩ := hs.elim_finite_subcover V ho
    (fun x hx' ↦ Set.mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  exact cover_image V K hw ho hl hk t hs.measurableSet hsub

end Chart

section Length

/-- 用到一点的距离函数把连通像映到实直线上，得到一维测度的下界。
不要求像上的参数化单射。 -/
theorem interval_size {q : I → S} (hq : Continuous q) {a b : I} (hab : a ≤ b) :
    edist (q b) (q a) ≤ μH[1] (q '' Set.Icc a b) := by
  let f := fun z ↦ dist z (q a)
  have hf : LipschitzWith 1 f := LipschitzWith.dist_left _
  have hp : IsPreconnected (f '' (q '' Set.Icc a b)) :=
    (isPreconnected_Icc.image q hq.continuousOn).image f hf.continuous.continuousOn
  have hu : (0 : ℝ) ∈ f '' (q '' Set.Icc a b) :=
    ⟨q a, ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩, dist_self _⟩
  have hv : dist (q b) (q a) ∈ f '' (q '' Set.Icc a b) :=
    ⟨q b, ⟨b, Set.right_mem_Icc.mpr hab, rfl⟩, rfl⟩
  have hsub := measure_mono (μ := (μH[1] : Measure ℝ)) (hp.Icc_subset hu hv)
  have him := hf.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1) (q '' Set.Icc a b)
  simpa [edist_dist, Real.volume_Icc] using hsub.trans him


variable {γ : I → X} {ρ : X → S} {w : X → ℝ≥0∞}

/-- 按闭弧测量，去掉右端点仍可测，且不减少测度。 -/
theorem half_open {ν : Measure X} [NullSingletonClass ν] (hγ : Continuous γ)
    {a b : I} (hab : a ≤ b) :
    MeasurableSet (γ '' Set.Ico a b) ∧ ν (γ '' Set.Icc a b) ≤ ν (γ '' Set.Ico a b) := by
  have h : γ '' Set.Ico a b ∪ {γ b} = γ '' Set.Icc a b := by
    rw [← Set.image_singleton, ← Set.image_union, Set.Ico_union_right hab]
  have hm : MeasurableSet (γ '' Set.Ico a b ∪ {γ b}) :=
    h.symm ▸ (isCompact_Icc.image hγ).measurableSet
  constructor
  · by_cases hb : γ b ∈ γ '' Set.Ico a b
    · rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hb)] at hm
    · have he : (γ '' Set.Ico a b ∪ {γ b}) \ {γ b} = γ '' Set.Ico a b := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        by_cases hz : z = γ b <;> simp [hz, hb]
      rw [← he]
      exact hm.diff (measurableSet_singleton _)
  · rw [← h]
    exact (measure_union_le _ _).trans (by simp)

theorem interval_bound [NullSingletonClass (weighted w)]
    (hw : Measurable w) (hγ : Continuous γ)
    (hc : ∀ x ∈ Set.range γ, ControlAt ρ w x)
    {q : I → S} (hq : Continuous q) (hproj : q = ρ ∘ γ) {a b : I} (hab : a ≤ b) :
    edist (q b) (q a) ≤ weighted w (γ '' Set.Ico a b) := by
  apply (interval_size hq hab).trans
  rw [hproj, Set.image_comp]
  apply (compact_image hw (isCompact_Icc.image hγ) (fun _ hx ↦ hc _ (Set.image_subset_range _ _ hx))).trans
  exact (half_open (ν := weighted w) hγ hab).2


/-- 单条简单源弧的全部参数长度。投影无需单射。 -/
theorem projected_length (hw : Measurable w) (hγ : Continuous γ)
    (hinj : Set.InjOn γ (Set.Iio 1)) (hc : ∀ x ∈ Set.range γ, ControlAt ρ w x)
    {x y : S} (q : Path x y) (hproj : (q : I → S) = ρ ∘ γ) :
    q.length ≤ weighted w (Set.range γ) := by
  have : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (zero_lt_one : (0 : ℝ) < 1)
  have : NullSingletonClass (weighted w) := by unfold weighted; infer_instance
  rw [Path.length_eq_eVariationOn]
  apply iSup_le
  rintro ⟨n, t, ht, _⟩
  let region : ℕ → Set X := fun i ↦ γ '' Set.Ico (t i) (t (i+1))
  have hint (i : ℕ) : edist (q (t (i+1))) (q (t i)) ≤ weighted w (region i) :=
    interval_bound hw hγ hc q.continuous hproj (ht (Nat.le_succ _))
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint region := by
    intro i _ j _ hne
    change Disjoint (region i) (region j)
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨r, hr, he⟩
    have h₁ : r ∈ Set.Iio 1 := hr.2.trans_le (show t (j+1) ≤ (1 : I) from le_top)
    have h₂ : s ∈ Set.Iio 1 := hs.2.trans_le (show t (i+1) ≤ (1 : I) from le_top)
    have hrs := hinj h₁ h₂ he
    subst r
    rcases hne.lt_or_gt with hij | hji
    · exact hs.2.not_ge ((ht hij).trans hr.1)
    · exact hr.2.not_ge ((ht hji).trans hs.1)
  have hm (i : ℕ) (_ : i ∈ Finset.range n) : MeasurableSet (region i) :=
    (half_open (ν := weighted w) hγ (ht (Nat.le_succ i))).1
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ hint i)).trans
  rw [← measure_biUnion_finset hd hm]
  apply measure_mono
  exact Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦ Set.image_subset_range _ _

/-- 每个分量都单独计算实际投影长度。证明只要求源分量两两不交。 -/
theorem projected_total {ι : Type*} [Fintype ι] (u : ι → I → X) (q : ι → RingLoop S)
    {K : Set X} (hw : Measurable w) (hc : ∀ x ∈ K, ControlAt ρ w x)
    (hcont : ∀ i, Continuous (u i))
    (hinj : ∀ i, Set.InjOn (u i) (Set.Iio 1))
    (hsub : ∀ i, Set.range (u i) ⊆ K)
    (hsep : Pairwise fun i j ↦ Disjoint (Set.range (u i)) (Set.range (u j)))
    (hproj : ∀ i, ((q i).2 : I → S) = ρ ∘ u i) :
    ∑ i, (q i).2.length ≤ weighted w K := by
  have h : ∀ i, (q i).2.length ≤ weighted w (Set.range (u i)) := fun i ↦
    projected_length hw (hcont i) (hinj i) (fun _ h ↦ hc _ (hsub i h)) _ (hproj i)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)).trans
  have hd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i ↦ Set.range (u i)) :=
    fun _ _ _ _ hne ↦ hsep hne
  rw [← measure_biUnion_finset hd (fun i _ ↦ (isCompact_range (hcont i)).measurableSet)]
  exact measure_mono (Set.iUnion_subset fun i ↦ Set.iUnion_subset fun _ ↦ hsub i)

end Length


section LocalForm

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace S] [BorelSpace S] in
/-- 用连续的正权重和任意略放大的局部 Lipschitz 常数推出所需的局部比较。
允许在权重奇点之外逐点使用。 -/
theorem control_of_local {ρ : X → S} {f : X → ℝ} {x : X}
    (hc : ContinuousAt f x) (hp : 0 < f x)
    (hl : ∀ K : ℝ≥0, f x < (K : ℝ) →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ LipschitzOnWith K ρ V) :
    ControlAt ρ (fun y ↦ ENNReal.ofReal (f y)) x := by
  intro c hc'
  obtain ⟨t, ht, htc⟩ := exists_between (show f x < c * f x from lt_mul_of_one_lt_left hp hc')
  let K : ℝ≥0 := ⟨t, (hp.trans ht).le⟩
  obtain ⟨V, ho, hx, hV⟩ := hl K ht
  have he : ∀ᶠ y in 𝓝 x, t < c * f y :=
    (continuousAt_const.mul hc).eventually (lt_mem_nhds htc)
  have hm : {y | t < c * f y} ∈ 𝓝 x := he
  refine ⟨V ∩ interior {y | t < c * f y}, K, ho.inter isOpen_interior,
    ⟨hx, mem_interior_iff_mem_nhds.mpr hm⟩, hV.mono Set.inter_subset_left, ?_⟩
  intro y hy
  have hty : t < c * f y := interior_subset hy.2
  rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by linarith : 0 ≤ c)]
  exact ENNReal.ofReal_le_ofReal hty.le

end LocalForm

section Sources

variable {Y : Type*} [TopologicalSpace Y] {m k l : ℕ}
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin m}
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)}
  (A : Projected Z p n D w π)

/-- 实际投影圆的源参数。不同圆在源曲面互不相交，无须控制投影自交。 -/
structure Sources (ρ : X → S) where
  curve : ∀ e, Fin (A.count e) → I → X
  cont : ∀ e i, Continuous (curve e i)
  simple : ∀ e i, Set.InjOn (curve e i) (Set.Iio 1)
  boundary : ∀ e i, Set.range (curve e i) ⊆ frontier (Z.domain (depth e) (below e))
  separate : ∀ e, Pairwise fun i j ↦ Disjoint (Set.range (curve e i)) (Set.range (curve e j))
  maps : ∀ e i, ((A.loops e i).2 : I → S) = ρ ∘ curve e i

def Projected.number : Edge Z.a T.J k → ℕ
  | .inl e => A.count e
  | .inr _ => 1

def Projected.component : (e : Edge Z.a T.J k) → Fin (A.number e) → RingLoop S
  | .inl e => A.loops e
  | .inr j => fun _ ↦ α j

omit [BorelSpace X] [MeasurableSpace S] [BorelSpace S] in
theorem Projected.sum_components (e : Edge Z.a T.J k) :
    (∑ i, cls (A.component e i)) = A.whole e := by
  cases e with
  | inl e => rfl
  | inr j =>
    change (∑ _i : Fin 1, cls (α j)) = _
    simp [Projected.whole]

omit [BorelSpace X] [MeasurableSpace S] [BorelSpace S] in
theorem Projected.marked_row (e : Edge Z.a T.J k) :
    (∑ i, cls (A.component e i)) = ∑ j, dualRow p n e j • cls (α j) :=
  (A.sum_components e).trans (A.eq_row e)


variable {A} {ρ : X → S} {f : X → ℝ≥0∞} (G : Sources A ρ)
  {L : Fin k → ℝ}

include G

/-- 沿用树构造得到的避极点和有限周长结论。原始弦只有一个分量。 -/
theorem Sources.total_length
    (hν : ν = weighted f) (hf : Measurable f)
    (hc : ∀ x ∉ F, ControlAt ρ f x)
    (hα : ∀ j, (α j).2.length = ENNReal.ofReal (L j))
    (e : Edge Z.a T.J k) :
    ∑ i, (A.component e i).2.length ≤ ENNReal.ofReal (edgeCost Z L e) := by
  cases e with
  | inr j =>
    change (∑ _i : Fin 1, (α j).2.length) ≤ ENNReal.ofReal (L j)
    simp [hα]
  | inl e =>
    have hreg : ∀ x ∈ frontier (Z.domain (depth e) (below e)), ControlAt ρ f x := by
      intro x hx
      apply hc
      intro hx'
      exact Z.avoids_forbidden (depth_le e) (below_mem e)
        (Finset.mem_union_left _ hx') hx
    have h := projected_total (G.curve e) (A.loops e) hf hreg
      (G.cont e) (G.simple e) (G.boundary e) (G.separate e) (G.maps e)
    rw [← hν] at h
    exact h.trans (ENNReal.ofReal_toReal (Z.perimeter_finite (below_mem e))).symm.le

theorem Sources.component_bound
    (hν : ν = weighted f) (hf : Measurable f)
    (hc : ∀ x ∉ F, ControlAt ρ f x) (hl : ∀ i, 0 < L i)
    (hα : ∀ j, (α j).2.length = ENNReal.ofReal (L j))
    (e : Edge Z.a T.J k) (i : Fin (A.number e)) :
    (A.component e i).2.length ≠ ⊤ ∧
      (A.component e i).2.length.toReal ≤ edgeCost Z L e := by
  have h := (Finset.single_le_sum (f := fun i ↦ (A.component e i).2.length)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans (G.total_length hν hf hc hα e)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      (ENNReal.toReal_ofReal (edgeCost_nonneg Z hl e)).le⟩

end Sources

end BKP.Tree.Paired.Boundary
