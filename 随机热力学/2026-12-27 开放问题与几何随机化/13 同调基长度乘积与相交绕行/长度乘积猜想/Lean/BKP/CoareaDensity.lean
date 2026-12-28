module

public import BKP.Coarea
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# 从局部距离的一阶模型得到坐标测度

在每个源点冻结度量，比较坐标映射与冻结的线性模型。
局部两张像之间只需控制点对距离，不要求整个像落在同一张双 Lipschitz 图中。
先按任意放大倍数 r>1 在小片上比较，再数出互不相交的可测子片，
最后令 r 下降到一。此处同时处理一维切片和二维面积。
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Classical Topology

namespace BKP.Coarea

section Images

variable {A B E : Type*}
  [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- 两个参数映射间的 Hausdorff 像测度比较。第一映射不必单射，
但第二映射在第一映射的每条纤维上必然恒定。 -/
theorem compare_images {s : Set A} {u : A → E} {v : A → B} {r : ℝ≥0} (n : ℕ)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist (v x) (v y) ≤ (r : ℝ) * dist (u x) (u y)) :
    μH[(n : ℝ)] (v '' s) ≤ (r : ℝ≥0∞) ^ n * μH[(n : ℝ)] (u '' s) := by
  by_cases h : s.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨x₀, _⟩ := h
  let a : E → A := fun z ↦ if hz : z ∈ u '' s then Classical.choose hz else x₀
  have ha (z : E) (hz : z ∈ u '' s) : a z ∈ s ∧ u (a z) = z := by
    simp only [a, dite_eq_left hz]
    exact Classical.choose_spec hz
  have hl : LipschitzOnWith r (v ∘ a) (u '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz t ht
    have hi := hd _ (ha z hz).1 _ (ha t ht).1
    rw [(ha z hz).2, (ha t ht).2] at hi
    exact hi
  have hsub : v '' s ⊆ (v ∘ a) '' (u '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : u x ∈ u '' s := ⟨x, hx, rfl⟩
    refine ⟨u x, hx', dist_le_zero.mp ?_⟩
    have hi := hd _ (ha _ hx').1 _ hx
    rwa [(ha _ hx').2, dist_self, mul_zero] at hi
  apply (measure_mono hsub).trans
  simpa only [ENNReal.rpow_natCast] using
    hl.hausdorffMeasure_image_le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

end Images

variable {A B E : Type*}
  [TopologicalSpace A] [MeasurableSpace A]
  [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- 局部模型 A→E 把冻结在 x 处的度量精确地写成欧氏度量。
calibration 仅涉及平直空间中该模型的雅可比。 -/
structure Model (μ : Measure A) (ψ : A → B) (d : A → ℝ)
    (n : ℕ) (κ : ℝ≥0∞) (V : Set A) (E : Type*) [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (x : A) (r : ℝ≥0) where
  U : Set A
  opened : IsOpen U
  centered : x ∈ U
  inside : U ⊆ V
  linear : A → E
  calibration : ∀ s : Set A, MeasurableSet s →
    κ * μH[(n : ℝ)] (linear '' s) = ENNReal.ofReal (d x) * μ s
  upper : ∀ y ∈ U, ∀ z ∈ U,
    dist (ψ y) (ψ z) ≤ (r : ℝ) * dist (linear y) (linear z)
  lower : ∀ y ∈ U, ∀ z ∈ U,
    dist (linear y) (linear z) ≤ (r : ℝ) * dist (ψ y) (ψ z)

variable {μ : Measure A} {ψ : A → B} {d : A → ℝ} {n : ℕ} {κ : ℝ≥0∞} {V : Set A}
  {x : A} {r : ℝ≥0}

namespace Model

variable (M : Model μ ψ d n κ V E x r)

/-- 平直模型和原像在一个小片内相差至多 r 的 n 次幂。 -/
theorem compare {s : Set A} (hs : MeasurableSet s) (hu : s ⊆ M.U) :
    κ * μH[(n : ℝ)] (ψ '' s) ≤
        (r : ℝ≥0∞) ^ n * (ENNReal.ofReal (d x) * μ s) ∧
    ENNReal.ofReal (d x) * μ s ≤
        (r : ℝ≥0∞) ^ n * (κ * μH[(n : ℝ)] (ψ '' s)) := by
  have h₁ := compare_images (u := M.linear) (v := ψ) (s := s) (r := r) n
    (fun y hy z hz ↦ M.upper y (hu hy) z (hu hz))
  have h₂ := compare_images (u := ψ) (v := M.linear) (s := s) (r := r) n
    (fun y hy z hz ↦ M.lower y (hu hy) z (hu hz))
  rw [← M.calibration s hs]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ bot_le).trans (mul_left_comm _ _ _).le,
    (mul_le_mul_of_nonneg_left h₂ bot_le).trans (mul_left_comm _ _ _).le⟩


include M in
/-- 进一步缩小小片，使冻结密度与真实密度的相对误差也由 r 控制。 -/
theorem small_piece (hr : 1 < r) (hm : Measurable d) (hc : ContinuousOn d V)
    (hp : 0 < d x) :
    ∃ W : Set A, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
    ∀ s : Set A, MeasurableSet s → s ⊆ W →
    let b := (μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) s
    let a := κ * μH[(n : ℝ)] (ψ '' s)
    a ≤ (r : ℝ≥0∞) ^ (n+1) * b ∧ b ≤ (r : ℝ≥0∞) ^ (n+1) * a := by
  have hd : ContinuousAt d x :=
    (hc _ (M.inside M.centered)).continuousAt (mem_of_superset
      (M.opened.mem_nhds M.centered) M.inside)
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hpos := lt_mul_of_one_lt_left hp hr'
  let J := {y | d x < (r : ℝ) * d y ∧ d y < (r : ℝ) * d x}
  have hJ : J ∈ 𝓝 x :=
    inter_mem ((continuousAt_const.mul hd).eventually (lt_mem_nhds hpos))
      (hd.eventually (gt_mem_nhds hpos))
  refine ⟨M.U ∩ interior J, M.opened.inter isOpen_interior,
    ⟨M.centered, mem_interior_iff_mem_nhds.mpr hJ⟩,
    Set.inter_subset_left.trans M.inside, ?_⟩
  intro s hs hu
  have h₁ : ENNReal.ofReal (d x) * μ s ≤ (r : ℝ≥0∞) *
      ((μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) s) := by
    rw [withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← setLIntegral_const]
    refine setLIntegral_mono (measurable_const.mul hm.ennreal_ofReal) fun y hy ↦ ?_
    have hy' : y ∈ J := interior_subset (hu hy).2
    erw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (show 0 ≤ (r : ℝ) by positivity)]
    exact ENNReal.ofReal_le_ofReal hy'.1.le
  have h₂ : (μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) s ≤ (r : ℝ≥0∞) *
      (ENNReal.ofReal (d x) * μ s) := by
    rw [withDensity_apply _ hs, ← mul_assoc, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun y hy ↦ ?_
    have hy' : y ∈ J := interior_subset (hu hy).2
    erw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (show 0 ≤ (r : ℝ) by positivity)]
    exact ENNReal.ofReal_le_ofReal hy'.2.le
  obtain ⟨h₃, h₄⟩ := M.compare hs (hu.trans Set.inter_subset_left)
  dsimp only
  rw [pow_succ]
  constructor
  · rw [mul_assoc]
    exact h₃.trans (mul_le_mul_of_nonneg_left h₁ bot_le)
  · rw [mul_comm (_ ^ n), mul_assoc]
    exact h₂.trans (mul_le_mul_of_nonneg_left h₄ bot_le)

end Model


section Countable

variable [SecondCountableTopology A] [OpensMeasurableSpace A]

omit [MetricSpace B] [BorelSpace B] in
/-- 小片上的双向界拼接为任意可测子集上的双向界。整体参数化单射，
故不但参数片互不相交，它们的像也互不相交。 -/
theorem compare_on_cover {τ : Measure B} {b : ℝ≥0∞}
    (hinj : InjOn ψ V)
    (hmap : ∀ s ⊆ V, MeasurableSet s → MeasurableSet (ψ '' s))
    (hloc : ∀ x ∈ V, ∃ W : Set A, IsOpen W ∧ x ∈ W ∧
      ∀ s : Set A, MeasurableSet s → s ⊆ W →
        τ (ψ '' s) ≤ b * μ s ∧ μ s ≤ b * τ (ψ '' s))
    {s : Set A} (hs : MeasurableSet s) (hsub : s ⊆ V) :
    τ (ψ '' s) ≤ b * μ s ∧ μ s ≤ b * τ (ψ '' s) := by
  by_cases hne : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hne]
  choose W ho hx hc using (fun i : s ↦ hloc i (hsub i.property))
  obtain ⟨t, hcnt, ht⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    W ho (fun x hx' ↦ Set.mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  have htn : t.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at ht
    simp [hne.ne_empty] at ht
  obtain ⟨i, hi⟩ := hcnt.exists_eq_range htn
  rw [hi, Set.biUnion_range] at ht
  let C := disjointed (fun j ↦ W (i j))
  let P := fun j ↦ C j ∩ s
  have hP : (⋃ j, P j) = s := by
    unfold P C
    rw [← Set.iUnion_inter, iUnion_disjointed, Set.inter_eq_self_of_subset_right ht]
  have hV (j : ℕ) : P j ⊆ V := Set.inter_subset_right.trans hsub
  have hm (j : ℕ) : MeasurableSet (P j) :=
    (MeasurableSet.disjointed (f := fun j ↦ W (i j))
      (fun j ↦ (ho (i j)).measurableSet) j).inter hs
  have hd : Pairwise (Function.onFun Disjoint P) :=
    fun _ _ hne ↦ (disjoint_disjointed (fun j ↦ W (i j)) hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hd' : Pairwise (Function.onFun Disjoint (fun j ↦ ψ '' P j)) := by
    intro j k hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx', rfl⟩ ⟨y, hy, he⟩
    have hxy := hinj (hV _ hy) (hV _ hx') he
    exact Set.disjoint_left.mp (hd hne) hx' (hxy ▸ hy)
  have he (j : ℕ) := hc (i j) (P j) (hm j)
    (Set.inter_subset_left.trans (disjointed_subset (fun j ↦ W (i j)) j))
  rw [← hP, Set.image_iUnion, measure_iUnion hd hm,
    measure_iUnion hd' (fun j ↦ hmap _ (hV j) (hm j)),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum (fun j ↦ (he j).1), tsum_le_tsum (fun j ↦ (he j).2)⟩

end Countable

/-- 扩展非负实数中的双向误差极限，包括右端为无穷大的情形。 -/
theorem le_of_shrinking {a b : ℝ≥0∞} {n : ℕ}
    (h : ∀ r : ℝ≥0, 1 < r → a ≤ (r : ℝ≥0∞) ^ n * b) : a ≤ b := by
  by_cases hb : b = ⊤
  · exact hb.symm ▸ le_top
  have ht : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r ^ n * b) (𝓝[>] 1) (𝓝 b) := by
    have hc : Continuous (fun r : ℝ ↦ ENNReal.ofReal r ^ n * b) :=
      (ENNReal.continuous_mul_const hb).comp ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal)
    simpa using (hc.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  change 1 < q at hq
  let r : ℝ≥0 := ⟨q, by linarith⟩
  have hr : 1 < r := by exact_mod_cast (show (1 : ℝ) < r from hq)
  have hi := h r hr
  rw [ENNReal.coe_nnreal_eq] at hi
  exact hi


section Exact

variable [SecondCountableTopology A] [OpensMeasurableSpace A]

/-- 源密度连续且正时，对任意 Borel 片给出精确的像面积。
局部假设只比较点对距离，所用的模型标定只涉及欧氏空间。 -/
theorem coordinate_density (hd : Measurable d) (hc : ContinuousOn d V)
    (hp : ∀ x ∈ V, 0 < d x) (hinj : InjOn ψ V)
    (hmap : ∀ s ⊆ V, MeasurableSet s → MeasurableSet (ψ '' s))
    (hloc : ∀ x ∈ V, ∀ r : ℝ≥0, 1 < r → Nonempty (Model μ ψ d n κ V E x r))
    {s : Set A} (hs : MeasurableSet s) (hsub : s ⊆ V) :
    κ * μH[(n : ℝ)] (ψ '' s) = (μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) s := by
  have h (r : ℝ≥0) (hr : 1 < r) :
      let a := κ * μH[(n : ℝ)] (ψ '' s)
      let b := (μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) s
      a ≤ (r : ℝ≥0∞) ^ (n+1) * b ∧ b ≤ (r : ℝ≥0∞) ^ (n+1) * a := by
    refine compare_on_cover (τ := κ • μH[(n : ℝ)]) (b := (r : ℝ≥0∞) ^ (n+1))
      (μ := μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) hinj hmap ?_ hs hsub
    intro x hx
    obtain ⟨U, ho, hu, _, hi⟩ :=
      (Classical.choice (hloc x hx r hr)).small_piece hr hd hc (hp x hx)
    exact ⟨U, ho, hu, hi⟩
  exact le_antisymm (le_of_shrinking (n := n + 1) (fun r hr ↦ (h r hr).1))
    (le_of_shrinking (n := n + 1) (fun r hr ↦ (h r hr).2))

end Exact

omit [TopologicalSpace A] [MetricSpace B] [BorelSpace B] in
/-- 局部密度测度与坐标参数化的推前形式。 -/
theorem map_restrict_of_image {τ : Measure B} {U : Set B}
    (hψ : Measurable ψ) (hV : MeasurableSet V) (hu : ψ '' V = U)
    (h : ∀ s ⊆ V, MeasurableSet s → τ (ψ '' s) =
      (μ.withDensity (fun y ↦ ENNReal.ofReal (d y))) s) :
    τ.restrict U = Measure.map ψ (μ.withDensity
      (V.indicator (fun y ↦ ENNReal.ofReal (d y)))) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply hψ hs, withDensity_apply _ (hψ hs),
    lintegral_indicator hV, Measure.restrict_restrict hV,
    ← withDensity_apply _ (hV.inter (hψ hs)), ← h _ Set.inter_subset_left (hV.inter (hψ hs))]
  have hi : ψ '' (V ∩ ψ ⁻¹' s) = s ∩ U := by
    rw [Set.image_inter_preimage, hu, Set.inter_comm]
  rw [hi]

end BKP.Coarea
