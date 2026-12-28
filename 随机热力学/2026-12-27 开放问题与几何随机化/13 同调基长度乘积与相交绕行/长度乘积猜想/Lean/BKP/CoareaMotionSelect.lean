module

public import BKP.CoareaMotionDepth
public import BKP.CoareaMotionCircles

/-!
# 同时达到费用界并保留带角几何

选择参数的最后一步要与横截稳定性合并。单独从已有构造取得某个正
内移量，不能保证该量足够小。这里在同一个右邻域内既要求原费用预算、
受保护点的归属和所有水平线长度的有限性，也要求各使用层的几何性质。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Bundle Manifold BKP.Tree BKP.Tree.Paired
open scoped Bundle ContDiff Topology Classical ENNReal

namespace BKP.Coarea.Motion

variable {m : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M]
  [ChartedSpace Plane M] {ν μ : Measure M} {F : Finset M} {W : ℝ} {T : Terminals M m}

/-- 对实际树的各条父边记录全部边界圆。 -/
structure Geometry (Z : Construction T ν W F) where
  piecewise : ∀ e : Branch Z.a T.J, Piecewise (Z.domain (depth e) (below e))
  circles : ∀ e : Branch Z.a T.J, Circles (Z.domain (depth e) (below e))

/-- 同时需要的几何性质。无需单元连通。 -/
def Good (U : Set M) : Prop := Piecewise U ∧ Nonempty (Circles U)

theorem geometry_of_good (Z : Construction T ν W F)
    (hg : ∀ j ≤ T.J, ∀ i, Good (region T.f Z.σ T.R Z.t Z.a j i Z.δ)) :
    Nonempty (Geometry Z) := by
  have he (e : Branch Z.a T.J) : Good (Z.domain (depth e) (below e)) := by
    rw [Construction.domain,below_eq e,nodeRegion_cluster]
    exact hg (depth e) (depth_le e) (rep e)
  exact ⟨⟨fun e ↦ (he e).1,fun e ↦ Classical.choice (he e).2⟩⟩

/-- 在保持横截性的一整个右邻域中选出一个所有层周长都有限的内移量。 -/
theorem choose_good_margin {f : Fin m → M → ℝ} {R t : ℝ} {N : ℕ}
    {σ : Equiv.Perm (Fin m)} {a : ℕ → Fin m → Fin m}
    (F : Finset M) (hW : 0 < W) (hf : FiniteFibres ν f) (hc : ∀ i, Continuous (f i))
    (h : PerimeterLimit ν f σ R t a N)
    (hcost : treeCost ν f σ R t a N 0 ≤ 24 * W)
    (hgeo : ∀ᶠ δ in 𝓝 0, ∀ j ≤ N, ∀ i, Good (region f σ R t a j i δ)) :
    ∃ δ > 0, treeCost ν f σ R t a N δ ≤ 26 * W ∧
      (∀ j i, ν (frontier (region f σ R t a j i δ)) ≠ ⊤) ∧
      (∀ j ∈ Finset.range (N + 1), ∀ i : Fin m, ∀ x ∈ F,
        (x ∈ region f σ R t a j i δ ↔ x ∈ region f σ R t a j i 0)) ∧
      ∀ j ≤ N, ∀ i, Good (region f σ R t a j i δ) := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), treeCost ν f σ R t a N δ < 26 * W :=
    (treeCost_limit h).eventually (gt_mem_nhds (by linarith))
  have hev := hsmall.and ((preserve_forbidden (f := f) (σ := σ) (R := R)
    (t := t) (a := a) F N).and (hgeo.filter_mono nhdsWithin_le_nhds))
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hi : volume (Set.Ioo (0:ℝ) u) ≠ 0 := by
    rw [Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr hu).ne'
  obtain ⟨δ,hd,hfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
    (ae_restrict_of_ae (moved_frontier_finite hf hc σ R t a))
  exact ⟨δ,hd.1,(hsub hd).1.le,hfin,(hsub hd).2⟩

/-- 适用于任意合法的共面积与扰动输入。费用界中的排列和半径参数
也是最终给出这些带角曲面的排列和半径参数。 -/
theorem select_geometry [BorelSpace M] (T : Terminals M m) (D : AreaData μ m) (hm : 0 < m)
    (F : Finset M) (hf : D.f = T.f) (hc : ∀ i, Continuous (T.f i))
    (hw : 0 < ∫ x, D.w x ∂μ)
    (hco : ScalarCoarea D ν T.R T.J) (hfinite : FiniteFibres ν T.f)
    (hreg : ∀ σ : Equiv.Perm (Fin m), ∀ᵐ t ∂shiftLaw,
      RegularLevel ν T.f T.R t T.J ∧ ∀ a, T.Labels σ t a →
      PerimeterLimit ν T.f σ T.R t a T.J ∧
      ∀ᶠ δ in 𝓝 0, ∀ j ≤ T.J, ∀ i, Good (region T.f σ T.R t a j i δ)) :
    ∃ Z : Construction T ν (∫ x, D.w x ∂μ) F, Nonempty (Geometry Z) := by
  let B := ScalarCoarea.raw ν D.f T.R
  let Regular (σ : Equiv.Perm (Fin m)) (t : ℝ) :=
    T.Avoids t ∧ RegularLevel ν T.f T.R t T.J ∧ ∀ a, T.Labels σ t a →
      PerimeterLimit ν T.f σ T.R t a T.J ∧
      ∀ᶠ δ in 𝓝 0, ∀ j ≤ T.J, ∀ i, Good (region T.f σ T.R t a j i δ)
  have hgood : ∀ σ, ∀ᵐ t ∂shiftLaw, Regular σ t :=
    fun σ ↦ T.avoids_ae.and (hreg σ)
  obtain ⟨σ,t,ht,⟨havo,hr,hlim⟩,hb⟩ :=
    select_regular B Regular (fun _ hj σ ↦ hco.raw_integrable (Nat.le_of_lt_succ hj) σ)
      hgood (hco.raw_le T.positive)
  obtain ⟨a,ha⟩ := T.labels_exist σ ht havo
  have hb₀ : ∀ j < T.J + 1, 0 ≤ B j σ t :=
    fun j _ ↦ Finset.sum_nonneg fun i _ ↦ layer_nonneg ν D.f T.R j σ i t
  have hr₀ : ∀ j < T.J + 1, levelPerim ν T.f σ T.R t a 0 j ≤
      ∑ l ∈ Finset.range (j + 1), B l σ t := by
    intro j hj
    unfold B ScalarCoarea.raw
    rw [hf]
    exact levelPerim_le hc hr (Nat.le_of_lt_succ hj) σ a
  have hcost : treeCost ν T.f σ T.R t a T.J 0 ≤
      24 * (H m * (∫ x, D.w x ∂μ)) := by
    have hd := refined_cost_le (B := fun j ↦ B j σ t) T.positive hb₀ hr₀
    unfold treeCost
    linarith only [hd,hb]
  obtain ⟨δ,hd,hbound,hfin,hkeep,hgeo⟩ := choose_good_margin (F ∪ Finset.univ.image T.p)
    (mul_pos (H_pos hm) hw) hfinite hc (hlim a ha).1 hcost (hlim a ha).2
  let Z : Construction T ν (∫ x, D.w x ∂μ) F :=
    ⟨σ,t,a,δ,ht,ha,hd,hc,hkeep,hfin,by rwa [mul_assoc]⟩
  exact ⟨Z,geometry_of_good Z hgeo⟩

end BKP.Coarea.Motion
