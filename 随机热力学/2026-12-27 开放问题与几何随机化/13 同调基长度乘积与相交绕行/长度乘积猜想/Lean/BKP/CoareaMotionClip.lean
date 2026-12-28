module

public import BKP.CoareaMotionCover
public import BKP.CoareaMotionWalls

/-!
# 初始交点之外的边界归属稳定性

沿当前等号约束移动。初始时与其他约束的交点至多可数。
在其余点，所有其他约束的符号同时保持不变。
若它们均满足严格不等式，正则坐标的第一分量可向两边变化，
因而当前位置恰在实际的公共边界上。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal Classical
open Set Filter MeasureTheory Bundle Manifold Metric

namespace BKP.Coarea.Motion

namespace Walls

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] (W : Walls ι M)

/-- 只用有限个连续不等式的符号。两个方向都允许从非严格变为严格，
因为初始位置除了当前等式之外并无零值。 -/
theorem signs (hf : ∀ i, Continuous (W.f i)) (ha : ∀ i, Continuous (W.a i))
    {i : ι} {x : M} (hn : ∀ k, k ≠ i → W.gap k 0 x ≠ 0) :
    ∀ᶠ p : ℝ × M in 𝓝 (0,x), ∀ k, k ≠ i →
      (0 ≤ W.gap k p.1 p.2 → 0 < W.gap k 0 x) ∧
      (0 ≤ W.gap k 0 x → 0 < W.gap k p.1 p.2) := by
  apply eventually_all.mpr
  intro k
  by_cases he : k = i
  · exact Eventually.of_forall (fun _ h ↦ (h he).elim)
  have hc := (W.gap_pair hf ha k).continuousAt (x := ((0 : ℝ),x))
  rcases lt_or_gt_of_ne (hn k he) with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with p hp _
    exact ⟨fun h' ↦ (not_le.mpr hp h').elim, fun h' ↦ (not_le.mpr h h').elim⟩
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with p hp _
    exact ⟨fun _ ↦ h, fun _ ↦ hp⟩

theorem clip [MeasurableSpace M] [BorelSpace M] (i : ι)
    (hf : ∀ i, Continuous (W.f i)) (ha : ∀ i, Continuous (W.a i))
    (hside : ∀ x ∈ level (W.f i) (W.a i 0), ∀ᶠ y in 𝓝 x, TwoSided (W.f i) y)
    (hc : ∀ k, k ≠ i → (level (W.f i) (W.a i 0) ∩ level (W.f k) (W.a k 0)).Countable) :
    Clip (W.f i) (W.a i) (W.piece i) := by
  refine ⟨(ha i).continuousAt, W.piece_meas hf i, fun _ _ hx ↦ hx.2.1, ?_⟩
  let N := ⋃ k, ⋃ _ : k ≠ i, level (W.f i) (W.a i 0) ∩ level (W.f k) (W.a k 0)
  have hN : N.Countable := Set.countable_iUnion (fun k ↦ Set.countable_iUnion (hc k))
  refine ⟨N,hN,?_⟩
  intro x hx hx'
  have hn : ∀ k, k ≠ i → W.gap k 0 x ≠ 0 := fun k hk h ↦
    hx' (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk,hx,W.gap_zero.mp h⟩⟩)
  have hs : ∀ᶠ p : ℝ × M in 𝓝 (0,x), TwoSided (W.f i) p.2 :=
    (continuous_snd.continuousAt (x := ((0 : ℝ),x))).eventually (hside x hx)
  filter_upwards [W.signs hf ha hn,hs] with p hp hps h
  constructor
  · intro hmem
    exact W.on_boundary hf hx (hside x hx).self_of_nhds
      (fun k hk ↦ (hp k hk).1 (W.nonneg hf hmem.1 k))
  · intro hmem
    exact W.on_boundary hf h hps (fun k hk ↦ (hp k hk).2 (W.nonneg hf hmem.1 k))

end Walls

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {ι M : Type*} [Fintype ι] [MetricSpace M] [ChartedSpace Plane M]

/-- 第一坐标在任意小的开邻域中都取得当前值左右两侧的值。 -/
theorem patch_sides (C : Patch M) {f : M → ℝ} (ha : C.Adapted f)
    {x : M} (hx : x ∈ C.e.target) : TwoSided f x := by
  intro V ho hv
  let U := C.e.source ∩ C.e ⁻¹' V
  have hu : IsOpen U := C.e.isOpen_inter_preimage ho
  have hpt : C.e.symm x ∈ U :=
    ⟨C.e.map_target hx, show C.e (C.e.symm x) ∈ V by rwa [C.e.right_inv hx]⟩
  have hval : f x ∈ Prod.fst '' U := by
    refine ⟨_,hpt,?_⟩
    have he := ha _ hpt.1
    rwa [C.e.right_inv hx, eq_comm] at he
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((isOpenMap_fst U hu).mem_nhds hval)
  have h₁ : f x - ε/2 ∈ ball (f x) ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h₂ : f x + ε/2 ∈ ball (f x) ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨p,hp,hp'⟩ := he h₁
  obtain ⟨q,hq,hq'⟩ := he h₂
  exact ⟨⟨C.e p,hp.2,by rw [ha _ hp.1,hp']; linarith⟩,
    ⟨C.e q,hq.2,by rw [ha _ hq.1,hq']; linarith⟩⟩

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

set_option backward.isDefEq.respectTransparency false in
theorem sides_nearby {f : M → ℝ} {x : M} (hf : ContMDiff J L₁ 1 f)
    (hx : mfderiv J L₁ f x ≠ 0) : ∀ᶠ y in 𝓝 x, TwoSided f y := by
  have hn : slope f x ≠ 0 := fun h ↦ hx ((mfderiv J L₁ f x).opNorm_zero_iff.mp h)
  obtain ⟨C,hc,ha⟩ := regular_patch (hf x) hn
  filter_upwards [C.e.open_target.mem_nhds hc] with y hy
  exact patch_sides C ha hy

variable [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- 局部正则且避开奇点、初始不同约束的等号集交点可数，
足以按弧长密度构造树的移动边界数据。 -/
theorem Walls.motion (W : Walls ι M) {F : Finset M} {w : M → ℝ}
    (hw : ContinuousOn w (F : Set M)ᶜ)
    (hf : ∀ i, ContMDiff J L₁ 1 (W.f i)) (ha : ∀ i, Continuous (W.a i))
    (hr : ∀ i, ∀ x ∈ level (W.f i) (W.a i 0), mfderiv J L₁ (W.f i) x ≠ 0 ∧ x ∉ F)
    (hc : ∀ i k, k ≠ i → (level (W.f i) (W.a i 0) ∩ level (W.f k) (W.a k 0)).Countable) :
    Nonempty (Tree.MovingArcs (fun δ ↦
      ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))).real
        (frontier (W.cell δ)))) := by
  let ν := (μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hcf : ∀ i, Continuous (W.f i) := fun i ↦ (hf i).continuous
  have hA (i : ι) : Nonempty (Arcs (fun δ ↦ ν (W.piece i δ))) :=
    clip_arcs (hf i) hw (W.clip i hcf ha
      (fun x hx ↦ sides_nearby (hf i) (hr i x hx).1) (hc i)) (hr i)
  obtain ⟨A⟩ := Arcs.sum hA
  have he : (fun δ ↦ ν (frontier (W.cell δ))) =ᶠ[𝓝 (0 : ℝ)] (fun δ ↦ ∑ i, ν (W.piece i δ)) :=
    Eventually.of_forall (W.mass hcf ν)
  exact ⟨(A.congr he).moving⟩

end BKP.Coarea.Motion
