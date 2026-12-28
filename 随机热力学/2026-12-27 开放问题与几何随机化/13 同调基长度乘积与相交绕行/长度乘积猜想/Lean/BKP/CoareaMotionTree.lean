module

public import BKP.CoareaMotionClip
public import BKP.SmoothCoarea

/-!
# 分区树历史所定义的移动边界

每个约束由一对指标唯一指定，即尺度和标签。同一尺度的胜者出现一次，
排在它之前的各标签也只出现一次。跨尺度重复的同一函数在初始时
具有不同阈值，不会产生交点。不同函数则由一般位置得到有限交点。
整个论证不使用区域的连通性，也不要求给定历史真的含有终端。
-/

@[expose] public noncomputable section

open scoped Bundle ContDiff Topology ENNReal Classical
open Set Filter MeasureTheory Bundle Manifold
open BKP.Tree

namespace BKP.Coarea.Motion

variable {m : ℕ} {M : Type*}

/-- 只保留排名不晚于胜者的标签。严格排名较早者取下界，胜者取上界。 -/
abbrev Index (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :=
  {q : Fin (j + 1) × Fin m // σ q.2 ≤ σ (a q.1 i)}

def history (f : Fin m → M → ℝ) (R c : ℝ) (s : Fin m → ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :
    Walls (Index σ a j i) M where
  f q := f q.1.2
  a q δ := t * radius R q.1.1 - c * s q.1.2 +
    (if q.1.2 = a q.1.1 i then -(((j : ℝ)+1)*δ) else ((j : ℝ)+1)*δ)
  upper q := q.1.2 = a q.1.1 i

variable {f : Fin m → M → ℝ} {R c t : ℝ} {s : Fin m → ℝ}
  {σ : Equiv.Perm (Fin m)} {a : ℕ → Fin m → Fin m} {j : ℕ} {i : Fin m}

theorem history_gap (q : Index σ a j i) (x : M) (δ : ℝ) :
    0 < (history f R c s t σ a j i).gap q δ x ↔
    if q.1.2 = a q.1.1 i then moved f c s q.1.2 x + ((j : ℝ)+1)*δ < t * radius R q.1.1
    else t * radius R q.1.1 + ((j : ℝ)+1)*δ < moved f c s q.1.2 x := by
  by_cases h : q.1.2 = a q.1.1 i <;>
    simp only [Walls.gap, history, moved, h, ↓reduceIte] <;> constructor <;> intro <;> linarith

theorem history_cell (f : Fin m → M → ℝ) (R c : ℝ) (s : Fin m → ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin m)) (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) (δ : ℝ) :
    (history f R c s t σ a j i).cell δ = region (moved f c s) σ R t a j i δ := by
  ext x
  rw [mem_region]
  constructor
  · intro h l hl
    let b : Fin (j+1) := ⟨l,Nat.lt_succ_of_le hl⟩
    constructor
    · let q : Index σ a j i := ⟨(b,a l i),le_rfl⟩
      have hi := (history_gap q x δ).mp (h q)
      rw [ite_eq_left (show q.1.2 = a q.1.1 i from rfl)] at hi
      exact hi
    · intro k hk
      let q : Index σ a j i := ⟨(b,k),hk.le⟩
      have hi := (history_gap q x δ).mp (h q)
      have hn : k ≠ a l i := fun he ↦ hk.ne (congrArg σ he)
      rw [ite_eq_right (show q.1.2 ≠ a q.1.1 i from hn)] at hi
      exact hi
  · intro h q
    have hp := h q.1.1 (Nat.le_of_lt_succ q.1.1.isLt)
    rw [history_gap]
    split
    next he => rw [he]; exact hp.1
    next he => exact hp.2 _ (lt_of_le_of_ne q.2 (fun eq ↦ he (σ.injective eq)))

theorem initial (q : Index σ a j i) (x : M) :
    x ∈ level ((history f R c s t σ a j i).f q) ((history f R c s t σ a j i).a q 0) ↔
      moved f c s q.1.2 x = t * radius R q.1.1 := by
  simp [history,level,moved,eq_sub_iff_add_eq]

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M] [CompactSpace M]
  {F : Finset M}

omit [IsManifold J ∞ M] in
/-- 交点可数性只用于初始参数。相同函数的两层由半径严格递减分开。 -/
theorem crossings (hf : ∀ i, ContMDiff J L₁ ∞ (f i)) (hR : 0 < R) (ht : 0 < t)
    (hp : InPosition F f R c s t) (q r : Index σ a j i) (hne : r ≠ q) :
    let W := history f R c s t σ a j i
    (level (W.f q) (W.a q 0) ∩ level (W.f r) (W.a r 0)).Countable := by
  dsimp only
  by_cases h : q.1.2 = r.1.2
  · apply Set.countable_empty.mono
    intro x hx
    have hl := (initial q x).mp hx.1
    have hr := (initial r x).mp hx.2
    rw [h] at hl
    have he := (radius_strictAnti hR).injective (mul_left_cancel₀ ht.ne' (hl.symm.trans hr))
    exact (hne (Subtype.ext (Prod.ext (Fin.ext he.symm) h.symm))).elim
  let e := twoLabels q.1.2 r.1.2 h
  let n (b : Fin 2) := if b = 0 then (q.1.1 : ℕ) else (r.1.1 : ℕ)
  let v : Sard.Coord := fun b ↦ t * radius R (n b) - c * s (e b)
  have hv : v ∉ Sard.joint f e '' {x | ¬ Sard.PairAt (Sard.joint f e) x} := by
    rintro ⟨x,hx,he⟩
    apply hx
    apply hp.pair e n
    intro b
    exact eq_sub_iff_add_eq.mp (congrFun he b)
  have hfin := Sard.finite_pair (Sard.smooth_joint hf e).continuous v hv
  refine hfin.countable.mono ?_
  intro x hx
  have hq := eq_sub_iff_add_eq.mpr ((initial q x).mp hx.1)
  have hr := eq_sub_iff_add_eq.mpr ((initial r x).mp hx.2)
  show Sard.joint f e x = v
  funext b
  fin_cases b
  · exact hq
  · exact hr

variable [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [MeasurableSpace M] [BorelSpace M]

/-- 直接给出 local_of_smooth 的移动弧输入。原位置允许存在横截交点，
扰动后不另设一般位置条件。 -/
theorem region_arcs {w : M → ℝ} (hw : ContinuousOn w (F : Set M)ᶜ)
    (hf : ∀ i, ContMDiff J L₁ ∞ (f i)) (hR : 0 < R) (ht : 0 < t)
    (hp : InPosition F f R c s t) (σ : Equiv.Perm (Fin m))
    (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :
    Nonempty (MovingArcs (fun δ ↦
      ((μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))).real
        (frontier (region (moved f c s) σ R t a j i δ)))) := by
  let W := history f R c s t σ a j i
  have hcf : ∀ q, ContMDiff J L₁ 1 (W.f q) := fun q ↦ (hf q.1.2).of_le (by simp)
  have hca : ∀ q, Continuous (W.a q) := by
    intro q
    unfold W history
    dsimp only
    split <;> fun_prop
  have hr : ∀ q, ∀ x ∈ level (W.f q) (W.a q 0), mfderiv J L₁ (W.f q) x ≠ 0 ∧ x ∉ F :=
    fun q x hx ↦ hp.single _ _ x ((initial q x).mp hx)
  have hm := W.motion hw hcf hca hr (crossings hf hR ht hp)
  simpa only [W,history_cell] using hm

/-- 实际单元的加权边界长度随收紧量趋零而趋于原长度。 -/
theorem region_perimeter {w : M → ℝ} (hw : ContinuousOn w (F : Set M)ᶜ)
    (hf : ∀ i, ContMDiff J L₁ ∞ (f i)) (hR : 0 < R) (ht : 0 < t)
    (hp : InPosition F f R c s t) (σ : Equiv.Perm (Fin m))
    (a : ℕ → Fin m → Fin m) (j : ℕ) (i : Fin m) :
    let ν := (μH[1] : Measure M).withDensity (fun x ↦ ENNReal.ofReal (w x))
    let P := fun δ ↦ ν.real (frontier (region (moved f c s) σ R t a j i δ))
    Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := by
  obtain ⟨A⟩ := region_arcs hw hf hR ht hp σ a j i
  exact A.perimeter_tendsto

end BKP.Coarea.Motion
