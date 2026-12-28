module

public import BKP.SardSurface
public import BKP.CoareaUses
public import BKP.CoareaSurface
public import BKP.Thick
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# 加权分区树的共同例外集

对单标号排除所有奇点像、临界值及加权长度无穷的水平。对两个标号要求
两个函数在相遇处构成坐标。对三个标号排除整个三元映射的像。
可数多组尺度共用同一个阈值样本，由 Tree.lean 中的联合绝对连续性处理。
-/

@[expose] public noncomputable section
namespace BKP.Sard
open Set MeasureTheory Metric Filter Manifold
open scoped ENNReal Topology NNReal ContDiff

variable {m n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
local notation "J" => 𝓘(ℝ, Plane)

def joint (f : Fin m → M → ℝ) (e : Fin n ↪ Fin m) (x : M) : Fin n → ℝ :=
  fun i => f (e i) x

variable {f : Fin m → M → ℝ}

theorem smooth_joint (hf : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (f i)) (e : Fin n ↪ Fin m) :
    ContMDiff J 𝓘(ℝ, Fin n → ℝ) ∞ (joint f e) :=
  contMDiff_pi_module_iff.mpr fun i => hf (e i)

def singletonValue (t : ℝ) : Fin 1 → ℝ := fun _ => t

theorem singleton_null {A : Set ℝ} (h : volume A = 0) :
    volume (singletonValue '' A) = 0 := by
  have hl : LipschitzWith 1 singletonValue := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun _ => le_rfl
  have he : (μH[1] : Measure (Fin 1 → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin 1)
  have ht := hl.hausdorffMeasure_image_le (d := 1) (by norm_num) A
  simpa [he, hausdorffMeasure_real,h] using ht

variable [MeasurableSpace M]
variable (F : Finset M) (ν : Measure M)

def badOne (u : M → ℝ) : Set ℝ :=
  (u '' {x | mfderiv J 𝓘(ℝ, ℝ) u x = 0}) ∪ (u '' (F : Set M)) ∪
    {t | ¬ ν {x | u x = t} < ⊤}

def bad (f : Fin m → M → ℝ) : (n : ℕ) → (Fin n ↪ Fin m) → Set (Fin n → ℝ)
  | 0, _ => ∅
  | 1, e => singletonValue '' badOne F ν (f (e 0))
  | 2, e => joint f e '' {x | ¬ PairAt (joint f e) x}
  | 3, e => range (joint f e)
  | _+4, _ => ∅

variable [IsManifold J ∞ M] [SecondCountableTopology M]

theorem bad_null (hf : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (f i))
    (hl : ∀ i, ∀ᵐ t : ℝ, ν {x | f i x = t} < ⊤) :
    ∀ n e, volume (bad F ν f n e) = 0
  | 0, _ => measure_empty
  | 1, e => singleton_null (measure_union_null
      (measure_union_null (scalar (hf (e 0))) ((F.finite_toSet.image _).countable.measure_zero _))
      (ae_iff.mp (hl (e 0))))
  | 2, e => pair (smooth_joint hf e)
  | 3, e => triple (smooth_joint hf e)
  | _+4, _ => measure_empty

/-- 三类坏集的可测包。调用者可以直接使用下面的几何结论，不需要处理
依赖于维数的类型转换。 -/
def exclusions (f : Fin m → M → ℝ) (n : ℕ) (e : Fin n ↪ Fin m) : Set (Fin n → ℝ) :=
  toMeasurable volume (bad F ν f n e)

omit [SecondCountableTopology M] [IsManifold J ∞ M] in
lemma outside {e : Fin n ↪ Fin m} {v : Fin n → ℝ} (h : v ∉ exclusions F ν f n e) :
    v ∉ bad F ν f n e :=
  fun hv => h (subset_toMeasurable _ _ hv)

omit [SecondCountableTopology M] [IsManifold J ∞ M] in
theorem one_good {i : Fin m} {y : ℝ}
    (h : singletonValue y ∉ exclusions F ν f 1 (Tree.oneLabel i)) :
    (∀ x, f i x = y → mfderiv J 𝓘(ℝ, ℝ) (f i) x ≠ 0) ∧
    (∀ x ∈ F, f i x ≠ y) ∧ ν {x | f i x = y} < ⊤ := by
  have hn : y ∉ badOne F ν (f i) :=
    fun he => outside F ν h ⟨y,he,rfl⟩
  exact ⟨fun x hx hz => hn (Or.inl (Or.inl ⟨x,hz,hx⟩)),
    fun x hF he => hn (Or.inl (Or.inr ⟨x,hF,he⟩)), not_not.mp (fun h => hn (.inr h))⟩

omit [SecondCountableTopology M] [IsManifold J ∞ M] in
theorem pair_good (e : Fin 2 ↪ Fin m) (v : Coord) (h : v ∉ exclusions F ν f 2 e)
    (x : M) (hx : joint f e x = v) : PairAt (joint f e) x := by
  by_contra hn
  exact outside F ν h ⟨x,hn,hx⟩

omit [SecondCountableTopology M] [IsManifold J ∞ M] in
theorem triple_good (e : Fin 3 ↪ Fin m) (v : Fin 3 → ℝ) (h : v ∉ exclusions F ν f 3 e)
    (x : M) : joint f e x ≠ v := fun he => outside F ν h ⟨x,he⟩

def tree_exclusions [CompactSpace M] (hf : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (f i))
    (hl : ∀ i, ∀ᵐ t : ℝ, ν {x | f i x = t} < ⊤) :
    Tree.CriticalValues ν f where
  N := exclusions F ν f
  measurable _ _ := measurableSet_toMeasurable _ _
  null n e := by
    rw [exclusions, measure_toMeasurable]
    exact bad_null F ν hf hl n e
  length i y h := (one_good F ν (f := f) (i := i) (y := y) h).2.2.ne
  pair i k h v hv := by
    have hh := finite_pair (smooth_joint hf (Tree.twoLabels i k h)).continuous v
      (outside F ν (f := f) (e := Tree.twoLabels i k h) hv)
    apply hh.countable.mono
    intro x hx
    show joint f (Tree.twoLabels i k h) x = v
    funext u
    fin_cases u
    · exact hx.1
    · exact hx.2

end BKP.Sard
