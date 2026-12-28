module

public import BKP.IntersectionTwoPatches
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# 有向标签的局部原函数

将整数边链读入三重关系的商模。为复用标量势的区间延拓证明，将加法群嵌入平方零扩张的第二分量。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

open scoped Classical

namespace Mosaic


variable {X ι Λ V : Type*} [TopologicalSpace X] [Fintype ι] [LinearOrder ι]
  [AddCommGroup V]

namespace Patches
variable (D : Patches X ι Λ) (g : ι → X → V)

def pick (x : X) : ι := (D.cover x).choose
theorem picked (x : X) : x ∈ D.K (D.pick x) := (D.cover x).choose_spec

/-- 从 x 稍微移动到 y 可能减少覆盖块数，但保留下来的标签保持不变。 -/
structure Near (x y : X) : Prop where
  active : ∀ i, y ∈ D.K i → x ∈ D.K i
  stable : ∀ i j, y ∈ D.K i → y ∈ D.K j → D.diff g i j x = D.diff g i j y
  constant : ∀ i j, x ∈ D.K i → x ∈ D.K j → g i y - g j y = g i x - g j x

theorem near_self (h : D.Coherent g) (x : X) : ∀ᶠ y in 𝓝 x, D.Near g x y := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ D.K i → x ∈ D.K i := by
    apply eventually_all.mpr
    intro i
    by_cases hx : x ∈ D.K i
    · exact Eventually.of_forall (fun _ _ => hx)
    filter_upwards [(D.closed i).isOpen_compl.mem_nhds hx] with y hy
    exact fun h' => (hy h').elim
  have he :
      ∀ᶠ y in 𝓝 x, ∀ i j, x ∈ D.K i → x ∈ D.K j →
      (y ∈ D.K i → y ∈ D.K j → D.diff g i j x = D.diff g i j y) ∧
      g i y - g j y = g i x - g j x := by
    simp only [eventually_all]
    intro i j hi hj
    exact (D.locally_same g h hi hj).and (h i j x hi hj)
  filter_upwards [ha,he] with y hy h'
  exact ⟨hy,fun i j hi hj => (h' i j (hy i hi) (hy j hj)).1 hi hj,
    fun i j hi hj => (h' i j hi hj).2⟩

def W (x : X) := interior {y | D.Near g x y}

theorem in_W (h : D.Coherent g) (x : X) : x ∈ D.W g x :=
  mem_interior_iff_mem_nhds.mpr (D.near_self g h x)

theorem near_of_mem {x y : X} (h : y ∈ D.W g x) : D.Near g x y := interior_subset h

def valueAt (x y : X) := D.diff g (D.pick x) (D.pick y) x

theorem stepAt {x y z : X} (hy : D.Near g x y) (hz : D.Near g y z) :
    D.valueAt g x z - D.valueAt g x y = D.valueAt g y z := by
  have h₁ := hy.active _ (D.picked y)
  have h₂ := hz.active _ (D.picked z)
  rw [valueAt,valueAt,valueAt,← hy.stable _ _ (D.picked y) h₂,
    ← D.step g (D.picked x) h₁ (hy.active _ h₂),add_sub_cancel_left]

def potential (h : D.Coherent g) : Potential X X (TrivSqZeroExt ℤ (D.Labels g)) where
  U := D.W g
  isOpen _ := isOpen_interior
  cover x := ⟨x,D.in_W g h x⟩
  value x y := TrivSqZeroExt.inrHom ℤ _ (D.valueAt g x y)
  shifts i j x hi hj := by
    filter_upwards [D.near_self g h x] with y hy
    rw [← map_sub,← map_sub,D.stepAt g (D.near_of_mem g hi) hy,
      D.stepAt g (D.near_of_mem g hj) hy]


/-- 原始整数边沿覆盖的局部增量。 -/
def along (h : D.Coherent g) : ChainsMod ℤ X →ₗ[ℤ] D.Labels g :=
  (TrivSqZeroExt.sndHom ℤ _).comp
    (((D.potential g h).onChains.restrictScalars ℤ).comp (castChains _))

theorem along_edge (h : D.Coherent g) {x : X} {a b : X} (p : Path a b)
    (hp : ∀ t, p t ∈ D.W g x) :
    D.along g h (edge ℤ p.toContinuousMap) = D.valueAt g x b - D.valueAt g x a := by
  let Q := D.potential g h
  have ht : MapsTo p.toContinuousMap univ (Q.U x) := fun t _ => hp t
  change TrivSqZeroExt.sndHom ℤ _ (Q.onChains (castChains _ (edge ℤ p.toContinuousMap))) = _
  rw [cast_edge,Potential.eval_edge,Potential.integral,
    Q.inc_chart p.toContinuousMap isPreconnected_univ ht (mem_univ _) (mem_univ _), map_sub]
  change D.valueAt g x (p 1) - D.valueAt g x (p 0) = _
  rw [p.target,p.source]

def centerValue (y : X) := g (D.pick y) y

theorem recover {x y : X} (h : y ∈ D.W g x) :
    D.restore g (D.valueAt g x y) = g (D.pick x) y - D.centerValue g y := by
  have hy := D.near_of_mem g h
  rw [valueAt,D.restore_diff,centerValue,hy.constant _ _ (D.picked x) (hy.active _ (D.picked y))]

theorem recover_edge (h : D.Coherent g) {x : X} {a b : X} (p : Path a b)
    (hp : ∀ t, p t ∈ D.W g x) :
    D.restore g (D.along g h (edge ℤ p.toContinuousMap)) =
      (g (D.pick x) b - g (D.pick x) a) - (D.centerValue g b - D.centerValue g a) := by
  have ha : a ∈ D.W g x := by simpa using hp 0
  have hb : b ∈ D.W g x := by simpa using hp 1
  rw [D.along_edge g h p hp,map_sub,D.recover g hb,D.recover g ha]
  abel

end Patches

end Mosaic
end BKP.Intersection
