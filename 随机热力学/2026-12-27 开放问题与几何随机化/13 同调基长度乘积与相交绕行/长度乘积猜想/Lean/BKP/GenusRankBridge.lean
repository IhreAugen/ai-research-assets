module

public import BKP.GenusRankCircle
public import BKP.ExampleProjectiveMetric
public import BKP.SimplexMathlib

/-!
# 由割圈数辨认通常奇异同调的第一 Betti 数

输入只有紧 Hausdorff 连通光滑曲面及可定向性。割圈数的定义只依赖光滑结构。
证明内部任选一个光滑黎曼度量，不把它作为额外数据留给调用者。
-/

@[expose] public noncomputable section

namespace BKP.Genus

open Set Manifold Bundle Simplex.MathlibHomology CanonicalSurface
open scoped ContDiff Bundle

local notation "J" => 𝓘(ℝ, Plane)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Plane M] [IsManifold J ∞ M]

/-- 在证明中才引入光滑张量。存在一个切割数，模二与整数的秩均为其两倍，
而所有较小的切割数均可实现。 -/
theorem ranks (ho : Orientable M) :
    ∃ g : ℕ, betti M = 2 * g ∧ Module.finrank ℤ (H ℤ M) = 2 * g ∧
      circleCounts M = Iic g := by
  let G := ExampleProjective.makeMetric M
  let _ : RiemannianBundle (fun x : M => TangentSpace J x) := ⟨G.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x) :=
    ⟨G.inner,G.contMDiff,fun _ _ _ => rfl⟩
  let _ := metric M
  let _ := metric_is M
  have hor := (orientable_iff M).mp ho
  obtain ⟨A,hA⟩ := largest (M := M)
  have he := hA.rank hor
  refine ⟨A.card,(betti_eq M).trans he,?_,?_⟩
  · exact (Simplex.mathlibEquiv ℤ M).finrank_eq.symm.trans
      ((Intersection.surface_integral_rank hor).trans he)
  · ext n
    rw [circles_iff hor,he,mem_Iic]
    omega

/-- 左边直接用 Mathlib 奇异同调函子的模二系数第一 Betti 数。 -/
theorem betti_iff (ho : Orientable M) (g : ℕ) :
    betti M = 2 * g ↔ IsGreatest (circleCounts M) g := by
  obtain ⟨k,hk,_,hc⟩ := ranks ho
  rw [hk,hc]
  constructor
  · intro h
    rw [show g = k by omega]
    exact isGreatest_Iic
  · intro h
    rw [h.unique isGreatest_Iic]

theorem integral_iff (ho : Orientable M) (g : ℕ) :
    Module.finrank ℤ (H ℤ M) = 2 * g ↔ IsGreatest (circleCounts M) g := by
  obtain ⟨k,hk,hz,_⟩ := ranks ho
  rw [hz,← betti_iff ho g,hk]

/-- 不预先指定计数所用的黎曼度量。 -/
theorem all_counts (ho : Orientable M) : circleCounts M = Iic (surfaceGenus M) := by
  obtain ⟨k,hk,_,hc⟩ := ranks ho
  rw [surfaceGenus,← betti_eq,hk,show 2*k / 2 = k by omega]
  exact hc

/-- 最大数确实由一个有限割圈族取得，包含亏格零的空族。 -/
theorem greatest (ho : Orientable M) : IsGreatest (circleCounts M) (surfaceGenus M) := by
  rw [all_counts ho]
  exact isGreatest_Iic

theorem genus_iff (ho : Orientable M) (g : ℕ) :
    surfaceGenus M = g ↔ IsGreatest (circleCounts M) g := by
  exact ⟨fun h => h ▸ greatest ho,(greatest ho).unique⟩

end BKP.Genus
