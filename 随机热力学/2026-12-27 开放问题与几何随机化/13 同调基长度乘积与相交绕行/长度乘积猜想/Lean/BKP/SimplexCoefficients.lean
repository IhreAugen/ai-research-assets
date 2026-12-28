module
public import BKP.SimplexComparison
public import BKP.IntersectionCoefficients

/-!
# 比较同构与整数换系数

重心坐标单形上逐项把整数换为给定环的元素，特别可取模二。
这一步直接在标准链及其核模像上进行，再证明它与路径模型中的换系数交换。
-/

@[expose] public noncomputable section
namespace BKP.Simplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 530000

variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {n : ℕ}

def castChain (n : ℕ) : Chain ℤ X n →ₗ[ℤ] Chain R X n :=
  Finsupp.linearCombination ℤ (simplex R)

@[simp] theorem cast_simplex (p : C(Delta n,X)) :
    castChain R n (simplex ℤ p) = simplex R p := by
  rw [castChain,simplex,Finsupp.linearCombination_single,one_smul]

theorem cast_boundary (z : Chain ℤ X (n+1)) :
    castChain R n (boundary ℤ X n z) = boundary R X n (castChain R (n+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p r =>
    have hr : Finsupp.single p r = r • simplex ℤ p := by simp [simplex,Finsupp.smul_single]
    rw [hr,map_zsmul,map_zsmul,map_zsmul,map_zsmul,cast_simplex]
    simp only [boundary,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_zsmul,
      face_simplex,cast_simplex]

def castCycles : cycles ℤ X →ₗ[ℤ] cycles R X where
  toFun z := ⟨castChain R 1 z.val,LinearMap.mem_ker.mpr (by
    rw [← cast_boundary,LinearMap.mem_ker.mp z.property,map_zero])⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def fromInt : H1 ℤ X →ₗ[ℤ] H1 R X := by
  let L := ((relations R X).mkQ.restrictScalars ℤ).comp (castCycles R)
  refine (relations ℤ X).liftQ L ?_
  intro z hz
  obtain ⟨u,hu⟩ : z.val ∈ boundaries ℤ X := hz
  apply LinearMap.mem_ker.mpr
  change classOf R (castCycles R z) = 0
  rw [classOf_zero]
  exact ⟨castChain R 2 u, by
    change boundary R X 1 (castChain R 2 u) = castChain R 1 z.val
    rw [← cast_boundary,hu]⟩

@[simp] theorem fromInt_classOf (z : cycles ℤ X) :
    fromInt R (classOf ℤ z) = classOf R (castCycles R z) := rfl

@[simp] theorem fromInt_loop {x : X} (p : Path x x) :
    fromInt R (loopClass ℤ p) = loopClass R p := by
  rw [loopClass,fromInt_classOf,loopClass]
  exact congrArg (classOf R) (Subtype.ext (cast_simplex R (pathSimplex p.toContinuousMap)))

theorem cast_degreeOne (z : Chain ℤ X 1) :
    degreeOne R X (castChain R 1 z) = Singular.castEdges R (degreeOne ℤ X z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p r =>
    have hr : Finsupp.single p r = r • simplex ℤ p := by simp [simplex,Finsupp.smul_single]
    simp only [hr,map_zsmul,cast_simplex,degreeOne_simplex,Singular.cast_generator]

theorem comparison_fromInt (z : H1 ℤ X) :
    comparison R X (fromInt R z) = Singular.fromInt R (comparison ℤ X z) := by
  obtain ⟨c,rfl⟩ := classOf_surjective ℤ X z
  rw [fromInt_classOf]
  apply Subtype.ext
  rw [comparison_chain]
  exact congrArg (Singular.boundaries R X).mkQ (cast_degreeOne R c.val)

end BKP.Simplex
