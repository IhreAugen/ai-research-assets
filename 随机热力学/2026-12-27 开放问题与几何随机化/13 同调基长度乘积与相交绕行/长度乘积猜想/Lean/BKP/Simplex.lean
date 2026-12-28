module
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.Subpath
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

/-!
# 标准连续奇异单形的一维同调

本文件不引入曲面工程中的三角形模型。对任意拓扑空间和交换系数环，
用 Mathlib 的拓扑标准单形、全部连续单形上的自由模、按顶点次序交错的面映射，
直接定义 H₁ = ker ∂₁ / im ∂₂ 以及连续映射在商上的作用。
SimplexComparison 再将这个定义与闭测地线定理中的同调逐链比较。
-/

@[expose] public noncomputable section
namespace BKP.Simplex
open Convexity unitInterval Set Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Mathlib 的奇异单纯集采用这一版本的标准单形。
有限指标下，coordinates 将它与旧称 stdSimplex 的重心坐标子空间逐点等同。 -/
abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n+1))

/-- 坐标同胚。目标直接写成坐标非负且总和为一的子空间。 -/
def coordinates (n : ℕ) :
    Delta n ≃ₜ {w : Fin (n+1) → ℝ // (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1} where
  toFun z := ⟨z.weights, fun i => z.weights_nonneg i, z.total_of_fintype⟩
  invFun w := {
    weights := Finsupp.equivFunOnFinite.symm w.val
    nonneg := fun i => by simpa using w.property.1 i
    total := by simpa [Finsupp.sum_fintype] using w.property.2 }
  left_inv z := by ext i; simp
  right_inv w := by ext i; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => StdSimplex.continuous_weights_apply ℝ i
  continuous_invFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    change Continuous (fun w : {w : Fin (n+1) → ℝ // (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1} =>
      ⇑(Finsupp.equivFunOnFinite.symm w.val))
    simpa using (continuous_subtypeVal :
      Continuous (@Subtype.val (Fin (n+1) → ℝ) (fun w => (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1)))

/-- 第 i 个余面，顶点按顺序跳过 i。 -/
def coface {n : ℕ} (i : Fin (n+2)) : C(Delta n, Delta (n+1)) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

@[simp] theorem coface_vertex {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    coface i (.single j) = .single (i.succAbove j) :=
  StdSimplex.map_single j i.succAbove

def pt : Delta 0 := StdSimplex.single 0

@[simp] theorem coface_zero_pt : coface (0 : Fin 2) pt = .single 1 := by
  rw [pt,coface_vertex]
  rfl

@[simp] theorem coface_one_pt : coface (1 : Fin 2) pt = .single 0 := by
  rw [pt,coface_vertex]
  rfl

variable (R : Type*) [CommRing R]
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}

/-- 任意连续单形都是生成元，不去掉退化单形。 -/
abbrev Chain (X : Type*) [TopologicalSpace X] (n : ℕ) := C(Delta n, X) →₀ R

def simplex (p : C(Delta n, X)) : Chain R X n := Finsupp.single p 1

/-- 线性映射由它在系数为 1 的单形上的值确定。 -/
theorem chain_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : Chain R X n →ₗ[R] N} (h : ∀ p, f (simplex R p) = g (simplex R p)) :
    f = g := by
  apply LinearMap.ext
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single p r =>
    have hr : Finsupp.single p r = r • simplex R p := by simp [simplex,Finsupp.smul_single]
    rw [hr,map_smul,map_smul,h]

def face (X : Type*) [TopologicalSpace X] (i : Fin (n+2)) :
    Chain R X (n+1) →ₗ[R] Chain R X n :=
  Finsupp.lmapDomain R R fun p => p.comp (coface i)

@[simp] theorem face_simplex (i : Fin (n+2)) (p : C(Delta (n+1), X)) :
    face R X i (simplex R p) = simplex R (p.comp (coface i)) := by
  simp [face,simplex]

/-- boundary R X n 是 ∂_{n+1}，目标是 n 链。 -/
def boundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Chain R X (n+1) →ₗ[R] Chain R X n :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • face R X i

theorem boundary_one (p : C(Delta 1, X)) :
    boundary R X 0 (simplex R p) =
      simplex R (p.comp (coface 0)) - simplex R (p.comp (coface 1)) := by
  simp [boundary,Fin.sum_univ_two,sub_eq_add_neg]

theorem boundary_two (p : C(Delta 2, X)) :
    boundary R X 1 (simplex R p) = simplex R (p.comp (coface 0)) -
      simplex R (p.comp (coface 1)) + simplex R (p.comp (coface 2)) := by
  simp [boundary,Fin.sum_univ_three,sub_eq_add_neg]

/-- 零单形按其唯一顶点求值。 -/
def pointEquiv (X : Type*) [TopologicalSpace X] : C(Delta 0,X) ≃ X where
  toFun p := p pt
  invFun x := ContinuousMap.const _ x
  left_inv p := by
    let _ : Subsingleton (Delta 0) := inferInstanceAs (Subsingleton (StdSimplex ℝ (Fin 1)))
    exact ContinuousMap.ext fun y => congrArg p (Subsingleton.elim pt y)
  right_inv _ := rfl

def degreeZero (X : Type*) [TopologicalSpace X] : Chain R X 0 ≃ₗ[R] (X →₀ R) :=
  Finsupp.mapDomain.linearEquiv R R (pointEquiv X)

@[simp] theorem degreeZero_simplex (p : C(Delta 0,X)) :
    degreeZero R X (simplex R p) = Finsupp.single (p pt) 1 := by
  simp [degreeZero,simplex]
  rfl

theorem endpoints (p : C(Delta 1, X)) :
    degreeZero R X (boundary R X 0 (simplex R p)) =
      Finsupp.single (p (.single 1)) 1 - Finsupp.single (p (.single 0)) 1 := by
  simp [boundary_one]

theorem boundary_squared (X : Type*) [TopologicalSpace X] :
    (boundary R X 0).comp (boundary R X 1) = 0 := by
  apply chain_ext
  intro p
  apply (degreeZero R X).injective
  rw [LinearMap.comp_apply,LinearMap.zero_apply,map_zero,boundary_two,
    map_add,map_sub,map_add,map_sub,endpoints,endpoints,endpoints]
  simp only [ContinuousMap.comp_apply,coface_vertex]
  change (Finsupp.single (p (.single 2)) 1 - Finsupp.single (p (.single 1)) 1) -
    (Finsupp.single (p (.single 2)) 1 - Finsupp.single (p (.single 0)) 1) +
      (Finsupp.single (p (.single 1)) 1 - Finsupp.single (p (.single 0)) 1) =
        (0 : X →₀ R)
  abel

variable (X)

/-- 一维闭链和一维边界。 -/
abbrev cycles := LinearMap.ker (boundary R X 0)
abbrev boundaries := LinearMap.range (boundary R X 1)

theorem boundary_cycle : boundaries R X ≤ cycles R X := by
  rintro _ ⟨c,rfl⟩
  exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (boundary_squared R X) c)

/-- 显式给出闭链继承的加法群，便于在核模像中推断商模实例。 -/
scoped instance : AddCommGroup ↥(cycles R X) := (cycles R X).addCommGroup

/-- 把边界子模视作闭链子模的子模。 -/
abbrev relations : Submodule R ↥(cycles R X) := (boundaries R X).comap (cycles R X).subtype

/-- 普通未约化奇异同调，直接取核模像。 -/
abbrev H1 := ↥(cycles R X) ⧸ (relations R X)

variable {X}

def classOf (z : cycles R X) : H1 R X := (relations R X).mkQ z

@[simp] theorem classOf_zero (z : cycles R X) :
    classOf R z = 0 ↔ z.val ∈ boundaries R X :=
  Submodule.Quotient.mk_eq_zero _

theorem classOf_surjective (X : Type*) [TopologicalSpace X] :
    Surjective (classOf R (X := X)) := (relations R X).mkQ_surjective

/-- 一维闭路按重心坐标 t = λ₁ 参数化。 -/
def pathSimplex (p : C(I,X)) : C(Delta 1,X) :=
  p.comp StdSimplex.homeomorphI.toContinuousMap

def loopCycle {x : X} (p : Path x x) : cycles R X :=
  ⟨simplex R (pathSimplex p.toContinuousMap), by
    apply LinearMap.mem_ker.mpr
    apply (degreeZero R X).injective
    rw [endpoints,map_zero]
    simp only [pathSimplex,ContinuousMap.comp_apply,Homeomorph.coe_toContinuousMap]
    rw [StdSimplex.homeomorphI_single_one,StdSimplex.homeomorphI_single_zero]
    simp⟩

def loopClass {x : X} (p : Path x x) : H1 R X := classOf R (loopCycle R p)

/-- 标准列上的自然推前，直接由连续映射的后复合给出。 -/
def push (f : C(X,Y)) (n : ℕ) : Chain R X n →ₗ[R] Chain R Y n :=
  Finsupp.lmapDomain R R fun p => f.comp p

@[simp] theorem push_simplex (f : C(X,Y)) (p : C(Delta n,X)) :
    push R f n (simplex R p) = simplex R (f.comp p) := by
  simp [push,simplex]

theorem push_boundary (f : C(X,Y)) (n : ℕ) :
    (push R f n).comp (boundary R X n) = (boundary R Y n).comp (push R f (n+1)) := by
  apply chain_ext
  intro p
  simp only [LinearMap.comp_apply,boundary,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_zsmul,face_simplex,push_simplex,ContinuousMap.comp_assoc]

def pushCycles (f : C(X,Y)) : cycles R X →ₗ[R] cycles R Y :=
  ((push R f 1).domRestrict _).codRestrict _ (by
    intro z
    change boundary R Y 0 (push R f 1 z.val) = 0
    rw [← LinearMap.comp_apply,← push_boundary,LinearMap.comp_apply,
      LinearMap.mem_ker.mp z.property,map_zero])

theorem push_relations (f : C(X,Y)) :
    relations R X ≤ (relations R Y).comap (pushCycles R f) := by
  intro z hz
  obtain ⟨w,hw⟩ : z.val ∈ boundaries R X := hz
  change push R f 1 z.val ∈ boundaries R Y
  exact ⟨push R f 2 w, by rw [← LinearMap.comp_apply,← push_boundary,
    LinearMap.comp_apply,hw]⟩

def induced (f : C(X,Y)) : H1 R X →ₗ[R] H1 R Y :=
  (relations R X).mapQ (relations R Y) (pushCycles R f) (push_relations R f)

@[simp] theorem induced_classOf (f : C(X,Y)) (z : cycles R X) :
    induced R f (classOf R z) = classOf R (pushCycles R f z) := rfl

@[simp] theorem induced_loop (f : C(X,Y)) {x : X} (p : Path x x) :
    induced R f (loopClass R p) = loopClass R (p.map f.continuous) := by
  rw [loopClass,induced_classOf,loopClass]
  apply congrArg (classOf R)
  apply Subtype.ext
  change push R f 1 (simplex R (pathSimplex _)) = simplex R (pathSimplex _)
  rw [push_simplex]
  rfl

@[simp] theorem induced_id (X : Type*) [TopologicalSpace X] :
    induced R (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := classOf_surjective R X z
  rw [induced_classOf,LinearMap.id_apply]
  apply congrArg (classOf R)
  apply Subtype.ext
  change push R (ContinuousMap.id X) 1 c.val = c.val
  have h : push R (ContinuousMap.id X) 1 = LinearMap.id := by
    apply chain_ext
    intro p
    rw [push_simplex,LinearMap.id_apply]
    rfl
  rw [h,LinearMap.id_apply]

theorem induced_comp (g : C(Y,Z)) (f : C(X,Y)) :
    induced R (g.comp f) = (induced R g).comp (induced R f) := by
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := classOf_surjective R X z
  rw [LinearMap.comp_apply,induced_classOf,induced_classOf,induced_classOf]
  apply congrArg (classOf R)
  apply Subtype.ext
  change push R (g.comp f) 1 c.val = push R g 1 (push R f 1 c.val)
  have h : push R (g.comp f) 1 = (push R g 1).comp (push R f 1) := by
    apply chain_ext
    intro p
    rw [LinearMap.comp_apply,push_simplex,push_simplex,push_simplex,ContinuousMap.comp_assoc]
  rw [h,LinearMap.comp_apply]

end BKP.Simplex
