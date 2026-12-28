module
public import BKP.SimplexClasses
public import BKP.SimplexComparison

/-!
# 比较同构的目标为 Mathlib 的奇异同调函子

从独立的标准链模计算核和像，再经逐次自然的链同构进入 Mathlib。
最后用 SimplexComparison 已证的三角形参数比较，得到原定理中所用模型
与 singularHomologyFunctor 在一阶的自然同构，且逐闭路对应。
-/

@[expose] public noncomputable section
namespace BKP.Simplex.MathlibChain
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
universe u

variable (R : Type u) [CommRing R] (X Y : TopCat.{u})

def encodeCycles : cycles R X →ₗ[R] LinearMap.ker (row R X).g.hom :=
  ((encode R X 1).domRestrict _).codRestrict _ (by
    intro z
    apply LinearMap.mem_ker.mpr
    change ((complex R X).d 1 0).hom (encode R X 1 z.val) = 0
    rw [← encode_boundary,LinearMap.mem_ker.mp z.property,map_zero])

theorem encodeCycles_surjective : Function.Surjective (encodeCycles R X) := by
  intro y
  obtain ⟨z,hz⟩ := encode_surjective R X 1 y.val
  have hz' : z ∈ cycles R X := by
    apply LinearMap.mem_ker.mpr
    apply encode_injective R X 0
    rw [encode_boundary,hz,map_zero]
    exact LinearMap.mem_ker.mp y.property
  exact ⟨⟨z,hz'⟩,Subtype.ext hz⟩

/-- 在标准闭链上，先取 Mathlib 的具体链，再投影到它的同调对象。 -/
def toHomology : cycles R X →ₗ[R] singularHomology R X :=
  (cycleClass R X).comp (encodeCycles R X)

theorem toHomology_surjective : Function.Surjective (toHomology R X) :=
  (cycleClass_surjective R X).comp (encodeCycles_surjective R X)

theorem toHomology_ker : relations R X = LinearMap.ker (toHomology R X) := by
  ext z
  change z.val ∈ boundaries R X ↔ cycleClass R X (encodeCycles R X z) = 0
  rw [cycleClass_zero]
  change z.val ∈ boundaries R X ↔ encode R X 1 z.val ∈ LinearMap.range ((complex R X).d 2 1).hom
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨encode R X 2 w,by rw [← encode_boundary,hw]⟩
  · rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := encode_surjective R X 2 u
    exact ⟨w,encode_injective R X 1 ((encode_boundary R X w).trans hu)⟩

/-- 标准奇异同调的核模像与 Mathlib 函子在一阶的值同构。 -/
def quotientIso : H1 R X ≃ₗ[R] singularHomology R X :=
  (Submodule.quotEquivOfEq _ _ (toHomology_ker R X)).trans
    ((toHomology R X).quotKerEquivOfSurjective (toHomology_surjective R X))

@[simp] theorem quotientIso_classOf (z : cycles R X) :
    quotientIso R X (classOf R z) = cycleClass R X (encodeCycles R X z) := rfl

theorem quotientIso_natural (f : C(X,Y)) (z : H1 R X) :
    quotientIso R Y (induced R f z) = (singularMap R X Y f).hom (quotientIso R X z) := by
  obtain ⟨c,rfl⟩ := classOf_surjective R X z
  rw [induced_classOf,quotientIso_classOf,quotientIso_classOf]
  exact (cycleClass_natural R X Y f _ _ (encode_natural R X Y f c.val).symm).symm

theorem quotientIso_loop {x : X} (p : Path x x) :
    quotientIso R X (loopClass R p) = pathClass R X p := by
  rw [loopClass,quotientIso_classOf,pathClass]
  exact congrArg (cycleClass R X)
    (Subtype.ext (encode_simplex R X (pathSimplex p.toContinuousMap)))

end BKP.Simplex.MathlibChain

namespace BKP.Simplex
open CategoryTheory AlgebraicTopology MathlibChain
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
universe u

variable (R : Type u) [CommRing R]

/-- Mathlib 的一阶奇异同调函子，系数为模范畴中的 R 本身。 -/
abbrev mathlibFunctor : TopCat.{u} ⥤ ModuleCat.{u} R :=
  (singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)

/-- 把定理中的路径模型送到 Mathlib 的一阶奇异同调。 -/
def mathlibEquiv (X : Type u) [TopologicalSpace X] :
    Singular.H1 R X ≃ₗ[R] (mathlibFunctor R).obj (TopCat.of X) :=
  (standard R X).trans (quotientIso R (TopCat.of X))

theorem mathlibEquiv_loop {X : Type u} [TopologicalSpace X] {x : X} (p : Path x x) :
    mathlibEquiv R X (Singular.loopClass R p) = pathClass R (TopCat.of X) p := by
  rw [mathlibEquiv,LinearEquiv.trans_apply,standard_loop]
  exact quotientIso_loop R (TopCat.of X) p

theorem mathlibEquiv_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (z : Singular.H1 R X) :
    mathlibEquiv R Y (Singular.induced R f z) =
      ((mathlibFunctor R).map (TopCat.ofHom f)).hom (mathlibEquiv R X z) := by
  rw [mathlibEquiv,LinearEquiv.trans_apply,standard_natural]
  exact quotientIso_natural R (TopCat.of X) (TopCat.of Y) f (standard R X z)

/-- 工程中手工构造的一维奇异同调函子。 -/
def pathFunctor : TopCat.{u} ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (Singular.H1 R X)
  map f := ModuleCat.ofHom (Singular.induced R f.hom)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (Singular.induced_id R))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (Singular.induced_comp R g.hom f.hom))

/-- 比较是两个函子的自然同构，任意连续映射下同时成立。 -/
def mathlibNatIso : pathFunctor R ≅
    (singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R) :=
  NatIso.ofComponents (fun X => (mathlibEquiv R X).toModuleIso) fun f =>
    ModuleCat.hom_ext (LinearMap.ext (mathlibEquiv_natural R f.hom))

theorem mathlibNatIso_loop {X : TopCat.{u}} {x : X} (p : Path x x) :
    ((mathlibNatIso R).hom.app X).hom (Singular.loopClass R p) = pathClass R X p :=
  mathlibEquiv_loop R p

end BKP.Simplex
