module
public import BKP.SimplexChain
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# 实际闭链在 Mathlib 同调对象中的类

在模范畴的短复形中，把一个边界为零的元素先送入抽象闭链对象，
再作同调投影。证明像为全体、核就是边界、并与短复形态射交换。
保留在复形上的表述以便直接识别后续的闭路类。
-/

@[expose] public noncomputable section
namespace BKP.Simplex.MathlibChain
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 530000
universe u

section
variable {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{u} R))

/-- 一个具体闭链在抽象同调对象中的类。 -/
def realize : LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom

theorem realize_surjective : Function.Surjective (realize S) :=
  (ModuleCat.epi_iff_surjective (S.moduleCatCyclesIso.inv ≫ S.homologyπ)).mp inferInstance

theorem realize_zero (z : LinearMap.ker S.g.hom) :
    realize S z = 0 ↔ z.val ∈ LinearMap.range S.f.hom := by
  unfold realize
  rw [S.moduleCatCyclesIso_inv_π,ModuleCat.hom_comp,LinearMap.comp_apply]
  have hi : Function.Injective S.moduleCatHomologyIso.inv.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [map_eq_zero_iff _ hi]
  change (LinearMap.range S.moduleCatToCycles).mkQ z = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,Subtype.ext hx⟩

variable {S} {T : ShortComplex (ModuleCat.{u} R)}

/-- 交换性的唯一逐元素条件在短复形中项。 -/
theorem realize_natural (f : S ⟶ T) (x : LinearMap.ker S.g.hom) (y : LinearMap.ker T.g.hom)
    (h : f.τ₂.hom x.val = y.val) :
    (ShortComplex.homologyMap f).hom (realize S x) = realize T y := by
  have h₀ : (ShortComplex.cyclesMap f).hom (S.moduleCatCyclesIso.inv.hom x) =
      T.moduleCatCyclesIso.inv.hom y := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ShortComplex.cyclesMap_i f)) (S.moduleCatCyclesIso.inv.hom x)
    exact he.trans ((congrArg f.τ₂.hom (S.moduleCatCyclesIso_inv_iCycles_apply x)).trans
      (h.trans (T.moduleCatCyclesIso_inv_iCycles_apply y).symm))
  have h₁ := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ShortComplex.homologyπ_naturality f)) (S.moduleCatCyclesIso.inv.hom x)
  exact h₁.trans (congrArg T.homologyπ.hom h₀)

end

variable (R : Type u) [CommRing R] (X Y : TopCat.{u})

/-- 不截断整个复形。只展开计算第一次同调所需的三项。 -/
abbrev row : ShortComplex (ModuleCat.{u} R) := (complex R X).sc' 2 1 0

/-- Mathlib 的复形同调内部使用 prev、next，分别与 2、0 相等。 -/
def rowIso : row R X ≅ (complex R X).sc 1 :=
  ((complex R X).isoSc' 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (by decide))
    ((ComplexShape.down ℕ).next_eq' (by decide))).symm

/-- Mathlib 现成的奇异同调函子在系数模 R 上的值。 -/
abbrev singularHomology : ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj X

abbrev singularMap (f : C(X,Y)) : singularHomology R X ⟶ singularHomology R Y :=
  ((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).map (TopCat.ofHom f)

def adjust : (row R X).homology ≃ₗ[R] singularHomology R X :=
  (ShortComplex.homologyMapIso (rowIso R X)).toLinearEquiv

def cycleClass : LinearMap.ker (row R X).g.hom →ₗ[R] singularHomology R X :=
  (adjust R X).toLinearMap.comp (realize (row R X))

theorem cycleClass_surjective : Function.Surjective (cycleClass R X) :=
  (adjust R X).surjective.comp (realize_surjective _)

theorem cycleClass_zero (z : LinearMap.ker (row R X).g.hom) :
    cycleClass R X z = 0 ↔ z.val ∈ LinearMap.range (row R X).f.hom := by
  rw [cycleClass,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    map_eq_zero_iff _ (adjust R X).injective,realize_zero]

theorem cycleClass_natural (f : C(X,Y)) (x : LinearMap.ker (row R X).g.hom)
    (y : LinearMap.ker (row R Y).g.hom)
    (h : ((chainMap R X Y f).f 1).hom x.val = y.val) :
    (singularMap R X Y f).hom (cycleClass R X x) = cycleClass R Y y := by
  let F := (HomologicalComplex.shortComplexFunctor _ _ 1).map (chainMap R X Y f)
  have h₀ : (((rowIso R X).hom ≫ F) ≫ (rowIso R Y).inv).τ₂.hom x.val = y.val := h
  have h₁ := realize_natural _ x y h₀
  rw [ShortComplex.homologyMap_comp,ShortComplex.homologyMap_comp,ModuleCat.hom_comp,
    ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply] at h₁
  exact (adjust R Y).symm_apply_eq.mp h₁

/-- 连续闭路本身作为 Mathlib 的奇异一单形，取它的余积包含在 1 处的值。 -/
def pathCycle {x : X} (p : Path x x) : LinearMap.ker (row R X).g.hom :=
  ⟨(insert R X (pathSimplex p.toContinuousMap)).hom 1,by
    apply LinearMap.mem_ker.mpr
    change ((complex R X).d 1 0).hom ((insert R X (pathSimplex _)).hom 1) = 0
    rw [← encode_simplex]
    exact (encode_boundary R X (loopCycle R p).val).symm.trans
      (by rw [LinearMap.mem_ker.mp (loopCycle R p).property,map_zero])⟩

/-- 任一闭路在 Mathlib 现成奇异同调函子中的类。 -/
def pathClass {x : X} (p : Path x x) : singularHomology R X :=
  cycleClass R X (pathCycle R X p)

end BKP.Simplex.MathlibChain
