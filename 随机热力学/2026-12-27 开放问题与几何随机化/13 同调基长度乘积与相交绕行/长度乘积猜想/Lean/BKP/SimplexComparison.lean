module
public import BKP.Simplex
public import BKP.Induced
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# 从标准单形到有序三角形

三个顶点 0,1,2 按次序对应 (0,0),(0,1),(1,1)。省略顶点 0,1,2
分别得到 back、diag、front。逐个核对边界后，比较
「先取核再除以像」与「先除以像再取闭链的像」。
-/

@[expose] public noncomputable section
namespace BKP.Simplex
open Convexity unitInterval Set Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- 有序三角形点 (s,t) 的重心坐标为 (1−t,t−s,s)。 -/
def trianglePoint (z : Singular.Triangle) : Delta 2 :=
  (coordinates 2).symm ⟨![1 - (z.val.2 : ℝ), (z.val.2 : ℝ) - z.val.1, z.val.1], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr z.val.2.property.2
      · exact sub_nonneg.mpr z.property
      · exact z.val.1.property.1
    · simp [Fin.sum_univ_three]⟩

@[simp] theorem triangle_weights (z : Singular.Triangle) (i : Fin 3) :
    (trianglePoint z).weights i =
      ![1 - (z.val.2 : ℝ), (z.val.2 : ℝ) - z.val.1, z.val.1] i := by
  unfold trianglePoint
  exact congrFun (congrArg Subtype.val ((coordinates 2).apply_symm_apply _)) _

theorem triangle_total (z : Delta 2) :
    z.weights 0 + z.weights 1 + z.weights 2 = 1 := by
  exact (Fin.sum_univ_three (fun i => z.weights i)).symm.trans z.total_of_fintype

/-- 反向取 s=λ₂，t=1−λ₀。 -/
def orderedPoint (z : Delta 2) : Singular.Triangle :=
  ⟨(⟨z.weights 2,z.weights_nonneg _,z.weights_apply_le_one _⟩,
      ⟨1 - z.weights 0,sub_nonneg.mpr (z.weights_apply_le_one _),
        sub_le_self _ (z.weights_nonneg _)⟩), by
    change z.weights 2 ≤ 1 - z.weights 0
    linarith [triangle_total z,z.weights_nonneg 1]⟩

def triangleHomeo : Singular.Triangle ≃ₜ Delta 2 where
  toFun := trianglePoint
  invFun := orderedPoint
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (trianglePoint z).weights 2 = _
      rw [triangle_weights]
      rfl
    · apply Subtype.ext
      change 1 - (trianglePoint z).weights 0 = _
      simp
  right_inv z := by
    ext i
    rw [triangle_weights]
    fin_cases i
    · change 1 - (1 - z.weights 0) = z.weights 0
      ring
    · change 1 - z.weights 0 - z.weights 2 = z.weights 1
      linarith [triangle_total z]
    · rfl
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    apply continuous_pi
    intro i
    simp only [comp_apply,triangle_weights]
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by unfold orderedPoint; fun_prop

/-- 一单形的 i 号余面按跳过 i 的两个顶点作仿射插值。 -/
theorem vertex_pair (i : Fin 3) (t : I) :
    coface i (StdSimplex.homeomorphI.symm t) =
      StdSimplex.duple (i.succAbove 0) (i.succAbove 1)
        (s := 1 - (t : ℝ)) (t := (t : ℝ))
        (sub_nonneg.mpr t.property.2) t.property.1 (by simp) := by
  have h : StdSimplex.homeomorphI.symm t =
      StdSimplex.duple (0 : Fin 2) 1 (s := 1 - (t : ℝ)) (t := (t : ℝ))
        (sub_nonneg.mpr t.property.2) t.property.1 (by simp) := by
    apply StdSimplex.homeomorphI.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    simp [StdSimplex.homeomorphI_apply_coe]
  rw [h]
  exact StdSimplex.map_duple _ _ _ _ _ i.succAbove

def intervalParam : C(I,Delta 1) := StdSimplex.homeomorphI.symm.toContinuousMap

theorem coface_back :
    (coface (0 : Fin 3)).comp intervalParam =
      triangleHomeo.toContinuousMap.comp Singular.back := by
  ext t i
  change (coface (0 : Fin 3) (StdSimplex.homeomorphI.symm t)).weights i =
    (trianglePoint (Singular.back t)).weights i
  rw [vertex_pair,triangle_weights]
  have h₀ : (0 : Fin 3).succAbove 0 = 1 := rfl
  have h₁ : (0 : Fin 3).succAbove 1 = 2 := rfl
  fin_cases i <;> simp [h₀,h₁,Singular.back]

theorem coface_diag :
    (coface (1 : Fin 3)).comp intervalParam =
      triangleHomeo.toContinuousMap.comp Singular.diag := by
  ext t i
  change (coface (1 : Fin 3) (StdSimplex.homeomorphI.symm t)).weights i =
    (trianglePoint (Singular.diag t)).weights i
  rw [vertex_pair,triangle_weights]
  have h₀ : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h₁ : (1 : Fin 3).succAbove 1 = 2 := rfl
  fin_cases i <;> simp [h₀,h₁,Singular.diag]

theorem coface_front :
    (coface (2 : Fin 3)).comp intervalParam =
      triangleHomeo.toContinuousMap.comp Singular.front := by
  ext t i
  change (coface (2 : Fin 3) (StdSimplex.homeomorphI.symm t)).weights i =
    (trianglePoint (Singular.front t)).weights i
  rw [vertex_pair,triangle_weights]
  have h₀ : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h₁ : (2 : Fin 3).succAbove 1 = 1 := rfl
  fin_cases i <;> simp [h₀,h₁,Singular.front]

variable (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- 标准一链和二链同时更换参数。 -/
def degreeOne (X : Type*) [TopologicalSpace X] :
    Chain R X 1 ≃ₗ[R] Singular.Edges R X :=
  Finsupp.mapDomain.linearEquiv R R (StdSimplex.homeomorphI.continuousMapCongr (.refl X))

abbrev Triangles (X : Type*) [TopologicalSpace X] := C(Singular.Triangle,X) →₀ R

def degreeTwo (X : Type*) [TopologicalSpace X] :
    Chain R X 2 ≃ₗ[R] Triangles R X :=
  Finsupp.mapDomain.linearEquiv R R (triangleHomeo.symm.continuousMapCongr (.refl X))

@[simp] theorem degreeOne_simplex (p : C(Delta 1,X)) :
    degreeOne R X (simplex R p) = Singular.generator R (p.comp intervalParam) := by
  simp [degreeOne,simplex,Singular.generator]
  rfl

@[simp] theorem degreeTwo_simplex (p : C(Delta 2,X)) :
    degreeTwo R X (simplex R p) =
      Finsupp.single (p.comp triangleHomeo.toContinuousMap) 1 := by
  simp [degreeTwo,simplex]
  rfl

/-- 把原来的各个三角形边界线性延拓到整个二链模。 -/
def triangleBoundary (X : Type*) [TopologicalSpace X] :
    Triangles R X →ₗ[R] Singular.Edges R X :=
  Finsupp.linearCombination R (Singular.face R)

theorem triangleBoundary_range (X : Type*) [TopologicalSpace X] :
    LinearMap.range (triangleBoundary R X) = Singular.boundaries R X :=
  Finsupp.range_linearCombination R

theorem commute_one (X : Type*) [TopologicalSpace X] :
    (Singular.boundary R X).comp (degreeOne R X).toLinearMap =
      (degreeZero R X).toLinearMap.comp (boundary R X 0) := by
  apply chain_ext
  intro p
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,degreeOne_simplex,
    Singular.boundary_generator,endpoints,ContinuousMap.comp_apply]
  rw [show intervalParam 1 = .single 1 from StdSimplex.homeomorphI_symm_one,
    show intervalParam 0 = .single 0 from StdSimplex.homeomorphI_symm_zero]

theorem commute_two (X : Type*) [TopologicalSpace X] :
    (degreeOne R X).toLinearMap.comp (boundary R X 1) =
      (triangleBoundary R X).comp (degreeTwo R X).toLinearMap := by
  apply chain_ext
  intro p
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,boundary_two,map_add,map_sub,
    degreeOne_simplex,degreeTwo_simplex,triangleBoundary,Finsupp.linearCombination_single,
    one_smul,Singular.face,ContinuousMap.comp_assoc,coface_back,coface_diag,coface_front]
  abel

theorem cycles_iff (z : Chain R X 1) :
    degreeOne R X z ∈ LinearMap.ker (Singular.boundary R X) ↔ z ∈ cycles R X := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  have h : Singular.boundary R X (degreeOne R X z) =
      degreeZero R X (boundary R X 0 z) := DFunLike.congr_fun (commute_one R X) z
  rw [h,map_eq_zero_iff _ (degreeZero R X).injective]

theorem boundaries_iff (z : Chain R X 1) :
    degreeOne R X z ∈ Singular.boundaries R X ↔ z ∈ boundaries R X := by
  rw [← triangleBoundary_range]
  have h (w : Chain R X 2) :
      degreeOne R X (boundary R X 1 w) = triangleBoundary R X (degreeTwo R X w) :=
    DFunLike.congr_fun (commute_two R X) w
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨w,rfl⟩ := (degreeTwo R X).surjective a
    exact ⟨w,(degreeOne R X).injective ((h w).trans ha)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,(h w).symm⟩

/-- 在闭链上换参数，再投影到奇异一链模边界中的闭链像。 -/
def projected (X : Type*) [TopologicalSpace X] :
    cycles R X →ₗ[R] Singular.H1 R X :=
  ((Singular.boundaries R X).mkQ.comp
    ((degreeOne R X).toLinearMap.comp (cycles R X).subtype)).codRestrict _ (by
      intro z
      exact ⟨_,(cycles_iff R z.val).mpr z.property,rfl⟩)

theorem projected_apply (z : cycles R X) :
    (projected R X z).val = (Singular.boundaries R X).mkQ (degreeOne R X z.val) := rfl

theorem projected_ker (X : Type*) [TopologicalSpace X] :
    relations R X = LinearMap.ker (projected R X) := by
  ext z
  change z.val ∈ boundaries R X ↔ projected R X z = 0
  rw [← boundaries_iff]
  have h : projected R X z = 0 ↔ (projected R X z).val = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h,projected_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem projected_surjective (X : Type*) [TopologicalSpace X] :
    Surjective (projected R X) := by
  intro y
  obtain ⟨w,hw,he⟩ := y.property
  obtain ⟨z,rfl⟩ := (degreeOne R X).surjective w
  exact ⟨⟨z,(cycles_iff R z).mp hw⟩,Subtype.ext he⟩

/-- 标准奇异同调到论文模型的自然线性同构。 -/
def comparison (X : Type*) [TopologicalSpace X] :
    H1 R X ≃ₗ[R] Singular.H1 R X :=
  (Submodule.quotEquivOfEq _ _ (projected_ker R X)).trans
    ((projected R X).quotKerEquivOfSurjective (projected_surjective R X))

@[simp] theorem comparison_classOf (z : cycles R X) :
    comparison R X (classOf R z) = projected R X z := rfl

theorem comparison_chain (z : cycles R X) :
    (comparison R X (classOf R z)).val =
      (Singular.boundaries R X).mkQ (degreeOne R X z.val) := rfl

/-- 无需把闭路再分段或加入反向边。一条标准单形就给出同一个闭路类。 -/
@[simp] theorem comparison_loop {x : X} (p : Path x x) :
    comparison R X (loopClass R p) = Singular.loopClass R p := by
  apply Subtype.ext
  rw [loopClass,comparison_chain]
  change (Singular.boundaries R X).mkQ
    (degreeOne R X (simplex R (pathSimplex p.toContinuousMap))) =
      (Singular.boundaries R X).mkQ (Singular.generator R p.toContinuousMap)
  rw [degreeOne_simplex]
  have he : (pathSimplex p.toContinuousMap).comp intervalParam = p.toContinuousMap := by
    ext t
    simp [pathSimplex,intervalParam]
  rw [he]

theorem degreeOne_natural (f : C(X,Y)) :
    (degreeOne R Y).toLinearMap.comp (push R f 1) =
      (Singular.pushEdges R f).comp (degreeOne R X).toLinearMap := by
  apply chain_ext
  intro p
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,push_simplex,degreeOne_simplex,
    Singular.push_generator,ContinuousMap.comp_assoc]

/-- 两种模型的推前都是连续映射的后复合。 -/
theorem comparison_natural (f : C(X,Y)) (z : H1 R X) :
    comparison R Y (induced R f z) = Singular.induced R f (comparison R X z) := by
  obtain ⟨c,rfl⟩ := classOf_surjective R X z
  apply Subtype.ext
  rw [induced_classOf,comparison_chain]
  exact congrArg (Singular.boundaries R Y).mkQ
    (DFunLike.congr_fun (degreeOne_natural R f) c.val)

theorem degreeZero_natural (f : C(X,Y)) :
    (degreeZero R Y).toLinearMap.comp (push R f 0) =
      (Finsupp.lmapDomain R R f).comp (degreeZero R X).toLinearMap := by
  apply chain_ext
  intro p
  simp

theorem degreeTwo_natural (f : C(X,Y)) :
    (degreeTwo R Y).toLinearMap.comp (push R f 2) =
      (Finsupp.lmapDomain R R (fun p : C(Singular.Triangle,X) => f.comp p)).comp
        (degreeTwo R X).toLinearMap := by
  apply chain_ext
  intro p
  simp [ContinuousMap.comp_assoc]

/-- 从论文模型反向读回普通奇异同调。 -/
def standard (X : Type*) [TopologicalSpace X] : Singular.H1 R X ≃ₗ[R] H1 R X :=
  (comparison R X).symm

@[simp] theorem standard_loop {x : X} (p : Path x x) :
    standard R X (Singular.loopClass R p) = loopClass R p :=
  (comparison R X).symm_apply_eq.mpr (comparison_loop R p).symm

theorem standard_natural (f : C(X,Y)) (z : Singular.H1 R X) :
    standard R Y (Singular.induced R f z) = induced R f (standard R X z) := by
  apply (comparison R Y).injective
  simp [standard,comparison_natural]

end BKP.Simplex
