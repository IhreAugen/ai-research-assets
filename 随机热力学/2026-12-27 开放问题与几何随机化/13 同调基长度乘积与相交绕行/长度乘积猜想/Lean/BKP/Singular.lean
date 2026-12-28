module

public import Mathlib.Topology.Subpath
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# 用奇异单形直接构造一维同调

把标准闭三角形写成 0 ≤ s ≤ t ≤ 1，三个顶点依次为 (0,0)、(0,1)、(1,1)。
边是任意连续映射 [0,1] → X，面是任意连续映射 Δ → X。记 C₁ 为边上的自由模。
先构造 C₁ / im ∂₂，再取 ker ∂₁ 在其中的像。这是奇异 H₁ 的一个具体模型。
特别地，代码里没有预设“曲线有指定的同调类”或“同伦保持同调”。
-/

@[expose] public noncomputable section

namespace BKP.Singular
open unitInterval Set

abbrev Triangle := {p : I × I // p.1 ≤ p.2}

def front : C(I, Triangle) :=
  ⟨fun t => ⟨(0, t), show (0 : I) ≤ t from bot_le⟩, by fun_prop⟩

def back : C(I, Triangle) :=
  ⟨fun t => ⟨(t, 1), show t ≤ (1 : I) from le_top⟩, by fun_prop⟩

def diag : C(I, Triangle) :=
  ⟨fun t => ⟨(t, t), le_rfl⟩, by fun_prop⟩

variable (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X]

abbrev Edges := C(I, X) →₀ R

def boundary : Edges R X →ₗ[R] (X →₀ R) :=
  Finsupp.linearCombination R
    (fun p => Finsupp.single (p 1) (1 : R) - Finsupp.single (p 0) (1 : R))

variable {X}

def generator (p : C(I, X)) : Edges R X := Finsupp.single p 1

@[simp]
theorem boundary_generator (p : C(I, X)) :
    boundary R X (generator R p) =
      Finsupp.single (p 1) (1 : R) - Finsupp.single (p 0) 1 := by
  simp [generator, boundary]

def face (f : C(Triangle, X)) : Edges R X :=
  generator R (f.comp front) + generator R (f.comp back) - generator R (f.comp diag)

theorem boundary_face (f : C(Triangle, X)) : boundary R X (face R f) = 0 := by
  simp only [face, map_sub, map_add, boundary_generator, ContinuousMap.comp_apply]
  rw [show front 1 = back 0 from rfl, show diag 0 = front 0 from rfl,
    show diag 1 = back 1 from rfl]
  abel

variable (X)

def boundaries : Submodule R (Edges R X) := Submodule.span R (range (face R (X := X)))

theorem cycles_contain_boundaries : boundaries R X ≤ LinearMap.ker (boundary R X) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  exact (LinearMap.mem_ker).mpr (boundary_face R f)

abbrev ChainsMod := Edges R X ⧸ boundaries R X

def cyclesMod : Submodule R (ChainsMod R X) :=
  (LinearMap.ker (boundary R X)).map (boundaries R X).mkQ

abbrev H1 := ↥(cyclesMod R X)

variable {X}

def edge (p : C(I, X)) : ChainsMod R X := (boundaries R X).mkQ (generator R p)

def loopClass {x : X} (p : Path x x) : H1 R X := by
  refine ⟨edge R p.toContinuousMap, ?_⟩
  apply Submodule.mem_map.mpr
  refine ⟨generator R p.toContinuousMap, LinearMap.mem_ker.mpr ?_, rfl⟩
  simp

theorem triangle (f : C(Triangle, X)) :
    edge R (f.comp front) + edge R (f.comp back) = edge R (f.comp diag) := by
  apply sub_eq_zero.mp
  unfold edge
  rw [← map_add, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (mem_range_self (f := face R) f)

@[simp]
theorem constant_edge (x : X) : edge R (ContinuousMap.const I x) = 0 := by
  have h := triangle R (ContinuousMap.const Triangle x)
  change edge R (ContinuousMap.const I x) + edge R (ContinuousMap.const I x) =
    edge R (ContinuousMap.const I x) at h
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- 同伦中允许基点移动。把参数方形切成两个三角形，两个端点的轨迹抵消。 -/
theorem free_homotopy {x y : X} {p : Path x x} {q : Path y y} (H : C(I × I, X))
    (h₀ : ∀ t, H (0, t) = p t) (h₁ : ∀ t, H (1, t) = q t)
    (h : ∀ t, H (t, 0) = H (t, 1)) : loopClass R p = loopClass R q := by
  let F : C(Triangle, X) := ⟨fun z => H z.val, by fun_prop⟩
  let G : C(Triangle, X) := ⟨fun z => H (z.val.2, z.val.1), by fun_prop⟩
  have hF : F.comp front = p.toContinuousMap := ContinuousMap.ext h₀
  have hG : G.comp back = q.toContinuousMap := ContinuousMap.ext h₁
  have he : G.comp front = F.comp back := ContinuousMap.ext h
  have eq := (triangle R F).trans (triangle R G).symm
  rw [hF, hG, he, add_comm (edge R (F.comp back))] at eq
  exact Subtype.ext (add_right_cancel eq)

variable {x y z : X}

/-- 一条边与反向走过它的边在商中相消。取填充路径 p(t-s)。 -/
@[simp]
theorem reverse (p : Path x y) :
    edge R p.symm.toContinuousMap = -edge R p.toContinuousMap := by
  let u : Triangle → I := fun a => ⟨(a.val.2 : ℝ) - a.val.1, by
    exact ⟨sub_nonneg.mpr a.property,
      (sub_le_self _ a.val.1.property.1).trans a.val.2.property.2⟩⟩
  have hu : Continuous u := by unfold u; fun_prop
  let F : C(Triangle, X) := ⟨fun a => p (u a), by fun_prop⟩
  have h₀ : F.comp front = p.toContinuousMap := by
    ext t
    change p (u (front t)) = p t
    congr 1
    ext
    simp [u, front]
  have h₁ : F.comp back = p.symm.toContinuousMap := by
    ext t
    change p (u (back t)) = p (unitInterval.symm t)
    rfl
  have h₂ : F.comp diag = ContinuousMap.const I x := by
    ext t
    change p (u (diag t)) = x
    have : u (diag t) = 0 := Subtype.ext (by simp [u, diag])
    rw [this, p.source]
  have eq := triangle R F
  rw [h₀, h₁, h₂, constant_edge, add_comm] at eq
  exact eq_neg_of_add_eq_zero_left eq

/-- 仿射二维单形把三个顶点送到区间中任意 a,b,c；不要求它们按顺序出现。 -/
def affineTriangle (a b c : I) : C(Triangle, I) where
  toFun z := ⟨(1 - (z.val.2 : ℝ)) * a + ((z.val.2 : ℝ) - z.val.1) * b + (z.val.1 : ℝ) * c, by
    have hup : 0 ≤ 1 - (z.val.2 : ℝ) := sub_nonneg.mpr z.val.2.property.2
    have hmid : 0 ≤ (z.val.2 : ℝ) - z.val.1 := sub_nonneg.mpr z.property
    have hlo : 0 ≤ (z.val.1 : ℝ) := z.val.1.property.1
    exact ⟨add_nonneg (add_nonneg (mul_nonneg hup a.property.1)
      (mul_nonneg hmid b.property.1)) (mul_nonneg hlo c.property.1), by
        linarith [mul_le_of_le_one_right hup a.property.2,
          mul_le_of_le_one_right hmid b.property.2, mul_le_of_le_one_right hlo c.property.2]⟩⟩
  continuous_toFun := by fun_prop

/-- 将子弧在任意位置 b 剖分，得到模边界意义下的精确等式。 -/
theorem split_path (p : Path x y) (a b c : I) :
    edge R (p.subpath a b).toContinuousMap + edge R (p.subpath b c).toContinuousMap =
    edge R (p.subpath a c).toContinuousMap := by
  let F := p.toContinuousMap.comp (affineTriangle a b c)
  have h₀ : F.comp front = (p.subpath a b).toContinuousMap := by
    ext t
    change p (affineTriangle a b c (front t)) = p (Icc.convexComb a b t)
    congr 1
    ext
    simp [affineTriangle, front]
  have h₁ : F.comp back = (p.subpath b c).toContinuousMap := by
    ext t
    change p (affineTriangle a b c (back t)) = p (Icc.convexComb b c t)
    congr 1
    ext
    simp [affineTriangle, back]
  have h₂ : F.comp diag = (p.subpath a c).toContinuousMap := by
    ext t
    change p (affineTriangle a b c (diag t)) = p (Icc.convexComb a c t)
    congr 1
    ext
    simp [affineTriangle, diag]
  simpa only [h₀, h₁, h₂] using triangle R F

theorem split_whole (p : Path x y) (t : I) :
    edge R (p.subpath 0 t).toContinuousMap + edge R (p.subpath t 1).toContinuousMap =
    edge R p.toContinuousMap := by
  have h : (p.subpath 0 1).toContinuousMap = p.toContinuousMap := by
    ext u
    change p (Icc.convexComb 0 1 u) = p u
    simp
  exact (split_path R p 0 t 1).trans (congrArg _ h)

theorem join (p : Path x y) (q : Path y z) :
    edge R (p.trans q).toContinuousMap = edge R p.toContinuousMap + edge R q.toContinuousMap := by
  have h₀ : ((p.trans q).subpath 0 half).toContinuousMap = p.toContinuousMap := by
    ext t
    change p.trans q (Icc.convexComb 0 half t) = p t
    rw [Path.trans_apply, dite_eq_left (by
      rw [Icc.coe_convexComb]
      change (1 - (t : ℝ)) * 0 + t * (1 / 2) ≤ 1 / 2
      linarith [t.property.2])]
    congr 1
    ext
    simp [half]
    ring
  have h₁ : ((p.trans q).subpath half 1).toContinuousMap = q.toContinuousMap := by
    ext t
    change p.trans q (Icc.convexComb half 1 t) = q t
    rw [Path.trans_apply]
    split
    · rename_i h
      rw [Icc.coe_convexComb] at h
      change (1 - (t : ℝ)) * (1 / 2) + t * 1 ≤ 1 / 2 at h
      have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.property.1])
      subst t
      rw [q.source]
      convert p.target using 2
      ext
      norm_num [half]
    · congr 1
      ext
      simp [half]
      ring
  simpa only [h₀, h₁] using (split_whole R (p.trans q) half).symm

end BKP.Singular
