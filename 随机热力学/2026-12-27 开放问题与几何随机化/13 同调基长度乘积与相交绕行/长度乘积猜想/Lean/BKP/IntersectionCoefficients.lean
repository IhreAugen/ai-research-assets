module

public import BKP.IntersectionCrossingModTwo

/-!
# 奇异一链的整数换系数与有向读数

整数链逐边换系数与三角边界以及端点边界交换，因而无需预设整同调自由。
双侧缝的整数局部势与模二交数对每个同调类成立。
-/

@[expose] public noncomputable section

namespace BKP.Singular

open Set Filter unitInterval Manifold Bundle
open scoped Topology

open scoped ContDiff Bundle


variable (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- 整系数奇异边逐项换系数。 -/
def castEdges : Edges ℤ X →ₗ[ℤ] Edges R X := Finsupp.linearCombination ℤ (generator R)

def castPoints : (X →₀ ℤ) →ₗ[ℤ] (X →₀ R) :=
  Finsupp.linearCombination ℤ fun x => Finsupp.single x (1:R)

theorem cast_generator (p : C(I,X)) :
    castEdges R (generator ℤ p) = generator R p := by
  rw [castEdges,generator,Finsupp.linearCombination_single,one_smul]

theorem cast_face (f : C(Triangle,X)) : castEdges R (face ℤ f) = face R f := by
  simp only [face,map_sub,map_add,cast_generator]

theorem cast_boundary (u : Edges ℤ X) :
    boundary R X (castEdges R u) = castPoints R (boundary ℤ X u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single p r =>
    rw [← Finsupp.smul_single_one]
    change boundary R X (castEdges R (r • generator ℤ p)) =
      castPoints R (boundary ℤ X (r • generator ℤ p))
    rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,cast_generator,boundary_generator,
      boundary_generator,map_sub]
    simp [castPoints]

def castChains : ChainsMod ℤ X →ₗ[ℤ] ChainsMod R X := by
  let L := ((boundaries R X).mkQ.restrictScalars ℤ).comp (castEdges R)
  refine (boundaries ℤ X).liftQ L ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨f,rfl⟩
  apply LinearMap.mem_ker.mpr
  change (boundaries R X).mkQ (castEdges R (face ℤ f)) = 0
  rw [cast_face,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (mem_range_self f)

theorem cast_mk (x : Edges ℤ X) :
    castChains R ((boundaries ℤ X).mkQ x) = (boundaries R X).mkQ (castEdges R x) := rfl

theorem cast_edge (p : C(I,X)) : castChains R (edge ℤ p) = edge R p := by
  rw [edge,cast_mk,cast_generator]
  rfl

/-- 不用选择基点、路径或同调基。 -/
def fromInt : H1 ℤ X →ₗ[ℤ] H1 R X where
  toFun z := ⟨castChains R z.val,by
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp z.property
    refine Submodule.mem_map.mpr ⟨castEdges R a,?_,?_⟩
    · rw [LinearMap.mem_ker,cast_boundary,LinearMap.mem_ker.mp ha,map_zero]
    rw [← he,cast_mk]⟩
  map_add' _ _ := Subtype.ext (map_add (castChains R) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (castChains R) _ _)

theorem fromInt_loop {x : X} (p : Path x x) :
    fromInt R (loopClass ℤ p) = loopClass R p := Subtype.ext (cast_edge R p.toContinuousMap)

theorem cast_push (f : C(X,Y)) (z : Edges ℤ X) :
    castEdges R (pushEdges ℤ f z) = pushEdges R f (castEdges R z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single p r =>
    rw [← Finsupp.smul_single_one]
    change castEdges R (pushEdges ℤ f (r • generator ℤ p)) =
      pushEdges R f (castEdges R (r • generator ℤ p))
    simp only [map_zsmul,push_generator,cast_generator]

theorem fromInt_induced (f : C(X,Y)) (z : H1 ℤ X) :
    fromInt R (induced ℤ f z) = induced R f (fromInt R z) := by
  apply Subtype.ext
  change castChains R (pushChains ℤ f z.val) = pushChains R f (castChains R z.val)
  obtain ⟨e,h⟩ := (boundaries ℤ X).mkQ_surjective z.val
  rw [← h,push_mk,cast_mk,cast_mk,push_mk,cast_push]

end BKP.Singular

namespace BKP.Tube.System

open Set Filter unitInterval Manifold Bundle Singular Intersection
open scoped ContDiff Bundle

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A) (i : ↥A) (hi : (S.band i).sign = 1)

/-- 整数有向读数经标量同态送入其他系数环，等于先换链的系数再积分。 -/
theorem seamRead_fromInt (R : Type*) [CommRing R] (z : H1 ℤ M) :
    (S.seamRead i ℤ hi z : R) = S.seamRead i R hi (fromInt R z) := by
  let Z := S.seamPotential i ℤ hi
  let T := S.seamPotential i R hi
  change ((Z.onChains z.val : ℤ) : R) = T.onChains (castChains R z.val)
  obtain ⟨e,he⟩ := (boundaries ℤ M).mkQ_surjective z.val
  rw [← he,cast_mk]
  clear he
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,Int.cast_add,ha,hb]
  | single p r =>
    rw [← Finsupp.smul_single_one]
    change ((Z.onChains ((boundaries ℤ M).mkQ (r • generator ℤ p)) : ℤ) : R) =
      T.onChains ((boundaries R M).mkQ (castEdges R (r • generator ℤ p)))
    simp only [map_zsmul,cast_generator]
    change ((r • Z.onChains (edge ℤ p) : ℤ) : R) = r • T.onChains (edge R p)
    rw [Potential.eval_edge,Potential.eval_edge,zsmul_eq_mul,zsmul_eq_mul,
      Int.cast_mul,Int.cast_id]
    exact congrArg (fun y => (r:R) * y) (S.potential_cast i hi R p)

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [Nonempty M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

theorem seamRead_reduce (z : H1 ℤ M) :
    (S.seamRead i ℤ hi z : F₂) =
      surfaceForm M (fromInt F₂ z) (Seam.cls i.val) := by
  rw [S.seamRead_fromInt,S.seamRead_surface]

end BKP.Tube.System
