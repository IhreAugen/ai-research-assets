module

public import BKP.Singular

/-!
# 连续映射在一维奇异同调上的作用

切开以后，同一条内点闭路可以在两个不同曲面上读出同调类。
先在任意拓扑空间上构造这个线性操作，保证它在每条实际路径上等于复合。
-/

@[expose] public noncomputable section
namespace BKP.Singular
open unitInterval Set Function

variable (R : Type*) [CommRing R] {X Y Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def pushEdges (f : C(X,Y)) : Edges R X →ₗ[R] Edges R Y :=
  Finsupp.lmapDomain R R (fun p => f.comp p)

@[simp] theorem push_generator (f : C(X,Y)) (p : C(I,X)) :
    pushEdges R f (generator R p) = generator R (f.comp p) := by
  simp [pushEdges,generator]

theorem push_boundary (f : C(X,Y)) (e : Edges R X) :
    boundary R Y (pushEdges R f e) = Finsupp.lmapDomain R R f (boundary R X e) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single p r => simp [boundary,pushEdges,Finsupp.mapDomain_sub]

theorem push_face (f : C(X,Y)) (p : C(Triangle,X)) :
    pushEdges R f (face R p) = face R (f.comp p) := by
  simp [face,ContinuousMap.comp_assoc]

def pushChains (f : C(X,Y)) : ChainsMod R X →ₗ[R] ChainsMod R Y :=
  (boundaries R X).mapQ (boundaries R Y) (pushEdges R f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change pushEdges R f (face R p) ∈ boundaries R Y
    rw [push_face]
    exact Submodule.subset_span (mem_range_self (f := face R) _))

@[simp] theorem push_mk (f : C(X,Y)) (e : Edges R X) :
    pushChains R f ((boundaries R X).mkQ e) = (boundaries R Y).mkQ (pushEdges R f e) := rfl

@[simp] theorem push_edge (f : C(X,Y)) (p : C(I,X)) :
    pushChains R f (edge R p) = edge R (f.comp p) := by rw [edge,push_mk,push_generator,edge]

def induced (f : C(X,Y)) : H1 R X →ₗ[R] H1 R Y :=
  ((pushChains R f).domRestrict (cyclesMod R X)).codRestrict (cyclesMod R Y) (by
    intro e
    change pushChains R f e.val ∈ cyclesMod R Y
    obtain ⟨p,hp,he⟩ := e.property
    exact ⟨pushEdges R f p,LinearMap.mem_ker.mpr (by
      rw [push_boundary,LinearMap.mem_ker.mp hp,map_zero]),by rw [← he,push_mk]⟩)

@[simp] theorem induced_val (f : C(X,Y)) (z : H1 R X) :
    (induced R f z).val = pushChains R f z.val := rfl

@[simp] theorem induced_loop (f : C(X,Y)) {x : X} (p : Path x x) :
    induced R f (loopClass R p) = loopClass R (p.map f.continuous) := by
  apply Subtype.ext
  exact push_edge R f p.toContinuousMap

@[simp] theorem induced_id (a : H1 R X) : induced R (.id X) a = a := by
  apply Subtype.ext
  obtain ⟨p,hp⟩ := (boundaries R X).mkQ_surjective a.val
  rw [induced_val,← hp,push_mk]
  congr 1
  clear hp
  induction p using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add u v hu hv => rw [map_add,hu,hv]
  | single p r => simp [pushEdges]

theorem induced_comp (g : C(Y,Z)) (f : C(X,Y)) (a : H1 R X) :
    induced R (g.comp f) a = induced R g (induced R f a) := by
  apply Subtype.ext
  obtain ⟨p,hp⟩ := (boundaries R X).mkQ_surjective a.val
  rw [induced_val,induced_val,induced_val,← hp,push_mk,push_mk,push_mk]
  congr 1
  clear hp
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,hu,hv,map_add,map_add]
  | single p r => simp [pushEdges,ContinuousMap.comp_assoc]

def tracks (H : C(I × X,Y)) : (X →₀ R) →ₗ[R] ChainsMod R Y :=
  Finsupp.linearCombination R (fun x => edge R ⟨fun t => H (t,x),by fun_prop⟩)

lemma homotopy_square {f g : C(X,Y)} (H : C(I × X,Y))
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x)
    (p : C(I,X)) : edge R (g.comp p) - edge R (f.comp p) =
      tracks R H (boundary R X (generator R p)) := by
  let A : C(Triangle,Y) := ⟨fun z => H (z.val.1,p z.val.2),by fun_prop⟩
  let B : C(Triangle,Y) := ⟨fun z => H (z.val.2,p z.val.1),by fun_prop⟩
  have hl : A.comp front = f.comp p := ContinuousMap.ext fun s => h0 (p s)
  have hr : B.comp back = g.comp p := ContinuousMap.ext fun s => h1 (p s)
  have h := (triangle R A).trans (triangle R B).symm
  rw [hl,hr] at h
  simp only [boundary_generator,map_sub,tracks,Finsupp.linearCombination_single,one_smul]
  change _ = edge R (A.comp back) - edge R (B.comp front)
  rw [sub_eq_sub_iff_add_eq_add,add_comm,add_comm (edge R (A.comp back))]
  exact h.symm

/-- 连续同伦诱导相同线性映射。每一条边的误差只看两端点的轨迹，
在任意循环上恰好抵消。 -/
theorem induced_homotopy {f g : C(X,Y)} (H : C(I × X,Y))
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) :
    induced R f = induced R g := by
  have h (p : Edges R X) :
      pushChains R g ((boundaries R X).mkQ p) -
        pushChains R f ((boundaries R X).mkQ p) =
        tracks R H (boundary R X p) := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add,map_add,map_add,map_add,map_add,← hu,← hv]
      abel
    | single p r =>
      have he : Finsupp.single p r = r • generator R p := by
        simp [generator,Finsupp.smul_single]
      rw [he,map_smul,map_smul,map_smul,map_smul,map_smul,← smul_sub]
      congr 1
      rw [push_mk,push_mk,push_generator,push_generator]
      exact homotopy_square R H h0 h1 p
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  obtain ⟨p,hp,he⟩ := a.property
  have he' := h p
  rw [LinearMap.mem_ker.mp hp,map_zero,he] at he'
  exact (sub_eq_zero.mp he').symm

@[simp] theorem induced_const (y : Y) (a : H1 R X) :
    induced R (ContinuousMap.const X y) a = 0 := by
  have h (p : Edges R X) :
      pushChains R (ContinuousMap.const X y) ((boundaries R X).mkQ p) = 0 := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add,map_add,hu,hv,add_zero]
    | single p r =>
      have he : Finsupp.single p r = r • generator R p := by
        simp [generator,Finsupp.smul_single]
      rw [he,map_smul,map_smul]
      change r • pushChains R _ (edge R p) = _
      rw [push_edge]
      change r • edge R (ContinuousMap.const I y) = _
      rw [constant_edge,smul_zero]
  apply Subtype.ext
  obtain ⟨p,hp⟩ := (boundaries R X).mkQ_surjective a.val
  rw [induced_val,← hp,h]
  rfl

theorem induced_null {f : C(X,Y)} (y : Y) (H : C(I × X,Y))
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = y) : induced R f = 0 := by
  rw [induced_homotopy R (g := .const X y) H h0 h1]
  exact LinearMap.ext (induced_const R y)

end BKP.Singular
