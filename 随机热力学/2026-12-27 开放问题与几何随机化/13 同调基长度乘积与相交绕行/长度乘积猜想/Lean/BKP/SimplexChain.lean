module
public import BKP.Simplex
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# 与 Mathlib 奇异链复形逐项比较

在模范畴中取系数对象 R。Mathlib 的每阶奇异链是以单形为指标的 R 的余积。
以余积的包含映射送入各个单形，反向把各个分量送回相应的有限支撑函数。
这里对所有阶证明同构、边界公式与连续映射的自然性。
-/

@[expose] public noncomputable section
namespace BKP.Simplex.MathlibChain

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity Opposite
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 530000
universe u

variable (R : Type u) [CommRing R] (X Y : TopCat.{u}) {n : ℕ}

/-- Mathlib 奇异单纯集给出的链复形。 -/
abbrev complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)

abbrev group (n : ℕ) := (complex R X).X n

/-- 此处的复形就是奇异链函子在系数 R 和空间 X 上的值。 -/
theorem complex_eq :
    complex R X = ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj X :=
  rfl

abbrev index (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

def identify (n : ℕ) : index X n ≃ C(Delta n,X) := X.toSSetObjEquiv (op ⦋n⦌)

def insert (p : C(Delta n,X)) : ModuleCat.of R R ⟶ group R X n :=
  (TopCat.toSSet.obj X).ιChainComplex ((identify X n).symm p)

/-- 余积的每个分量都送到指定单形上，系数原封不动。 -/
def project (n : ℕ) : group R X n ⟶ ModuleCat.of R (Chain R X n) :=
  Sigma.desc (f := fun _ : index X n => ModuleCat.of R R)
    (fun x => ModuleCat.ofHom (Finsupp.lsingle (identify X n x)))

theorem insert_project (p : C(Delta n,X)) :
    insert R X p ≫ project R X n = ModuleCat.ofHom (Finsupp.lsingle p) := by
  unfold insert project SSet.ιChainComplex
  rw [Sigma.ι_comp_desc,Equiv.apply_symm_apply]

def decode (n : ℕ) : group R X n →ₗ[R] Chain R X n :=
  (project R X n).hom

theorem decode_insert (p : C(Delta n,X)) (r : R) :
    decode R X n ((insert R X p).hom r) = Finsupp.single p r :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (insert_project R X p)) r

def encode (n : ℕ) : Chain R X n →ₗ[R] group R X n :=
  Finsupp.linearCombination R fun p => (insert R X p).hom 1

theorem encode_single (p : C(Delta n,X)) (r : R) :
    encode R X n (Finsupp.single p r) = (insert R X p).hom r := by
  rw [encode,Finsupp.linearCombination_single,← map_smul,smul_eq_mul,mul_one]

theorem encode_simplex (p : C(Delta n,X)) :
    encode R X n (simplex R p) = (insert R X p).hom 1 := encode_single R X p 1

theorem decode_encode (n : ℕ) :
    (decode R X n).comp (encode R X n) = LinearMap.id := by
  apply chain_ext
  intro p
  rw [LinearMap.comp_apply,encode_simplex,decode_insert,LinearMap.id_apply]
  rfl

theorem encode_decode (n : ℕ) :
    (encode R X n).comp (decode R X n) = LinearMap.id := by
  have h : project R X n ≫ ModuleCat.ofHom (encode R X n) = 𝟙 (group R X n) := by
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := ModuleCat.of R R)
    intro x
    obtain ⟨p,rfl⟩ := (identify X n).symm.surjective x
    change insert R X p ≫ project R X n ≫ ModuleCat.ofHom (encode R X n) =
      insert R X p ≫ 𝟙 _
    rw [← Category.assoc,insert_project,Category.comp_id]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun r => encode_single R X p r
  exact congrArg ModuleCat.Hom.hom h

/-- 所有次数的链模同构。 -/
def equivalence (n : ℕ) : Chain R X n ≃ₗ[R] group R X n :=
  LinearEquiv.ofLinearMap (encode R X n) (decode R X n) (encode_decode R X n) (decode_encode R X n)

/-- Mathlib 的第 i 个面在重心坐标下正是预复合跳过 i 的余面。 -/
theorem identify_face (p : C(Delta (n+1),X)) (i : Fin (n+2)) :
    (TopCat.toSSet.obj X).δ i ((identify X (n+1)).symm p) =
      (identify X n).symm (p.comp (coface i)) := rfl

theorem insert_boundary (p : C(Delta (n+1),X)) :
    insert R X p ≫ (complex R X).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • insert R X (p.comp (coface i)) := by
  exact SSet.ιChainComplex_d _ _ ((identify X _).symm p)

/-- 逐项映射与 Mathlib 复形的边界交换，各次的正负号由同一个顶点顺序决定。 -/
theorem encode_boundary (c : Chain R X (n+1)) :
    encode R X n (boundary R X n c) = ((complex R X).d (n+1) n).hom (encode R X (n+1) c) := by
  suffices h : (encode R X n).comp (boundary R X n) =
      ((complex R X).d (n+1) n).hom.comp (encode R X (n+1)) from DFunLike.congr_fun h c
  apply chain_ext
  intro p
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (insert_boundary R X p)) (1 : R)
  simp only [ModuleCat.hom_comp,ModuleCat.hom_sum,ModuleCat.hom_zsmul,LinearMap.comp_apply,
    LinearMap.sum_apply,LinearMap.smul_apply] at h
  simp only [LinearMap.comp_apply,boundary,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_zsmul,face_simplex,encode_simplex]
  exact h.symm

def chainMap (f : C(X,Y)) : complex R X ⟶ complex R Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of R R)

theorem insert_natural (f : C(X,Y)) (p : C(Delta n,X)) :
    insert R X p ≫ (chainMap R X Y f).f n = insert R Y (f.comp p) :=
  SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of R R) ((identify X n).symm p)

theorem encode_natural (f : C(X,Y)) (c : Chain R X n) :
    encode R Y n (push R f n c) = ((chainMap R X Y f).f n).hom (encode R X n c) := by
  suffices h : (encode R Y n).comp (push R f n) =
      ((chainMap R X Y f).f n).hom.comp (encode R X n) from DFunLike.congr_fun h c
  apply chain_ext
  intro p
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_simplex,encode_simplex,encode_simplex]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (insert_natural R X Y f p)) 1).symm

theorem encode_injective (n : ℕ) : Function.Injective (encode R X n) :=
  (equivalence R X n).injective

theorem encode_surjective (n : ℕ) : Function.Surjective (encode R X n) :=
  (equivalence R X n).surjective

end BKP.Simplex.MathlibChain
