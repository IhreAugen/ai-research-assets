module

public import BKP.Packing
public import BKP.GraphPath
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public noncomputable section

namespace BKP
open Singular Module Set
open scoped ENNReal
open Classical

/-!
# 从网格图抽取一个秩恰为 q 的短图

在模奇异二维边界的链空间里选边。其边界张成空间的维数至多为顶点数，
其闭链部分恰好是完整的 H₁。因此在边向量中选任一极大独立子族，就同时选得
一片生成森林和额外 q 个独立的圈。这把引理 5 末段写成基抽取与秩零化度公式。
-/

variable {X : Type*} [MetricSpace X]

/-- 一维链的边界经模掉三角形边界下降。 -/
def endpoints (X : Type*) [MetricSpace X] :
    ChainsMod F₂ X →ₗ[F₂] (X →₀ F₂) :=
  (boundaries F₂ X).liftQ (boundary F₂ X) (cycles_contain_boundaries F₂ X)

theorem ker_endpoints : LinearMap.ker (endpoints X) = cyclesMod F₂ X :=
  Submodule.ker_liftQ _ _ _

theorem endpoints_edge {x y : X} (p : Path x y) :
    endpoints X (edge F₂ p.toContinuousMap) = Finsupp.single y 1 - Finsupp.single x 1 := by
  rw [edge, Submodule.mkQ_apply, endpoints, Submodule.liftQ_apply, boundary_generator]
  simp

def atPoint (x : X) : ChainsMod F₂ X →ₗ[F₂] F₂ :=
  (FunLike.evalLinearMap F₂ (X →₀ F₂) x).comp (endpoints X)

namespace Graph.Multi

variable {V E : Type*} [Fintype E] (G : Multi V E) (z : V → X)
  (p : ∀ e : E, Path (z (G.src e)) (z (G.dst e)))

theorem atPoint_pathMap (f : E → F₂) (x : X) :
    atPoint x (G.pathMap F₂ z p f) =
    ∑ e, f e * ((if x = z (G.dst e) then 1 else 0) -
      (if x = z (G.src e) then 1 else 0)) := by
  rw [pathMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, smul_eq_mul, atPoint, LinearMap.comp_apply, endpoints_edge]
  congr 1
  change (Finsupp.single (z (G.dst e)) (1 : F₂) - Finsupp.single (z (G.src e)) 1 : X →₀ F₂) x = _
  rw [sub_apply, Finsupp.single_apply, Finsupp.single_apply]

variable [DecidableEq V]

/-- 图关联映射取起点减终点，奇异链取终点减起点。 -/
theorem atVertex (hz : Function.Injective z) (f : E → F₂) (v : V) :
    atPoint (z v) (G.pathMap F₂ z p f) = -(G.incidence F₂ f v) := by
  rw [atPoint_pathMap]
  change _ = -(∑ e, f e * ((if G.src e = v then 1 else 0) - (if G.dst e = v then 1 else 0)))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [hz.eq_iff, ← mul_neg, neg_sub, eq_comm]

theorem in_cyclesMod_iff (hz : Function.Injective z) (f : E → F₂) :
    G.pathMap F₂ z p f ∈ cyclesMod F₂ X ↔ f ∈ G.cycles F₂ := by
  rw [← ker_endpoints, LinearMap.mem_ker, cycles, LinearMap.mem_ker]
  constructor
  · intro h
    ext v
    have he := G.atVertex z p hz f v
    rw [atPoint, LinearMap.comp_apply, h, map_zero] at he
    exact neg_eq_zero.mp he.symm
  · intro h
    ext x
    change atPoint x (G.pathMap F₂ z p f) = 0
    by_cases hx : x ∈ range z
    · obtain ⟨v, rfl⟩ := hx
      rw [atVertex _ _ _ hz, h]
      simp
    · have hne (v : V) : x ≠ z v := fun he => hx ⟨v, he.symm⟩
      rw [atPoint_pathMap]
      simp [hne]

/-- 图的闭链空间与曲面同调之间的几何映射。 -/
def toHomology (hz : Function.Injective z) : G.cycles F₂ →ₗ[F₂] H1 F₂ X :=
  LinearMap.codRestrict (cyclesMod F₂ X)
    ((G.pathMap F₂ z p).comp (G.cycles F₂).subtype)
    (fun f => (G.in_cyclesMod_iff z p hz f.val).mpr f.property)

theorem toHomology_apply (hz : Function.Injective z) (f : G.cycles F₂) :
    (G.toHomology z p hz f).val = G.pathMap F₂ z p f.val := rfl

variable (hz : Function.Injective z)
  (hind : LinearIndependent F₂ (fun e => edge F₂ (p e).toContinuousMap))
  (hspan : cyclesMod F₂ X ≤
    Submodule.span F₂ (range (fun e => edge F₂ (p e).toContinuousMap)))

include hind hspan in
/-- 独立边保证单射，保留原张成空间保证满射。 -/
theorem homology_bijective : Function.Bijective (G.toHomology z p hz) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f h
    have hu : ∑ e, f.val e • edge F₂ (p e).toContinuousMap = 0 :=
      congrArg Subtype.val h
    exact Subtype.ext (funext (Fintype.linearIndependent_iff.mp hind f.val hu))
  · intro v
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp (hspan v.property)
    have h : G.pathMap F₂ z p f = v.val := hf
    have hfc := (G.in_cyclesMod_iff z p hz f).mp (h.symm ▸ v.property)
    exact ⟨⟨f, hfc⟩, Subtype.ext h⟩

def homologyEquiv
    (hin : LinearIndependent F₂ (fun e => edge F₂ (p e).toContinuousMap))
    (hsp : cyclesMod F₂ X ≤
      Submodule.span F₂ (range (fun e => edge F₂ (p e).toContinuousMap))) :
    G.cycles F₂ ≃ₗ[F₂] H1 F₂ X :=
  LinearEquiv.ofBijective (G.toHomology z p hz) (G.homology_bijective z p hz hin hsp)

include hind hspan hz in
theorem core_card [Fintype V] :
    G.rank = modTwoRank X ∧ Fintype.card E ≤ Fintype.card V + modTwoRank X := by
  have he := (G.homologyEquiv z p hz hind hspan).finrank_eq
  change finrank F₂ (G.cycles F₂) = modTwoRank X at he
  refine ⟨(G.finrank_cycles F₂).symm.trans he, ?_⟩
  have h := (G.incidence F₂).finrank_range_add_finrank_ker
  rw [← cycles, he, finrank_pi] at h
  have hu := (LinearMap.range (G.incidence F₂)).finrank_le
  rw [finrank_pi] at hu
  omega

end Graph.Multi

/-- 真实闭路的模二同调基，总路径长度受限。 -/
def LoopBasisWithin (X : Type*) [MetricSpace X] (q : ℕ) (T : ℝ) : Prop :=
  ∃ (x : Fin q → X) (p : ∀ i, Path (x i) (x i)) (B : Basis (Fin q) F₂ (H1 F₂ X)),
    (∀ i, B i = loopClass F₂ (p i)) ∧ ∑ i, (p i).length ≤ ENNReal.ofReal T

theorem realize_core {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph.Multi V E) (z : V → X) (p : ∀ e, Path (z (G.src e)) (z (G.dst e)))
    (hz : Function.Injective z)
    (hind : LinearIndependent F₂ (fun e => edge F₂ (p e).toContinuousMap))
    (hspan : cyclesMod F₂ X ≤
      Submodule.span F₂ (range (fun e => edge F₂ (p e).toContinuousMap)))
    (hshort : ∀ e, (p e).length < ENNReal.ofReal (1/2))
    {q : ℕ} (hpos : 0 < q) (hq : modTwoRank X = q)
    {B : ℝ} (hcard : (Fintype.card V : ℝ) ≤ 32 * B) :
    LoopBasisWithin X q ((32 * B + q) * L q) := by
  obtain ⟨hgr, hn⟩ := G.core_card z p hz hind hspan
  subst q
  have hr : 0 < G.rank := hgr.symm ▸ hpos
  obtain ⟨Q, v, γ, hγ, hlen⟩ := G.realized_sum_basis F₂ z p
    (fun _ => 1/2) (fun _ => by norm_num) (fun e => (hshort e).le) hr
  rw [← hgr]
  refine ⟨z ∘ v, γ, Q.map (G.homologyEquiv z p hz hind hspan), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    rw [Basis.map_apply]
    exact (hγ i).symm
  · apply hlen.trans
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn' : (Fintype.card E : ℝ) ≤ (Fintype.card V : ℝ) + G.rank := by
      exact_mod_cast (show Fintype.card E ≤ Fintype.card V + G.rank from hgr.symm ▸ hn)
    change 2 * L G.rank * ((Fintype.card E : ℝ) * (1/2)) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hn' (L_pos hr).le,
      mul_le_mul_of_nonneg_right hcard (L_pos hr).le]

/-- 原稿式 (5) 从式 (6) 在基圈上的推论。唯一所用半径是 1/8。
输入不限于测地线，只要已有一组可求长闭路代表的基与相应小球面积下界即可。 -/
theorem core_from_balls [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (hi : Intrinsic X) (hs : UnitSystole X)
    {q : ℕ} (hq : 0 < q) (base : Fin q → X) (p : ∀ i, Path (base i) (base i))
    (hp : ∀ i, (p i).length ≠ ⊤)
    (B : Basis (Fin q) F₂ (H1 F₂ X)) (hB : ∀ i, B i = loopClass F₂ (p i))
    (hball : ∀ i, ∀ t : unitInterval, 1/32 ≤ μ.real (Metric.ball (p i t) (1/8))) :
    LoopBasisWithin X q ((32 * μ.real univ + q) * L q) := by
  obtain ⟨s, _, hn, hs'⟩ := packing_onto μ hi hs hq base p hp B hB hball
  let z : ↥s → X := fun x => x.val
  let w := netChain hi (z := z)
  obtain ⟨E, a, ha, hspan, hind⟩ := exists_linearIndependent' F₂ w
  let _ : Fintype E := Fintype.ofInjective a ha
  let G : Graph.Multi (↥s) E := ⟨fun e => (a e).val.1, fun e => (a e).val.2⟩
  let arcs : ∀ e, Path (z (G.src e)) (z (G.dst e)) := fun e => netArc hi (a e)
  have hdim : modTwoRank X = q := by
    unfold modTwoRank
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  have hf : cyclesMod F₂ X ≤ Submodule.span F₂ (range (w ∘ a)) := by
    rw [hspan]
    exact hs'
  exact realize_core G z arcs Subtype.val_injective hind hf
    (fun e => netArc_lt hi (a e)) hq hdim (by simpa using hn)

end BKP
