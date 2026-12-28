module
public import BKP.Statement
public import BKP.Koszul
public import BKP.ExampleProjective

/-!
# 直接比较 Balacheff、Karam 与 Parlier 的三个原文编号

所据版本 arXiv:1810.08058 第 2、4、15、19 页。系数 F₂、正秩与正亏格、
常数的量词位置、自然对数、对所有闭连通黎曼曲面的量化均显式给出。
闭测地线满足 Levi-Civita 方程。反例不依赖该额外核对，直接排除任何正长度族。
-/

@[expose] public noncomputable section
namespace BKP.Original
open Manifold Bundle Set Filter Function unitInterval CovariantDerivative
open CanonicalSurface Simplex.MathlibHomology
open scoped ContDiff Bundle Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 90000
local notation "J" => 𝓘(ℝ, Plane)
local notation "R₁" => 𝓘(ℝ, ℝ)
attribute [local instance] GeodesicODE.cOne

section Curve
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 闭测地线具有光滑周期延拓。速度在整个周期内恒等于其长度。
    任一局部速度延拓沿曲线的协变导数由 Koszul.lean 的 zero_acceleration 控制。 -/
def Equation (c : ClosedGeodesic M) : Prop :=
  let u := Rounding.run c.path
  Function.Periodic u 1 ∧ (∀ s : I, u s = c.path s) ∧ ContMDiff R₁ J ∞ u ∧
    0 < c.len ∧ (∀ t, ‖mfderiv R₁ J u t 1‖ = c.len) ∧
    ∀ t : ℝ, ∃ X : ∀ z : M, TangentSpace J z,
      ContMDiffAt J (ModelWithCorners.prod J J) ∞ (fun z => (X z : TangentBundle J M)) (u t) ∧
      (∀ᶠ s in 𝓝 t, X (u s) = mfderiv R₁ J u s 1) ∧
      leviCivitaConnection J M X (u t) (mfderiv R₁ J u t 1) = 0

theorem equation (c : ClosedGeodesic M) : Equation c := by
  refine ⟨?_,Rounding.run_eq c.path,GeodesicODE.smooth c,c.len_pos,
    GeodesicODE.speed c,GeodesicODE.geodesic_equation c⟩
  intro x
  apply Rounding.run_congr
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

end Curve

/-- 给定秩范围、对数函数以及与曲面无关的常数。 -/
def LengthProduct (allowed : ℕ → Prop) (logarithm : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)],
    ∀ b : ℕ, betti M = b → 0 < b → allowed b →
    letI := metric M
    ∃ γ : Fin b → ClosedGeodesic M, (∀ i, Equation (γ i)) ∧
      (∃ B : Module.Basis (Fin b) (ZMod 2) (H (ZMod 2) M),
        ∀ i, B i = loop (ZMod 2) (γ i).path) ∧
      (∏ i, (γ i).path.length.toReal) ≤
        (C * logarithm b)^b * (area M / b)^((b:ℝ)/2)

theorem log_bound : LengthProduct (fun b => 2 ≤ b) (fun b => Real.log b) 185 := by
  intro M _ _ _ _ _ _ _ _ b hr _ hb
  let _ := metric M
  let _ := metric_is M
  obtain ⟨γ,hF,hℓ⟩ := Simplex.MathlibHomology.bkp_product hr hb
  exact ⟨γ,fun i => equation (γ i),hF,hℓ⟩

/-- 修正式中常数取 64/ln 2，自然对数为 ln(2b)，所有正秩统一适用。 -/
theorem all_ranks :
    ∃ C : ℝ, 0 < C ∧ LengthProduct (fun _ => True) (fun b => Real.log (2 * (b:ℝ))) C := by
  refine ⟨64 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)),?_⟩
  intro M _ _ _ _ _ _ _ _ b hr hb _
  let _ := metric M
  let _ := metric_is M
  obtain ⟨γ,hF,hℓ⟩ := Simplex.MathlibHomology.product_mod_two hr hb
  refine ⟨γ,fun i => equation (γ i),hF,?_⟩
  rw [show 64 / Real.log 2 * Real.log (2 * (b:ℝ)) = 64 * L b by unfold L; ring]
  exact hℓ

/-- 在正秩中，能用固定系数乘 ln b 的充要条件恰好是排除秩一。 -/
theorem exact_range (allowed : ℕ → Prop) :
    (∃ C : ℝ, 0 < C ∧ LengthProduct allowed (fun b => Real.log b) C) ↔ ¬ allowed 1 := by
  constructor
  · rintro ⟨C,_,h⟩ h1
    have he := (betti_eq ExampleProjective.X).trans ExampleProjective.rank_one
    obtain ⟨γ,_,_,hγ⟩ := h ExampleProjective.X 1 he one_pos h1
    let _ := metric ExampleProjective.X
    exact rank_one_obstruction C γ (by simp only [Nat.cast_one] at hγ; exact hγ)
  · intro h1
    refine ⟨185,by norm_num,?_⟩
    intro M _ _ _ _ _ _ _ _ b hr hb ha
    exact log_bound M b hr hb (by
      have h : b ≠ 1 := fun e => h1 (e ▸ ha)
      omega)

/-- 1.6 与 3.2 的印刷式（正秩，未排除一）为假。 -/
theorem printed_false :
    ¬ ∃ C : ℝ, 0 < C ∧ LengthProduct (fun _ => True) (fun b => Real.log b) C :=
  fun h => (exact_range _).mp h trivial

/-- 3.9。用 b=2g 识别正亏格。给任何定向，都可取有序对使整交数为正一。
    同一对的横截性和单位切向量另见 Statement.pair 及 bkp_unit_pair。 -/
def IntersectingPair (C : ℝ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)],
    Orientable M → ∀ g : ℕ, 0 < g → betti M = 2*g →
    letI := metric M
    letI := metric_is M
    Nonempty (Intersection.SignedVolume M) ∧
    ∀ V : Intersection.SignedVolume M, ∃ (c d : ClosedGeodesic M) (x : M),
      Equation c ∧ Equation d ∧ Pair.Simple c ∧ Pair.Simple d ∧
      range c.path ∩ range d.path = {x} ∧
      intersection V (loop ℤ c.path) (loop ℤ d.path) = 1 ∧
      c.path.length.toReal * d.path.length.toReal ≤
        (C * Real.log (2*(g:ℝ)))^2 * (area M / g)

theorem pair_bound : IntersectingPair 131 := by
  intro M _ _ _ _ _ _ _ _ ho g hg hr
  let _ := metric M
  let _ := metric_is M
  refine ⟨⟨Intersection.SignedVolume.choose ((orientable_iff M).mp ho)⟩,?_⟩
  intro V
  obtain ⟨c,d,x,_,_,_,_,hc,hd,hx,_,_,_,_,_,_,_,_,hz,_,hl⟩ :=
    bkp_unit_pair V hg ((betti_eq M).symm.trans hr)
  exact ⟨c,d,x,equation c,equation d,hc,hd,hx,(intersection_loops V c.path d.path).trans hz,hl⟩

theorem conjecture_3_9 : ∃ C : ℝ, 0 < C ∧ IntersectingPair C :=
  ⟨131,by norm_num,pair_bound⟩

end BKP.Original
