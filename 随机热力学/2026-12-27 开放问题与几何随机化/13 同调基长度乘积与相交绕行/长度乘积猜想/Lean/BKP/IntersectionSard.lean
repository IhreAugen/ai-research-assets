module

public import BKP.IntersectionBasis
public import BKP.Germ
public import BKP.LevelArcs
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# 对偶截面的正则值选择

沿曲面及有限条指定测地线同时选择正则值。用鼓包平方作扰动，使鼓包为零处的一阶数据保持不变。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Segments Singular Manifold Bundle MeasureTheory
open scoped Topology

open scoped Bundle ContDiff

namespace Transversal

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)


section Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {f g b : X → ℝ} {x : X}

local notation "K" => 𝓘(ℝ, E)

theorem derivative_eq (h : f =ᶠ[𝓝 x] g) : mvfderiv K f x = mvfderiv K g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

theorem unchanged (hf : MDifferentiableAt K L₁ f x)
    (hb : MDifferentiableAt K L₁ b x) (hz : b x = 0) (a : ℝ) :
    mvfderiv K (fun y => f y - a * (b y * b y)) x = mvfderiv K f x := by
  have hc : MDifferentiableAt K L₁ (fun _ : X => a) x := mdifferentiableAt_const
  change mvfderiv K (f - (fun _ : X => a) * (b*b)) x = _
  rw [mvfderiv_sub hf (hc.mul (hb.mul hb)),mvfderiv_mul hc (hb.mul hb),
    mvfderiv_mul hb hb,hz]
  simp [hz]

theorem perturbed (hf : MDifferentiableAt K L₁ f x)
    (hb : MDifferentiableAt K L₁ b x) (hn : b x ≠ 0) {a : ℝ}
    (hx : f x - a * (b x * b x) = 0)
    (hr : mvfderiv K (fun y => f y / (b y * b y)) x ≠ 0) :
    mvfderiv K (fun y => f y - a * (b y * b y)) x ≠ 0 := by
  let k := b*b
  let g := f / k
  have hk : MDifferentiableAt K L₁ k x := hb.mul hb
  have hn' : k x ≠ 0 := mul_ne_zero hn hn
  have hg : MDifferentiableAt K L₁ g x := hf.div hk hn'
  have hc : MDifferentiableAt K L₁ (fun _ : X => a) x := mdifferentiableAt_const
  have he : (fun y => f y - a * (b y * b y)) =ᶠ[𝓝 x] k * (g - fun _ => a) := by
    filter_upwards [hk.continuousAt.eventually_ne hn'] with y hy
    change f y - a * k y = k y * (f y / k y - a)
    field_simp
  have ha : g x - a = 0 := sub_eq_zero.mpr ((div_eq_iff hn').mpr (sub_eq_zero.mp hx))
  rw [derivative_eq he,mvfderiv_mul hk (hg.sub hc),mvfderiv_sub hg hc,
    mvfderiv_const,Pi.sub_apply,ha,zero_smul,add_zero,sub_zero]
  exact smul_ne_zero hn' hr

end Scalar

lemma line_deriv {g : ℝ → ℝ} {u : ℝ} (hd : DifferentiableAt ℝ g u) :
    mvfderiv L₁ g u ≠ 0 ↔ ∃ d ≠ (0 : ℝ), HasDerivAt g d u := by
  rw [mvfderiv_eq_fderiv]
  constructor
  · intro h
    refine ⟨deriv g u,?_,hd.hasDerivAt⟩
    intro he
    have hz := hd.hasDerivAt.hasFDerivAt.fderiv
    rw [he] at hz
    apply h
    rw [hz]
    ext
    simp
  · rintro ⟨d,hne,hd⟩ h
    apply hne
    have he := DFunLike.congr_fun h ((NormedSpace.fromTangentSpace u).symm 1)
    simpa [hd.hasFDerivAt.fderiv] using he

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]

/-- 局部函数也适用 Sard，只需在被考察的点处光滑。 -/
theorem surface_sard [SecondCountableTopology M] {S : Set M} {f : M → ℝ}
    (hf : ∀ x ∈ S, ContMDiffAt J L₁ ∞ f x) :
    ∀ᵐ a : ℝ, ∀ x ∈ S, f x = a → mvfderiv J f x ≠ 0 := by
  let Z := {x ∈ S | mvfderiv J f x = 0}
  have hz : volume (f '' Z) = 0 := by
    apply Sard.null_of_charts
    intro x
    apply Sard.plane (by simp [Plane])
    · intro u hu
      have he := (hf _ hu.2.1).comp u (Sard.chart_smooth x hu.1)
      exact (contMDiffAt_iff_contDiffAt.mp he).of_le (by simp)
    intro u hu
    have hm := mvfderiv_comp u ((hf _ hu.2.1).mdifferentiableAt (by simp))
      ((Sard.chart_smooth x hu.1).mdifferentiableAt (by simp))
    rw [hu.2.2,ContinuousLinearMap.zero_comp,mvfderiv_eq_fderiv] at hm
    ext v
    have hv := DFunLike.congr_fun hm ((NormedSpace.fromTangentSpace u).symm v)
    simpa using hv
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro a ha
  by_contra hn
  exact ha fun x hx he he' => hn ⟨x,⟨hx,he'⟩,he⟩


variable {κ : Type*} {G : κ → ℝ → M} {f g b : M → ℝ} {x : M}

/-- 在点 x 处既是曲面的正则点，也沿所有通过它的指定曲线正则。 -/
def Regular (G : κ → ℝ → M) (f : M → ℝ) (x : M) : Prop :=
  mvfderiv J f x ≠ 0 ∧ ∀ i t, G i t = x → mvfderiv L₁ (f ∘ G i) t ≠ 0

variable (hG : ∀ i t, MDifferentiableAt L₁ J (G i) t)

omit [IsManifold J ∞ M] in
include hG in
theorem Regular.congr (h : Regular G f x) (he : g =ᶠ[𝓝 x] f) : Regular G g x := by
  refine ⟨by rw [derivative_eq he]; exact h.1,?_⟩
  intro i t ht
  subst x
  rw [derivative_eq (he.comp_tendsto (hG i t).continuousAt.tendsto)]
  exact h.2 i t rfl

omit [IsManifold J ∞ M] in
include hG in
theorem Regular.unchanged (h : Regular G f x) (hf : ContMDiffAt J L₁ ∞ f x)
    (hb : ContMDiffAt J L₁ ∞ b x) (hz : b x = 0) (a : ℝ) :
    Regular G (fun y => f y - a * (b y * b y)) x := by
  have hf' := hf.mdifferentiableAt (by simp)
  have hb' := hb.mdifferentiableAt (by simp)
  refine ⟨by rw [Transversal.unchanged hf' hb' hz]; exact h.1,?_⟩
  intro i t ht
  subst x
  change mvfderiv L₁ (fun u => (f ∘ G i) u - a*((b ∘ G i) u * (b ∘ G i) u)) t ≠ 0
  rw [Transversal.unchanged (hf'.comp t (hG i t)) (hb'.comp t (hG i t)) hz]
  exact h.2 i t rfl

omit [IsManifold J ∞ M] in
include hG in
theorem Regular.perturbed (h : Regular G (fun y => f y / (b y * b y)) x)
    (hf : ContMDiffAt J L₁ ∞ f x) (hb : ContMDiffAt J L₁ ∞ b x) (hn : b x ≠ 0) {a : ℝ}
    (hx : f x - a * (b x * b x) = 0) :
    Regular G (fun y => f y - a * (b y * b y)) x := by
  have hf' := hf.mdifferentiableAt (by simp)
  have hb' := hb.mdifferentiableAt (by simp)
  refine ⟨Transversal.perturbed hf' hb' hn hx h.1,?_⟩
  intro i t ht
  subst x
  exact Transversal.perturbed (hf'.comp t (hG i t)) (hb'.comp t (hG i t)) hn hx (h.2 i t rfl)

include hG in
/-- 没有测度选择的附加假设，不要求被考察的子集可测。 -/
theorem simultaneous [SecondCountableTopology M] [Countable κ] {S : Set M}
    (hf : ∀ x ∈ S, ContMDiffAt J L₁ ∞ f x) :
    ∀ᵐ a : ℝ, ∀ x ∈ S, f x = a → Regular G f x := by
  have ht (i : κ) (t : ℝ) (h : G i t ∈ S) : DifferentiableAt ℝ (f ∘ G i) t :=
    (((hf _ h).mdifferentiableAt (by simp)).comp t (hG i t)).differentiableAt
  have hs : ∀ᵐ a : ℝ, ∀ i, Ball.RegularOn (f ∘ G i) a (G i ⁻¹' S) :=
    ae_all_iff.mpr fun i => Ball.ae_regularOn (ht i)
  filter_upwards [hs,surface_sard hf] with a ha hb y hy he
  refine ⟨hb y hy he,?_⟩
  intro i t het
  subst y
  obtain ⟨d,hd,hne⟩ := ha i t hy he
  exact (line_deriv (ht i t hy)).mpr ⟨d,hne,hd⟩

include hG in
theorem pick [SecondCountableTopology M] [Countable κ]
    (hf : ∀ x, b x ≠ 0 → ContMDiffAt J L₁ ∞ f x) (hb : ContMDiff J L₁ ∞ b) :
    ∃ a : ℝ, ∀ x, b x ≠ 0 → f x - a * (b x * b x) = 0 →
      Regular G (fun y => f y - a * (b y * b y)) x := by
  have hs (x : M) (hx : b x ≠ 0) :
      ContMDiffAt J L₁ ∞ (fun y => f y / (b y * b y)) x :=
    (hf _ hx).div₀ ((hb x).mul (hb x)) (mul_ne_zero hx hx)
  obtain ⟨a,ha⟩ := (simultaneous hG (S := {x | b x ≠ 0}) hs).exists
  refine ⟨a,fun x hx he => Regular.perturbed hG (ha x hx ?_) (hf x hx) (hb x) hx he⟩
  exact (div_eq_iff (mul_ne_zero hx hx)).mpr (sub_eq_zero.mp he)

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 指定闭测地线用实参数的周期延拓，保证 0、1 不是例外值。 -/
theorem run_mdiff (c : ClosedGeodesic M) (u : ℝ) :
    MDifferentiableAt L₁ J (Rounding.run c.path) u := by
  let z := AddCircle.equivIco (1:ℝ) 0 (u : AddCircle (1:ℝ))
  let s : I := ⟨z.val,z.property.1,by simpa using z.property.2.le⟩
  have hs : ((s : ℝ) : AddCircle (1:ℝ)) = (u : AddCircle (1:ℝ)) :=
    AddCircle.coe_equivIco (a := 0) (y := (u : AddCircle (1:ℝ)))
  let a : ℝ → ℝ := fun t => c.len * (t-u)
  have he : Rounding.run c.path = Pair.run c s 1 ∘ a := by
    funext t
    simp only [Rounding.run,Function.comp_apply,Pair.run,a,one_mul,
      mul_div_cancel_left₀ _ c.len_pos.ne',AddCircle.coe_add,hs,AddCircle.coe_sub,add_sub_cancel]
    rfl
  have hd : MDifferentiableAt L₁ J (Pair.run c s 1) (a u) := by
    rw [show a u = 0 from by simp [a]]
    exact (Diagonal.diagonal_C2 M).run_mdiff c s
  rw [he]
  exact hd.comp u (DifferentiableAt.mdifferentiableAt (by unfold a; fun_prop))

end Transversal

end BKP.Intersection
