module
public import BKP.Calibration
public import BKP.Seams

/-!
# 管状坐标的接口

在展开的参数平面中，中心线按周期一遍历。绕行一次时横坐标同号表示
双侧，反号表示单侧。保留两侧所有宽度内点的局部光滑逆映射。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Rounding Manifold Bundle
namespace BKP.Tube
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

/-- 选择局部图，不要求 U 在整个展开带上单射。 -/
def DiffeoAt (U : ℝ × ℝ → M) (z : ℝ × ℝ) : Prop :=
  ContMDiffAt J₂ J₀ ∞ U z ∧
  ∃ e : OpenPartialHomeomorph (ℝ × ℝ) M, z ∈ e.source ∧
    U =ᶠ[𝓝 z] e ∧ ContMDiffAt J₀ J₂ ∞ e.symm (U z)

lemma DiffeoAt.injective {U : ℝ × ℝ → M} {z : ℝ × ℝ} (h : DiffeoAt U z) :
    Function.Injective (mfderiv J₂ J₀ U z) := by
  obtain ⟨hs,e,hz,he,hi⟩ := h
  have eq : e.symm ∘ U =ᶠ[𝓝 z] id := by
    filter_upwards [he,e.open_source.mem_nhds hz] with v hv hv'
    rw [Function.comp_apply,hv,e.left_inv hv']
    rfl
  have hcomp := mfderiv_comp z (hi.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have hleft : Function.LeftInverse (mfderiv J₀ J₂ e.symm (U z)) (mfderiv J₂ J₀ U z) := by
    intro v
    have h' := congr($hcomp v)
    rw [eq.mfderiv_eq,mfderiv_id] at h'
    exact h'.symm
  exact hleft.injective

structure Band (c : Seam.Loop M) where
  U : ℝ × ℝ → M
  sign : ℝ
  width : ℝ
  pos : 0 < width
  signs : sign = 1 ∨ sign = -1
  center : ∀ s : ℝ, U (s,0) = run c.path s
  period : ∀ s r : ℝ, |r| < width → U (s+1,r) = U (s,sign*r)
  diffeo : ∀ z : ℝ × ℝ, |z.2| < width → DiffeoAt U z
  distance : ∀ s r : ℝ, |r| < width → dist (run c.path s) (U (s,r)) = |r|
  unique : ∀ z w : ℝ × ℝ, |z.2| < width → |w.2| < width → |z.1-w.1| < 1 →
    U z = U w → z = w

namespace Band
variable {c : Seam.Loop M} (B : Band c)

lemma zero (s : I) : B.U (s,0) = c.path s := (B.center _).trans (run_eq c.path s)

lemma smooth (t : ℝ) : ContMDiffAt J₂ J₀ 1 B.U (t,0) :=
  (B.diffeo _ (by simpa using B.pos)).1.of_le (by simp)

lemma injective (t : ℝ) : Function.Injective (mfderiv J₂ J₀ B.U (t,0)) :=
  (B.diffeo _ (by simpa using B.pos)).injective

lemma avoid (s r : ℝ) (hr : r ≠ 0) (hd : |r| < B.width) : B.U (s,r) ∉ Seam.carrier c := by
  rintro ⟨t,ht⟩
  let w := AddCircle.equivIco (1:ℝ) s ((t:ℝ):Circle)
  have hw : (w.val:Circle) = ((t:ℝ):Circle) := AddCircle.coe_equivIco
  have he : B.U (w.val,0) = B.U (s,r) :=
    (B.center _).trans ((run_congr c.path hw).trans ((run_eq c.path t).trans ht))
  have hlt : |w.val - s| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr w.property.1)]
    linarith [w.property.2]
  exact hr (congrArg Prod.snd (B.unique _ _ (by simpa using B.pos) hd hlt he)).symm

lemma periodic_near (s : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), B.U (z.1+1,z.2) = B.U (z.1,B.sign*z.2) := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), |z.2| < B.width :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using B.pos))
  exact h.mono (fun z hz => B.period _ _ hz)

end Band

/-- 只规定中心截面的一阶度量，允许沿法向的导数在拼接处跳变。 -/
def Orthogonal [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    {c : Seam.Loop M} (B : Band c) : Prop :=
  ∀ s : ℝ, ‖mfderiv J₂ J₀ B.U (s,0) (0,1)‖ = 1 ∧
    ⟪mfderiv J₂ J₀ B.U (s,0) (1,0),mfderiv J₂ J₀ B.U (s,0) (0,1)⟫ = 0

end BKP.Tube
