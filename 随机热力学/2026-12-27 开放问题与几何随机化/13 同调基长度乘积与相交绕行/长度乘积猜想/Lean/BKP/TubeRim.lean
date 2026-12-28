module
public import BKP.TubeRate

/-!
# 弧长参数的切面领圈

对每条边界的正侧，纵向以一圈作为单位时间，横向取原曲面法向距离。
归一化的领圈仍为局部微分同胚，中心处的度量为 diag(周长²,1)。
-/

@[expose] public noncomputable section
open scoped Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

lemma DiffeoAt.compose {U : Strip → M} {z : Strip}
    (e : OpenPartialHomeomorph Strip Strip) (h : DiffeoAt U (e z))
    (hz : z ∈ e.source) (hs : ContDiffAt ℝ ∞ e z) (hi : ContDiffAt ℝ ∞ e.symm (e z)) :
    DiffeoAt (U ∘ e) z := by
  obtain ⟨hu,f,hf,he,hinv⟩ := h
  have hm : ContMDiffAt J₂ J₂ ∞ e z := contMDiffAt_iff_contDiffAt.mpr hs
  refine ⟨hu.comp z hm,e.trans f,⟨hz,hf⟩,he.comp_tendsto hm.continuousAt,?_⟩
  have h' : f.symm (U (e z)) = e z := by rw [he.self_of_nhds,f.left_inv hf]
  exact (contMDiffAt_iff_contDiffAt.mpr hi).comp_of_eq hinv h'

lemma DiffeoAt.precomp {U : Strip → M} {z : Strip} {G : Strip → Strip}
    (h : DiffeoAt U (G z)) (hs : ContDiffAt ℝ ∞ G z)
    (hi : Function.Injective (fderiv ℝ G z)) : DiffeoAt (U ∘ G) z := by
  let A := fderiv ℝ G z
  have hs' : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs')
  have hd : HasFDerivAt G (L : Strip →L[ℝ] Strip) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have h' := hs.hasStrictFDerivAt hd (by simp)
  let e := h'.toOpenPartialHomeomorph G
  have hm : z ∈ e.source := h'.mem_toOpenPartialHomeomorph_source
  apply DiffeoAt.compose e h hm hs
  apply e.contDiffAt_symm (f₀' := L) (e.map_source hm)
  · rw [e.left_inv hm]; exact hd
  · rw [e.left_inv hm]; exact hs

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

namespace System
variable (S : System A)

def turnMap (a : S.Side) (z : Strip) :=
  (S.param a.val.1 z.1,dir a.val.2 * z.2)

def rim (a : S.Side) : Strip → M := (S.band a.val.1).U ∘ S.turnMap a

def rate (i : ↥A) (s : ℝ) := S.circ i / velocity (run i.val.path) (S.param i s)

lemma rate_pos (i : ↥A) (s : ℝ) : 0 < S.rate i s :=
  div_pos (S.circ_pos _) (velocity_pos _ _)

lemma turn_deriv (a : S.Side) (z v : Strip) :
    fderiv ℝ (S.turnMap a) z v = (v.1 * S.rate a.val.1 z.1,dir a.val.2 * v.2) := by
  have hf := (S.param_deriv a.val.1 z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hg := (hasFDerivAt_snd (p := z) (𝕜 := ℝ)).const_smul (dir a.val.2)
  unfold turnMap
  have h := hf.prodMk hg
  change fderiv ℝ (fun w => ((S.param a.val.1 ∘ Prod.fst) w,(dir a.val.2 • (Prod.snd : Strip → ℝ)) w)) z v = _
  rw [h.fderiv]
  rfl

lemma turn_injective (a : S.Side) (z : Strip) :
    Function.Injective (fderiv ℝ (S.turnMap a) z) := by
  intro v w he
  rw [S.turn_deriv,S.turn_deriv] at he
  have hd : dir a.val.2 ≠ 0 := by
    rcases dir_sign a.val.2 with h | h <;> rw [h] <;> norm_num
  exact Prod.ext (mul_right_cancel₀ (S.rate_pos _ _).ne' (congrArg Prod.fst he))
    (mul_left_cancel₀ hd (congrArg Prod.snd he))

lemma rim_diffeo (a : S.Side) (z : Strip) (hz : |z.2| < S.width) :
    DiffeoAt (S.rim a) z := by
  have ht : |(S.turnMap a z).2| < (S.band a.val.1).width := by
    simp only [turnMap,abs_mul,sign_abs (dir_sign _),one_mul]
    exact hz.trans (S.small _)
  apply ((S.band a.val.1).diffeo _ ht).precomp _ (S.turn_injective a z)
  exact ((S.param_smooth _).contDiffAt.comp z contDiffAt_fst).prodMk
    (contDiffAt_const.mul contDiffAt_snd)

lemma rim_eq (a : S.Side) (s r : ℝ) :
    S.rim a (s,r) = S.sheet a (S.arg a.val.1 s,r) := by
  simp [rim,turnMap,sheet,arg,mul_div_cancel₀ _ (S.turns_pos _).ne']

lemma rim_axis (a : S.Side) (s : ℝ) :
    S.rim a (s,0) = run a.val.1.val.path (S.param a.val.1 s) := by
  simp [rim,turnMap,(S.band a.val.1).center]

lemma rim_periodic (a : S.Side) (r : ℝ) :
    Function.Periodic (fun t : ℝ => S.rim a (t,r)) 1 := by
  intro t
  change S.rim a (t+1,r) = S.rim a (t,r)
  rw [S.rim_eq,S.rim_eq,S.arg_add]
  exact S.sheet_periodic a r _

lemma rim_inside (a : S.Side) (s : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 S.width) :
    S.rim a (s,r) ∈ Seam.space A := by
  rw [S.rim_eq]
  exact S.sheet_inside _ _ hr

lemma rim_zone (a : S.Side) (s : ℝ) {r : ℝ} (hr : |r| < S.width) :
    S.rim a (s,r) ∈ S.zone a.val.1 := by
  rw [S.rim_eq]
  exact S.sheet_zone _ _ hr

lemma rim_unique_near {a b : S.Side} {s t r u : ℝ} (hs : |s-t| < 1)
    (hr : r ∈ Ioo 0 S.width) (hu : u ∈ Ioo 0 S.width)
    (he : S.rim a (s,r) = S.rim b (t,u)) : a = b ∧ s = t ∧ r = u := by
  rw [S.rim_eq,S.rim_eq] at he
  have ha := (S.sheet_unique hr hu he).1
  subst b
  have hh : |S.arg a.val.1 s - S.arg a.val.1 t| < 1 := by
    obtain ⟨hl,hu'⟩ := abs_lt.mp hs
    have h₁ := S.arg_mono a.val.1 (show t < s+1 by linarith)
    have h₂ := S.arg_mono a.val.1 (show s < t+1 by linarith)
    rw [S.arg_add] at h₁ h₂
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨_,h₁,h₂⟩ := S.sheet_unique_near hh hr hu he
  exact ⟨rfl,(S.arg_mono _).injective h₁,h₂⟩

lemma rim_onto {i : ↥A} (s r : ℝ) (hr : r ≠ 0) :
    ∃ a : S.Side, a.val.1 = i ∧ ∃ t : ℝ, S.rim a (t,|r|) = (S.band i).U (s,r) := by
  obtain ⟨a,ha,t,he⟩ := S.sheet_from_tube i s r hr
  obtain ⟨u,hu⟩ := S.arg_surj a.val.1 t
  exact ⟨a,ha,u,by rw [S.rim_eq,hu,he]⟩

end System

section Metric
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

lemma precomp_norm {U : Strip → M} {G : Strip → Strip} {z : Strip}
    (hg : DifferentiableAt ℝ G z) (hu : DiffeoAt U (G z)) (v : Strip) :
    ‖mfderiv J₂ J₀ (U ∘ G) z v‖ = ‖mfderiv J₂ J₀ U (G z) (fderiv ℝ G z v)‖ := by
  rw [mfderiv_comp z (hu.1.mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr hg),mfderiv_eq_fderiv]
  rfl

lemma Band.axis_norm {c : Seam.Loop M} (B : Band c) (s : ℝ) :
    ‖mfderiv J₂ J₀ B.U (s,0) (1,0)‖ = velocity (run c.path) s := by
  let G : ℝ → Strip := fun t => (t,0)
  have he : B.U ∘ G = run c.path := funext B.center
  have hg : HasDerivAt G (1,0) s := (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  have hu : DiffeoAt B.U (G s) := B.diffeo _ (by simp [G,B.pos])
  unfold velocity
  rw [← he,mfderiv_comp s (hu.1.mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt),
    mfderiv_eq_fderiv,hg.hasFDerivAt.fderiv]
  change ‖mfderiv J₂ J₀ B.U (s,0) (1,0)‖ =
    ‖mfderiv J₂ J₀ B.U (s,0) ((1:ℝ) • ((1,0) : Strip))‖
  rw [one_smul]

lemma Band.axis_square {c : Seam.Loop M} (B : Band c) (hn : Orthogonal B) (s : ℝ)
    (v : Strip) : ‖mfderiv J₂ J₀ B.U (s,0) v‖ ^ 2 =
      (v.1 * velocity (run c.path) s)^2 + v.2^2 := by
  let L := mfderiv J₂ J₀ B.U (s,0)
  have he : L v = v.1 • L (1,0) + v.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    apply congrArg L
    change v = v.1 • ((1,0):Strip) + v.2 • ((0,1):Strip)
    ext <;> simp
  change ‖L v‖ ^ 2 = _
  have ho : ⟪L (1,0),L (0,1)⟫ = 0 := (hn s).2
  have hn' : ‖L (0,1)‖ = 1 := (hn s).1
  have hs : ‖L (1,0)‖ = velocity (run c.path) s := B.axis_norm s
  rw [he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,norm_smul,
    norm_smul,hs,hn',Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,mul_one,sq_abs]
  ring

end Metric

namespace System
variable (S : System A)

theorem rim_square (h : S.Framed) (a : S.Side) (s : ℝ) (v : Strip) :
    ‖mfderiv J₂ J₀ (S.rim a) (s,0) v‖ ^ 2 = (v.1 * S.circ a.val.1)^2 + v.2^2 := by
  have he : S.turnMap a (s,0) = (S.param a.val.1 s,0) := by simp [turnMap]
  have ht : DiffeoAt (S.band a.val.1).U (S.turnMap a (s,0)) := by
    rw [he]
    exact (S.band _).diffeo _ (by simpa using (S.band a.val.1).pos)
  have hg : DifferentiableAt ℝ (S.turnMap a) (s,0) := by
    exact (((S.param_smooth _).contDiffAt.comp (s,(0:ℝ)) contDiffAt_fst).prodMk
      (contDiffAt_const.mul contDiffAt_snd)).differentiableAt (by simp)
  unfold rim
  rw [precomp_norm hg ht,he,(S.band _).axis_square (h _),S.turn_deriv]
  have hd : dir a.val.2 ^ 2 = 1 := by
    rcases dir_sign a.val.2 with h | h <;> rw [h] <;> norm_num
  simp only [rate,mul_assoc,div_mul_cancel₀ _ (velocity_pos _ _).ne',mul_pow,hd,one_mul]

end System
end BKP.Tube
