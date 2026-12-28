module
public import BKP.Segments
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# 展开稿引理 11 的光滑化

先在平面中只修补一个顶点较快的一侧。投影到一条固定直线上有严格的速度
下界，因此既没有自交，也不会产生停点。在曲面上把补丁放在局部径向坐标中。
拐角处理保留原基点和开集内的同调，长度误差按每个补丁实际宽度计算。
-/

@[expose] public noncomputable section
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace
open Set unitInterval Filter BKP.Singular BKP.Segments
namespace BKP.Rounding
variable {X : Type*} [MetricSpace X] {x y z : X}

namespace Bend

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {u v : T} {δ t : ℝ}

/-- u 为进入顶点时的速度，v 为离开时的速度。
    两者都有正投影，且离开的投影不小于进入的投影。 -/
def Forward (u v : T) : Prop := ∃ L : T →L[ℝ] ℝ, 0 < L u ∧ L u ≤ L v

/-- 若两条出射射线不同，选取合适的遍历方向后即可单侧修补。 -/
lemma orient (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ a : ℝ, 0 < a → -u ≠ a • v) : Forward u v ∨ Forward (-v) (-u) := by
  have hu' := norm_pos_iff.mpr hu
  have hv' := norm_pos_iff.mpr hv
  let A := ‖u‖⁻¹ • u
  let B := ‖v‖⁻¹ • v
  have na : ‖A‖ = 1 := by
    rw [show A = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu'),inv_mul_cancel₀ hu'.ne']
  have nb : ‖B‖ = 1 := by
    unfold B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv'),inv_mul_cancel₀ hv'.ne']
  have hn : A + B ≠ 0 := by
    intro h
    apply hne (‖u‖ / ‖v‖) (div_pos hu' hv')
    have he := congrArg (fun z : T => ‖u‖ • z) (neg_eq_of_add_eq_zero_right h)
    simpa only [A,B,smul_neg,smul_inv_smul₀ hu'.ne',smul_smul,div_eq_mul_inv] using he
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let L : T →L[ℝ] ℝ := innerSL ℝ (A+B)
  have ha : 0 < L A := by
    rw [norm_add_sq_real,na,nb] at hpos
    change 0 < ⟪A+B,A⟫
    rw [inner_add_left,real_inner_self_eq_norm_sq,na,real_inner_comm A B]
    linarith
  have hb : 0 < L B := by
    rw [norm_add_sq_real,na,nb] at hpos
    change 0 < ⟪A+B,B⟫
    rw [inner_add_left,real_inner_self_eq_norm_sq,nb]
    linarith
  have au : 0 < L u := by
    simpa only [← smul_eq_mul,← map_smul,A,smul_inv_smul₀ hu'.ne'] using mul_pos hu' ha
  have bv : 0 < L v := by
    simpa only [← smul_eq_mul,← map_smul,B,smul_inv_smul₀ hv'.ne'] using mul_pos hv' hb
  rcases le_total (L u) (L v) with h | h
  · exact .inl ⟨L,au,h⟩
  exact .inr ⟨-L,by simpa using bv,by simpa using h⟩

def amount (δ t : ℝ) : ℝ := t * Real.smoothTransition (2 * t / δ)

def profile (u v : T) (δ t : ℝ) := t • u + amount δ t • (v - u)

lemma amount_nonneg (hd : 0 < δ) (t : ℝ) : 0 ≤ amount δ t := by
  unfold amount
  rcases le_total 0 t with ht | ht
  · exact mul_nonneg ht (Real.smoothTransition.nonneg _)
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht) hd.le),mul_zero]

lemma amount_mono (hd : 0 < δ) : Monotone (amount δ) := by
  intro s t h
  rcases le_total 0 s with hs | hs
  · exact mul_le_mul h (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) hd.le)) (Real.smoothTransition.nonneg _)
      (hs.trans h)
  have h₀ : amount δ s = 0 := by
    unfold amount
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs) hd.le),mul_zero]
  exact h₀.trans_le (amount_nonneg hd t)

lemma amount_smooth (δ : ℝ) : ContDiff ℝ ∞ (amount δ) := by
  unfold amount
  fun_prop

lemma smooth (u v : T) (δ : ℝ) : ContDiff ℝ ∞ (profile u v δ) :=
  (contDiff_id.smul contDiff_const).add ((amount_smooth δ).smul contDiff_const)

lemma left (u v : T) (hd : 0 < δ) (h : t ≤ 0) : profile u v δ t = t • u := by
  rw [profile,amount,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hd.le),mul_zero,zero_smul,add_zero]

lemma right (u v : T) (hd : 0 < δ) (h : δ/2 ≤ t) : profile u v δ t = t • v := by
  rw [profile,amount,Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith)),
    mul_one,smul_sub,add_sub_cancel]

lemma injective (h : Forward u v) (hd : 0 < δ) : Function.Injective (profile u v δ) := by
  obtain ⟨L,h₁,h₂⟩ := h
  have hm : StrictMono (L ∘ profile u v δ) := by
    intro s t hst
    simp only [Function.comp_apply,profile,map_add,map_smul,map_sub,smul_eq_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hst h₁)
      (mul_le_mul_of_nonneg_right (amount_mono hd hst.le) (sub_nonneg.mpr h₂))
  exact Function.Injective.of_comp hm.injective

lemma regular (h : Forward u v) (hd : 0 < δ) (t : ℝ) :
    ∃ w ≠ (0:T), HasDerivAt (profile u v δ) w t := by
  have hf := ((amount_smooth δ).differentiable (by simp) t).hasDerivAt
  refine ⟨_,?_,((hasDerivAt_id' t).smul_const u).add (hf.smul_const (v-u))⟩
  obtain ⟨L,h₁,h₂⟩ := h
  intro he
  have he' := congrArg L he
  simp only [one_smul,map_add,map_smul,map_sub,smul_eq_mul,map_zero] at he'
  exact (add_pos_of_pos_of_nonneg h₁
    (mul_nonneg (amount_mono hd).deriv_nonneg (sub_nonneg.mpr h₂))).ne' he'

lemma scaling (u v : T) (hd : 0 < δ) (t : ℝ) :
    profile u v δ t = δ • profile u v 1 (t/δ) := by
  simp only [profile,amount,smul_add,smul_smul,div_one,← mul_div_assoc,← mul_assoc,
    mul_div_cancel₀ _ hd.ne']

/-- 缩放补丁宽度不改变速度上界。 -/
theorem uniform_lip (u v : T) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ > 0, ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
      dist (profile u v δ s) (profile u v δ t) ≤ K * |s-t| := by
  obtain ⟨K,hK⟩ := (smooth u v 1).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨K+1,by positivity,?_⟩
  intro δ hd s hs t ht
  have m (a : ℝ) (ha : a ∈ Icc 0 δ) : a/δ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 hd.le,(div_le_one hd).mpr ha.2⟩
  rw [scaling u v hd s,scaling u v hd t,dist_smul₀,Real.norm_eq_abs,abs_of_pos hd]
  apply le_trans (mul_le_mul_of_nonneg_left (hK.dist_le_mul _ (m s hs) _ (m t ht)) hd.le)
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hd,mul_left_comm,mul_div_cancel₀ _ hd.ne']
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end Bend

open Manifold Bundle
open scoped Bundle
local notation "J₀" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

/-- 采用局部坐标定义光滑浸入。要求坐标表达可任意次微分，且一阶速度非零。
    最后把这一条件施加在单射闭路的周期延拓上。 -/
def ImmersedAt (f : ℝ → M) (t : ℝ) : Prop :=
  ∃ x : M, f t ∈ (extChartAt J₀ x).source ∧ ContDiffAt ℝ ∞ (extChartAt J₀ x ∘ f) t ∧
    ∃ v ≠ (0:Plane), HasDerivAt (extChartAt J₀ x ∘ f) v t

lemma ImmersedAt.congr {f g : ℝ → M} {t : ℝ} (hf : ImmersedAt f t)
    (he : g =ᶠ[𝓝 t] f) : ImmersedAt g t := by
  obtain ⟨x,hx,hs,v,hv,hd⟩ := hf
  exact ⟨x,he.self_of_nhds.symm ▸ hx,hs.congr_of_eventuallyEq (he.fun_comp _),
    v,hv,hd.congr_of_eventuallyEq (he.fun_comp _)⟩

lemma ImmersedAt.comp {f : ℝ → M} {g : ℝ → ℝ} {t v : ℝ}
    (hf : ImmersedAt f (g t)) (hg : ContDiffAt ℝ ∞ g t) (hd : HasDerivAt g v t)
    (hv : v ≠ 0) : ImmersedAt (f ∘ g) t := by
  obtain ⟨x,hx,hs,w,hw,hf'⟩ := hf
  exact ⟨x,hx,hs.comp t hg,v • w,smul_ne_zero hv hw,hf'.scomp t hd⟩

/-- 用同一组条件在曲面本身或开集内工作。两条局部互逆、局部 Lipschitz、
    光滑浸入传递和最短段线性化将在下面全部从曲面条件推出。 -/
structure Normal (ι : X → M) (x : X) (T : Type*) [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] where
  enc : X → T
  dec : T → X
  zero : enc x = 0
  back : dec 0 = x
  cont : ContinuousAt enc x
  inv : ∀ᶠ z in 𝓝 x, dec (enc z) = z
  inv' : ∀ᶠ u in 𝓝 (0:T), enc (dec u) = u
  lip : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0:T), LipschitzOnWith K dec U
  reg : ∀ᶠ u in 𝓝 (0:T), ∀ (f : ℝ → T) (t : ℝ), f t = u →
    ContDiffAt ℝ ∞ f t → ∀ w ≠ (0:T), HasDerivAt f w t → ImmersedAt (ι ∘ dec ∘ f) t
  ratio : ∃ r > 0, ∀ a b : X, dist x a < r → dist x b < r → ∀ t ∈ Icc (0:ℝ) 1,
    dist x a = t * dist x b → dist a b = (1-t) * dist x b → enc a = t • enc b

/-- 只在对角线的邻域要求距离平方光滑，不对截迹处提出要求。
    这是 Segments 中二阶条件的光滑版本。 -/
def DiagonalSmooth (M : Type*) [MetricSpace M] [ChartedSpace Plane M] : Prop :=
  ∀ x : M, ∀ᶠ z in 𝓝 (extChartAt J₀ x x,extChartAt J₀ x x),
    ContDiffAt ℝ ∞ (Pair.squareDistance (extChartAt J₀ x).symm) z

lemma DiagonalSmooth.two (h : DiagonalSmooth M) : Pair.DiagonalC2 M :=
  fun x => (h x).self_of_nhds.of_le (by norm_num)

section Inverse
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

lemma inverse_regular {P : T → T} {u : T}
    (h : HasStrictFDerivAt P
      ((ContinuousLinearEquiv.refl ℝ T) : T →L[ℝ] T) u)
    (hs : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ ∞ P z) :
    let Q := h.localInverse P (ContinuousLinearEquiv.refl ℝ T) u
    ∀ᶠ a in 𝓝 (P u), ContDiffAt ℝ ∞ Q a ∧
      ∃ L : T ≃L[ℝ] T, HasFDerivAt Q (L : T →L[ℝ] T) a := by
  let e := h.toOpenPartialHomeomorph P
  have hu : P u ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target
  have hc : Tendsto e.symm (𝓝 (P u)) (𝓝 u) := by
    have hc := (e.continuousAt_symm hu).tendsto
    have he : e.symm (P u) = u := e.left_inv h.mem_toOpenPartialHomeomorph_source
    rwa [he] at hc
  have hinv : ∀ᶠ z in 𝓝 u, fderiv ℝ P z ∈
      range (ContinuousLinearEquiv.toContinuousLinearMap : (T ≃L[ℝ] T) → T →L[ℝ] T) := by
    apply (hs.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    apply ContinuousLinearEquiv.isOpen.eventually_mem
    exact ⟨_,h.hasFDerivAt.fderiv.symm⟩
  filter_upwards [hc.eventually hinv,hc.eventually hs,e.open_target.mem_nhds hu] with a ha hs' ha'
  obtain ⟨L,hL⟩ := ha
  have hd : HasFDerivAt e (L : T →L[ℝ] T) (e.symm a) := by
    rw [hL]
    exact (hs'.differentiableAt (by simp)).hasFDerivAt
  exact ⟨e.contDiffAt_symm ha' hd hs',L.symm,e.hasFDerivAt_symm ha' hd⟩

end Inverse

section Flatten
open Pair
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {D : X → T} {V : T → X}

theorem flatten (ι : X → M) (h : SmoothSquare D V x) (hl : LocalLower D x)
    (hs : ∀ᶠ z in 𝓝 (D x,D x), ContDiffAt ℝ ∞ (squareDistance V) z)
    (hL : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (D x), LipschitzOnWith K V U)
    (hR : ∀ᶠ u in 𝓝 (D x), ∀ (f : ℝ → T) (t : ℝ), f t = u →
      ContDiffAt ℝ ∞ f t → ∀ w ≠ (0:T), HasDerivAt f w t → ImmersedAt (ι ∘ V ∘ f) t) :
    Nonempty (Normal ι x T) := by
  have h₀ : V (D x) = x := h.left.self_of_nhds
  obtain ⟨r,hr,hb⟩ := hl 2 one_lt_two
  have hlow : ∀ᶠ z in 𝓝 (D x), dist z (D x) ≤ 2 * dist (V z) (V (D x)) := by
    have hnb : Metric.ball x r ∈ 𝓝 (V (D x)) := by rw [h₀]; exact Metric.ball_mem_nhds x hr
    filter_upwards [h.back.preimage_mem_nhds hnb,h.right] with z hz he
    have hb' := hb (V z) x hz (by simpa)
    rw [he] at hb'
    rwa [h₀]
  obtain ⟨W,hW⟩ := adapted_map h.smooth hlow
  let _ : CompleteSpace T := FiniteDimensional.completeSpace ℝ T
  let P : T → T := W ∘ radialMap V (D x)
  let Q := hW.localInverse P (ContinuousLinearEquiv.refl ℝ T) (D x)
  have hP : P (D x) = 0 := by simp [P,radialMap,momentum_self]
  have hQ : Q 0 = D x := by rw [← hP]; exact hW.localInverse_apply_image
  have hps : ∀ᶠ z in 𝓝 (D x), ContDiffAt ℝ ∞ P z := by
    have ht : Tendsto (fun z => (D x,z)) (𝓝 (D x)) (𝓝 (D x,D x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hs] with z hz
    have hm : ContDiffAt ℝ ∞ (momentum V) (D x,z) :=
      (hz.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
    exact W.contDiff.contDiffAt.comp z (hm.comp z (contDiffAt_const.prodMk contDiffAt_id))
  have hqs : ∀ᶠ a in 𝓝 (0:T), ContDiffAt ℝ ∞ Q a ∧
      ∃ L : T ≃L[ℝ] T, HasFDerivAt Q (L : T →L[ℝ] T) a := by
    rw [← hP]
    exact inverse_regular hW hps
  have hqt : Tendsto Q (𝓝 0) (𝓝 (D x)) := by
    have hq := hqs.self_of_nhds.1.continuousAt.tendsto
    rwa [hQ] at hq
  refine ⟨⟨P ∘ D,V ∘ Q,hP,by simp [hQ,h₀],hW.continuousAt.comp h.chart,?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [h.left,h.chart.tendsto.eventually hW.eventually_left_inverse] with z hz he
    change V (Q (P (D z))) = z
    rw [show Q (P (D z)) = _ from he,hz]
  · have hi : ∀ᶠ z in 𝓝 (0:T), P (Q z) = z := by
      rw [← hP]
      exact hW.eventually_right_inverse
    filter_upwards [hi,hqt.eventually h.right] with z hz he
    change P (D (V (Q z))) = z
    rw [he,hz]
  · obtain ⟨K,U,hU,hK⟩ := hL
    have hq1 : ContDiffAt ℝ 1 Q 0 := hqs.self_of_nhds.1.of_le (by simp)
    obtain ⟨J,U',hU',hJ⟩ := hq1.exists_lipschitzOnWith
    exact ⟨K*J,U' ∩ Q ⁻¹' U,inter_mem hU' (hqt hU),
      hK.comp (hJ.mono inter_subset_left) (fun _ hz => hz.2)⟩
  · filter_upwards [hqt.eventually hR,hqs] with u hu hu'
    intro f t he hc w hw hd
    subst u
    obtain ⟨hQ',L,hL'⟩ := hu'
    exact hu (Q ∘ f) t rfl (hQ'.comp t hc) (L w) (fun h' => hw (L.injective (h'.trans (map_zero L).symm)))
      (hL'.comp_hasDerivAt t hd)
  have ht : Tendsto (fun z => (D x,D z)) (𝓝 x) (𝓝 (D x,D x)) :=
    tendsto_const_nhds.prodMk_nhds h.chart.tendsto
  obtain ⟨ρ,hρ,he⟩ := Metric.eventually_nhds_iff.mp (h.left.and (ht.eventually hs))
  refine ⟨ρ,hρ,?_⟩
  intro a b ha hb' t ht' h₁ h₂
  obtain ⟨ea,da⟩ := he (show dist a x < ρ by rwa [dist_comm])
  obtain ⟨eb,db⟩ := he (show dist b x < ρ by rwa [dist_comm])
  have r' := Radial.momentum_ratio ht' (by rwa [h₀,ea,eb]) (by rwa [h₀,ea,eb])
    (da.differentiableAt (by simp)) (db.differentiableAt (by simp))
  simp only [P,Function.comp_apply,r',map_smul]

end Flatten

section Geometry
open Pair
variable [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

set_option backward.isDefEq.respectTransparency false in
/-- 把距离平方的局部光滑性和实际黎曼度量接到圆角坐标。 -/
theorem normal_surface (h : DiagonalSmooth M) (x : M) :
    Nonempty (Normal id x (TangentSpace J₀ x)) := by
  let _ := continuous_tensor (M := M)
  let T := TangentSpace J₀ x
  let L := (trivializationAt Plane (fun x : M => TangentSpace J₀ x) x).continuousLinearMapAt ℝ x
  let f := extChartAt J₀ x
  let V := f.symm ∘ L
  let D := tangentCoordinates x
  have hc (z : M) : L (D z) = f z := center_id x (f z)
  have hl : Tendsto L (𝓝 (D x)) (𝓝 (f x)) := by
    have ht := L.continuous.continuousAt (x := D x) |>.tendsto
    rwa [hc] at ht
  let A : T × T → Plane × Plane := fun z => (L z.1,L z.2)
  have hA : ContDiff ℝ ∞ A :=
    (L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
  have hAt : Tendsto A (𝓝 (D x,D x)) (𝓝 (f x,f x)) := by
    have ht := hA.continuous.continuousAt (x := (D x,D x)) |>.tendsto
    change Tendsto A _ (𝓝 (L (D x),L (D x))) at ht
    rwa [hc] at ht
  have hs : ∀ᶠ z in 𝓝 (D x,D x), ContDiffAt ℝ ∞ (squareDistance V) z := by
    filter_upwards [hAt.eventually (h x)] with z hz
    exact hz.comp _ hA.contDiffAt
  have hV : SmoothSquare D V x := by
    refine ⟨?_,?_,?_,?_,hs.self_of_nhds.of_le (by norm_num)⟩
    · have hf : ContinuousAt f x := continuousAt_extChartAt x
      exact (atCenter x).continuous.continuousAt.comp hf
    · have hv : ContinuousAt f.symm (L (D x)) := by rw [hc]; exact continuousAt_extChartAt_symm x
      exact hv.comp L.continuous.continuousAt
    · filter_upwards [extChartAt_source_mem_nhds («I» := J₀) x] with z hz
      change f.symm (L (D z)) = z
      rw [hc,f.left_inv hz]
    · filter_upwards [hl.eventually (extChartAt_target_mem_nhds («I» := J₀) x)] with z hz
      change atCenter x (f (f.symm (L z))) = z
      rw [f.right_inv hz]
      exact center_id' x z
  apply flatten id hV (local_lower x) hs
  · obtain ⟨r,hr,hup⟩ := local_upper x 2 one_lt_two
    have h₀ : V (D x) = x := hV.left.self_of_nhds
    have hn : Metric.ball x r ∈ 𝓝 (V (D x)) := by rw [h₀]; exact Metric.ball_mem_nhds _ hr
    let U := V ⁻¹' Metric.ball x r ∩ {u | D (V u) = u}
    refine ⟨2,U,inter_mem (hV.back.preimage_mem_nhds hn) hV.right,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have he := hup (V a) (V b) ha.1 hb.1
    change dist (V a) (V b) ≤ 2 * dist (D (V a)) (D (V b)) at he
    rw [show D (V a) = a from ha.2,show D (V b) = b from hb.2] at he
    simpa only [NNReal.coe_ofNat] using he
  have htarget : ∀ᶠ u in 𝓝 (D x), L u ∈ f.target :=
    hl.eventually (extChartAt_target_mem_nhds («I» := J₀) x)
  filter_upwards [eventually_eventually_nhds.mpr htarget] with a ha
  intro g t he hcg v hv hd
  have hL : L v ≠ 0 := by
    intro hh
    have h' : atCenter x (L v) = v := center_id' x v
    rw [hh,map_zero] at h'
    exact hv h'.symm
  subst a
  have heq : extChartAt J₀ x ∘ (id ∘ V ∘ g) =ᶠ[𝓝 t] L ∘ g := by
    filter_upwards [hcg.continuousAt.tendsto.eventually ha] with w hw
    exact f.right_inv hw
  exact ⟨x,f.map_target ha.self_of_nhds,
    (L.contDiff.contDiffAt.comp t hcg).congr_of_eventuallyEq heq,L v,hL,
    (L.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq heq⟩

end Geometry

namespace Normal
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {ι : X → M}

lemma continuous_dec (C : Normal ι x T) : ContinuousAt C.dec 0 := by
  obtain ⟨K,U,hU,hK⟩ := C.lip
  exact hK.continuousOn.continuousAt hU

lemma tendsto_dec (C : Normal ι x T) : Tendsto C.dec (𝓝 0) (𝓝 x) := by
  have h := C.continuous_dec.tendsto
  rwa [C.back] at h

/-- 把局部坐标缩到开集内。所有导数仍在原曲面的坐标中计算。 -/
theorem restrict {U : Set M} (hu : IsOpen U) (x : ↥U) (C : Normal id x.val T) :
    Nonempty (Normal (Subtype.val : ↥U → M) x T) := by
  classical
  let W (u : T) : ↥U := if h : C.dec u ∈ U then ⟨_,h⟩ else x
  have he : (Subtype.val : ↥U → M) ∘ W =ᶠ[𝓝 0] C.dec := by
    filter_upwards [C.tendsto_dec.eventually (hu.mem_nhds x.property)] with u hu'
    change (W u).val = _
    unfold W
    change C.dec u ∈ U at hu'
    rw [dite_eq_left hu']
  refine ⟨⟨C.enc ∘ Subtype.val,W,C.zero,Subtype.ext (he.self_of_nhds.trans C.back),
    C.cont.comp continuous_subtypeVal.continuousAt,?_,?_,?_,?_,?_⟩⟩
  · have ht : Tendsto (C.enc ∘ Subtype.val) (𝓝 x) (𝓝 0) := by
      have h := C.cont.tendsto
      rw [C.zero] at h
      exact h.comp continuous_subtypeVal.continuousAt
    filter_upwards [he.comp_tendsto ht,continuous_subtypeVal.continuousAt.eventually C.inv]
      with z hz hz'
    exact Subtype.ext (hz.trans hz')
  · filter_upwards [he,C.inv'] with u hu' hr
    exact (congrArg C.enc hu').trans hr
  · obtain ⟨K,V,hV,hK⟩ := C.lip
    refine ⟨K,V ∩ {u | (W u).val = C.dec u},inter_mem hV he,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Subtype.dist_eq,ha.2,hb.2]
    exact hK.dist_le_mul _ ha.1 _ hb.1
  · filter_upwards [C.reg,eventually_eventually_nhds.mpr he] with a hr ha
    intro f t hf hc v hv hd
    subst a
    exact (hr f t rfl hc v hv hd).congr
      (show (Subtype.val : ↥U → M) ∘ W ∘ f =ᶠ[𝓝 t] C.dec ∘ f from
        (show (Subtype.val : ↥U → M) ∘ W =ᶠ[𝓝 (f t)] C.dec from ha).comp_tendsto
          hc.continuousAt.tendsto)
  obtain ⟨r,hr,h⟩ := C.ratio
  exact ⟨r,hr,fun a b => h a.val b.val⟩

end Normal

/-! ## 采用周期延拓处理接缝 -/

abbrev Circle := AddCircle (1 : ℝ)

def loop (p : Path x x) : Circle → X := AddCircle.liftIco 1 0 p.extend

def run (p : Path x x) (a : ℝ) := loop p (a:Circle)

def Simple (p : Path x x) := Function.Injective (loop p)

variable {p q : Path x x} {a b s t : ℝ} {ι : X → M}

lemma loop_continuous (p : Path x x) : Continuous (loop p) :=
  AddCircle.liftIco_zero_continuous
    (p.extend_zero.trans p.extend_one.symm) p.extend.continuous.continuousOn

lemma run_continuous (p : Path x x) : Continuous (run p) :=
  (loop_continuous p).comp (AddCircle.continuous_mk' 1)

lemma run_eq (p : Path x x) (s : I) : run p s = p s := by
  rcases lt_or_eq_of_le s.property.2 with h | h
  · exact (AddCircle.liftIco_zero_coe_apply (f := p.extend)
      ⟨s.property.1,h⟩).trans (p.extend_apply s.property)
  have hs : s = 1 := Subtype.ext h
  unfold run
  rw [h,AddCircle.coe_period,hs,p.target]
  have h₀ := AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (x := 0)
    (f := p.extend) ⟨le_rfl,zero_lt_one⟩
  simpa [loop] using h₀.trans p.extend_zero

lemma run_extend (p : Path x x) (ha : a ∈ Icc (0:ℝ) 1) : run p a = p.extend a :=
  (run_eq p ⟨a,ha⟩).trans (p.extend_apply ha).symm

lemma run_congr (p : Path x x) (h : (a:Circle) = b) : run p a = run p b := congrArg (loop p) h

lemma run_shift (p : Path x x) (h : (a:Circle) = b) (t : ℝ) :
    run p (a+t) = run p (b+t) := by
  apply run_congr
  rw [AddCircle.coe_add,AddCircle.coe_add,h]

lemma run_mem (p : Path x x) (t : ℝ) : run p t ∈ range p := by
  obtain ⟨a,ha,he⟩ := AddCircle.eq_coe_Ico (t:Circle)
  exact ⟨⟨a,ha.1,ha.2.le⟩,(run_eq p ⟨a,ha.1,ha.2.le⟩).symm.trans (run_congr p he)⟩

lemma simple_iff : Simple p ↔ InjOn p (Ico (0:I) 1) := by
  constructor
  · intro h u hu v hv e
    have he := h ((run_eq p u).trans (e.trans (run_eq p v).symm))
    exact Subtype.ext (AddCircle.injOn_coe_Ico 1 0
      (show (u:ℝ) ∈ Ico 0 (0+1:ℝ) by rw [zero_add]; exact ⟨hu.1,hu.2⟩)
      (show (v:ℝ) ∈ Ico 0 (0+1:ℝ) by rw [zero_add]; exact ⟨hv.1,hv.2⟩) he)
  intro h u v e
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico u
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico v
  let i : I := ⟨s,hs.1,hs.2.le⟩
  let j : I := ⟨t,ht.1,ht.2.le⟩
  have hij := h (show i ∈ Ico (0:I) 1 from ⟨hs.1,hs.2⟩)
    (show j ∈ Ico (0:I) 1 from ⟨ht.1,ht.2⟩) ((run_eq p i).symm.trans (e.trans (run_eq p j)))
  exact congrArg (fun t : I => ((t:ℝ):Circle)) hij

lemma coe_short (h : |s-t| < 1) (he : (s:Circle) = t) : s = t := by
  apply AddCircle.injOn_coe_Ico 1 (min s t) _ _ he
  · exact ⟨min_le_left _ _,by rcases le_total s t with hs | hs
                              · rw [min_eq_left hs]; linarith
                              · rw [min_eq_right hs]; linarith [(abs_lt.mp h).2]⟩
  exact ⟨min_le_right _ _,by rcases le_total s t with hs | hs
                             · rw [min_eq_left hs]; linarith [(abs_lt.mp h).1]
                             · rw [min_eq_right hs]; linarith⟩

lemma run_reverse (p : Path x x) (s : ℝ) : run p.symm s = run p (-s) := by
  obtain ⟨t,ht,he⟩ := AddCircle.eq_coe_Ico (s:Circle)
  let u : I := ⟨t,ht.1,ht.2.le⟩
  have hu : ((u:ℝ):Circle) = (s:Circle) := he
  have hv : ((σ u : I) : ℝ) = 1 - (u:ℝ) := unitInterval.coe_symm_eq _
  calc
    _ = p.symm u := (run_congr p.symm hu.symm).trans (run_eq p.symm u)
    _ = run p (σ u) := (run_eq p (σ u)).symm
    _ = _ := run_congr p (by rw [hv,AddCircle.coe_sub,AddCircle.coe_period,hu,
      zero_sub,AddCircle.coe_neg])

lemma Simple.reverse (h : Simple p) : Simple p.symm := by
  intro u v e
  obtain ⟨s,_,rfl⟩ := AddCircle.eq_coe_Ico u
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico v
  change run p.symm s = run p.symm t at e
  rw [run_reverse,run_reverse] at e
  have he : ((-s:ℝ):Circle) = ((-t:ℝ):Circle) := h e
  rwa [AddCircle.coe_neg,AddCircle.coe_neg,neg_inj] at he

/-- 在一个点附近，整条单射闭路只能看到该点附近的参数。
    即使参数接缝也只需一次紧性论证。 -/
lemma Simple.isolate (h : Simple p) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ t, dist (run p t) (run p a) < ε →
      ∃ u : ℝ, |u| < r ∧ ((a+u : ℝ) : Circle) = (t:ℝ) := by
  let K := Icc (a-1/2) (a+1/2) ∩ (Ioo (a-r) (a+r))ᶜ
  have hc : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have ha : run p a ∉ run p '' K := by
    rintro ⟨t,⟨ht,ht'⟩,he⟩
    have te := coe_short (show |t-a| < 1 by
      rw [abs_lt]; constructor <;> linarith [ht.1,ht.2]) (h he)
    exact ht' (show t ∈ Ioo (a-r) (a+r) from ⟨by linarith,by linarith⟩)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp (hc.image (run_continuous p)).isClosed.isOpen_compl
    (run p a) ha
  refine ⟨ε,hε,?_⟩
  intro t ht
  let y := AddCircle.equivIco (1:ℝ) (a-1/2) (t:Circle)
  have hy : (y.val:Circle) = (t:Circle) := AddCircle.coe_equivIco
  have he : y.val ∈ Ioo (a-r) (a+r) := by
    by_contra hn
    exact hb (show run p t ∈ Metric.ball (run p a) ε from ht)
      ⟨y.val,⟨⟨y.property.1,by linarith [y.property.2]⟩,hn⟩,run_congr p hy⟩
  exact ⟨y.val-a,abs_lt.mpr ⟨by linarith [he.1],by linarith [he.2]⟩,
    by rw [add_sub_cancel,hy]⟩

/-- 时间 a 附近的局部参数表达。 -/
def view (p : Path x x) (a h : ℝ) := run p (a+h)

@[simp] lemma view_zero (p : Path x x) (a : ℝ) : view p a 0 = run p a := by simp [view]

lemma view_congr (p : Path x x) (h : (a:Circle) = b) : view p a = view p b :=
  funext (run_shift p h)

lemma view_reverse (p : Path x x) (a h : ℝ) : view p.symm a h = view p (-a) (-h) := by
  simp only [view,run_reverse,neg_add]

lemma Simple.view_inj (h : Simple p) (a : ℝ) (hst : |s-t| < 1)
    (he : view p a s = view p a t) : s = t := by
  apply coe_short hst
  have h' : ((a+s:ℝ):Circle) = ((a+t:ℝ):Circle) := h he
  rwa [AddCircle.coe_add,AddCircle.coe_add,add_right_inj] at h'

/-! ## 每个多边形顶点都有两条定速射线 -/

def Half (f : ℝ → X) : Prop :=
  ∃ r > 0, ∃ k : ℝ, ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
    dist (f s) (f t) = k * |s-t|

lemma Half.congr {f g : ℝ → X} (h : Half f) (he : g =ᶠ[𝓝 0] f) : Half g := by
  obtain ⟨r,hr,k,hk⟩ := h
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min r (δ/2),lt_min hr (by positivity),k,?_⟩
  have sel (s : ℝ) (hs : s ∈ Icc (0:ℝ) (min r (δ/2))) : g s = f s := by
    apply hδ'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact (hs.2.trans (min_le_right _ _)).trans_lt (by linarith)
  intro s hs t ht
  rw [sel s hs,sel t ht]
  exact hk s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩

lemma Polygonal_reverse {p : Path x y} (h : Polygonal p) : Polygonal p.symm := by
  induction h with
  | segment h => exact .segment h.symm
  | join _ _ hp hq => rw [Path.trans_symm]; exact .join hq hp

lemma half_after {p : Path x y} (h : Polygonal p) (ha : a ∈ Ico (0:ℝ) 1) :
    Half (fun t => p.extend (a+t)) := by
  induction h generalizing a with
  | @segment x y p hp =>
    refine ⟨1-a,sub_pos.mpr ha.2,dist x y,?_⟩
    intro s hs t ht
    have m (v : ℝ) (hv : v ∈ Icc (0:ℝ) (1-a)) : a+v ∈ Icc (0:ℝ) 1 :=
      ⟨add_nonneg ha.1 hv.1,by linarith [hv.2]⟩
    dsimp only
    rw [p.extend_apply (m s hs),p.extend_apply (m t ht),hp,Subtype.dist_eq,Real.dist_eq]
    simp only [add_sub_add_left_eq_sub]
  | @join x y z p q _ _ ih jh =>
    rcases lt_or_ge a (1/2) with h | h
    · obtain ⟨r,hr,k,hk⟩ := ih (show 2*a ∈ Ico (0:ℝ) 1 from
        ⟨mul_nonneg (by norm_num) ha.1,by linarith⟩)
      let d := min (r/2) (1/2-a)
      refine ⟨d,lt_min (by positivity) (by linarith),k*2,?_⟩
      have aux (w : ℝ) (hw : w ∈ Icc (0:ℝ) d) :
          2*w ∈ Icc (0:ℝ) r ∧ (p.trans q).extend (a+w) = p.extend (2*a + 2*w) := by
        obtain ⟨l,u⟩ := le_min_iff.mp hw.2
        refine ⟨⟨by linarith [hw.1],by linarith⟩,?_⟩
        rw [Path.extend_trans_of_le_half _ _ (by linarith : a+w ≤ 1/2),mul_add]
      intro s hs t ht
      dsimp only at hk ⊢
      rw [(aux s hs).2,(aux t ht).2,hk _ (aux s hs).1 _ (aux t ht).1,
        ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    obtain ⟨r,hr,k,hk⟩ := jh (show 2*a-1 ∈ Ico (0:ℝ) 1 from
      ⟨by linarith,by linarith [ha.2]⟩)
    refine ⟨r/2,by positivity,k*2,?_⟩
    have aux (w : ℝ) (hw : w ∈ Icc (0:ℝ) (r/2)) :
        2*w ∈ Icc (0:ℝ) r ∧ (p.trans q).extend (a+w) = q.extend (2*a-1 + 2*w) := by
      refine ⟨⟨by linarith [hw.1],by linarith [hw.2]⟩,?_⟩
      rw [Path.extend_trans_of_half_le _ _ (by linarith [hw.1] : 1/2 ≤ a+w),
        show 2*(a+w)-1 = 2*a-1 + 2*w by ring]
    intro s hs t ht
    dsimp only at hk ⊢
    rw [(aux s hs).2,(aux t ht).2,hk _ (aux s hs).1 _ (aux t ht).1,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]

lemma half_view (hp : Polygonal p) (a : ℝ) : Half (view p a) := by
  obtain ⟨b,hb,he⟩ := AddCircle.eq_coe_Ico (a:Circle)
  rw [← view_congr p he]
  obtain ⟨r,hr,k,hk⟩ := half_after hp hb
  refine ⟨min r (1-b),lt_min hr (sub_pos.mpr hb.2),k,?_⟩
  have aux (s : ℝ) (hs : s ∈ Icc (0:ℝ) (min r (1-b))) :
      view p b s = p.extend (b+s) := run_extend p
    ⟨add_nonneg hb.1 hs.1,by linarith [hs.2.trans (min_le_right _ _)]⟩
  intro s hs t ht
  rw [aux s hs,aux t ht]
  exact hk s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩

def Broken (f : ℝ → X) := Half f ∧ Half (fun s => f (-s))

lemma broken_view (hp : Polygonal p) (a : ℝ) : Broken (view p a) := by
  refine ⟨half_view hp a,?_⟩
  have h := half_view (Polygonal_reverse hp) (-a)
  exact h.congr (Eventually.of_forall fun s => by rw [view_reverse,neg_neg])

lemma Broken.reverse {f : ℝ → X} (h : Broken f) : Broken (fun s => f (-s)) :=
  ⟨h.2,by simpa using h.1⟩

lemma Broken.congr {f g : ℝ → X} (h : Broken f) (e : g =ᶠ[𝓝 0] f) : Broken g := by
  refine ⟨h.1.congr e,h.2.congr (e.comp_tendsto ?_)⟩
  simpa using (show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).neg

section Tangents
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {f : ℝ → X}

lemma Half.straight (h : Half f) (hf : ContinuousAt f 0) (he : f 0 = x)
    (hi : ∀ u : ℝ, 0 < u → u < 1 → f u ≠ x) (C : Normal ι x T) :
    ∃ v ≠ (0:T), ∃ r > 0, ∀ s ∈ Icc (0:ℝ) r, f s = C.dec (s • v) := by
  obtain ⟨r,hr,k,hk⟩ := h
  obtain ⟨ρ,hρ,ratio⟩ := C.ratio
  have ht := hf.tendsto
  rw [he] at ht
  obtain ⟨d,hd,hgood⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually C.inv).and (ht.eventually (Metric.ball_mem_nhds x hρ)))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (lt_min hr hd) (show (0:ℝ) < 1 by norm_num))
  obtain ⟨hbr,hbd⟩ := lt_min_iff.mp (hb'.trans_le (min_le_left _ _))
  have good (s : ℝ) (hs : s ∈ Icc (0:ℝ) b) :
      C.dec (C.enc (f s)) = f s ∧ dist x (f s) < ρ := by
    have hg := hgood (show dist s 0 < d by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt hbd)
    exact ⟨hg.1,(dist_comm _ _).trans_lt hg.2⟩
  have bb := right_mem_Icc.mpr hb.le
  have hbe : C.enc (f b) ≠ 0 := by
    intro h₀
    have h₁ := (good b bb).1
    rw [h₀,C.back] at h₁
    exact hi b hb (hb'.trans_le (min_le_right _ _)) h₁.symm
  have dx (s : ℝ) (hs : s ∈ Icc (0:ℝ) b) : dist x (f s) = k*s := by
    rw [← he,hk 0 (left_mem_Icc.mpr hr.le) s ⟨hs.1,hs.2.trans hbr.le⟩,
      zero_sub,abs_neg,abs_of_nonneg hs.1]
  refine ⟨b⁻¹ • C.enc (f b),smul_ne_zero (inv_ne_zero hb.ne') hbe,b,hb,?_⟩
  intro s hs
  have hr' : C.enc (f s) = (s/b) • C.enc (f b) := by
    apply ratio _ _ (good s hs).2 (good b bb).2 _
      ⟨div_nonneg hs.1 hb.le,(div_le_one hb).mpr hs.2⟩
    · rw [dx s hs,dx b bb]
      field_simp
    rw [hk s ⟨hs.1,hs.2.trans hbr.le⟩ b ⟨hb.le,hbr.le⟩,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs.2),dx b bb]
    field_simp
  rw [smul_smul,← div_eq_mul_inv,← hr',(good s hs).1]

/-- 左侧的速度按时间增加方向记号，故负参数时位置是 t • u。 -/
structure Corner (f : ℝ → X) (C : Normal ι x T) where
  u : T
  v : T
  r : ℝ
  pos : 0 < r
  incoming : u ≠ 0
  outgoing : v ≠ 0
  left : ∀ t ∈ Icc (-r) (0:ℝ), f t = C.dec (t • u)
  right : ∀ t ∈ Icc (0:ℝ) r, f t = C.dec (t • v)
  sep : ∀ a : ℝ, 0 < a → -u ≠ a • v

/-- 左右出射向量若相同到正比例，在更小时间上会直接产生二重点。 -/
lemma corner_exists (hp : Simple p) (C : Normal ι (run p a) T) (h : Broken (view p a)) :
    Nonempty (Corner (view p a) C) := by
  have hf : Continuous (view p a) := (run_continuous p).comp (continuous_const.add continuous_id)
  have hr (s : ℝ) (hs : 0 < s) (hs' : s < 1) : view p a s ≠ run p a := by
    intro he
    apply hs.ne'
    exact hp.view_inj a (by rwa [sub_zero,abs_of_pos hs]) (he.trans (view_zero _ _).symm)
  have hl (s : ℝ) (hs : 0 < s) (hs' : s < 1) : view p a (-s) ≠ run p a := by
    intro he
    have hh := hp.view_inj a (s := -s) (t := 0)
      (by rwa [sub_zero,abs_neg,abs_of_pos hs]) (he.trans (view_zero _ _).symm)
    linarith
  obtain ⟨v,hv,d,hd,hv'⟩ := h.1.straight hf.continuousAt (view_zero p a) hr C
  obtain ⟨w,hw,b,hb,hw'⟩ := h.2.straight (hf.comp continuous_neg).continuousAt
    (by simp) hl C
  refine ⟨⟨-w,v,min d b,lt_min hd hb,neg_ne_zero.mpr hw,hv,?_,?_,?_⟩⟩
  · intro t ht
    have hn : -t ∈ Icc (0:ℝ) b :=
      ⟨neg_nonneg.mpr ht.2, (neg_le.mp ht.1).trans (min_le_right _ _)⟩
    simpa only [neg_neg,neg_smul,smul_neg] using hw' (-t) hn
  · exact fun t ht => hv' t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  intro c hc he
  rw [neg_neg] at he
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (lt_min hb (div_pos hd hc))
    (one_div_pos.mpr (add_pos zero_lt_one hc)))
  obtain ⟨hsb,hsd⟩ := lt_min_iff.mp (hs'.trans_le (min_le_left _ _))
  have hsc := (lt_div_iff₀ hc).mp hsd
  have hst := (lt_div_iff₀ (add_pos zero_lt_one hc)).mp (hs'.trans_le (min_le_right _ _))
  have eq : view p a (-s) = view p a (s*c) := by
    have he' := hw' s ⟨hs.le,hsb.le⟩
    rw [he',hv' _ ⟨(mul_pos hs hc).le,hsc.le⟩,he,smul_smul]
  have hneq := hp.view_inj a (s := -s) (t := s*c) (by
    rw [abs_lt]; constructor <;> linarith [mul_pos hs hc]) eq
  linarith [mul_pos hs hc]

lemma Corner.reverse {C : Normal ι x T} (h : Corner f C) :
    ∃ H : Corner (fun t => f (-t)) C, H.u = -h.v ∧ H.v = -h.u := by
  refine ⟨⟨-h.v,-h.u,h.r,h.pos,neg_ne_zero.mpr h.outgoing,
    neg_ne_zero.mpr h.incoming,?_,?_,?_⟩,rfl,rfl⟩
  · intro t ht
    rw [h.right _ ⟨neg_nonneg.mpr ht.2,neg_le.mp ht.1⟩,neg_smul,smul_neg]
  · intro t ht
    rw [h.left _ ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩,neg_smul,smul_neg]
  intro c hc he
  rw [neg_neg] at he
  exact h.sep c⁻¹ (inv_pos.mpr hc) (by rw [he,inv_smul_smul₀ hc.ne'])

end Tangents

/-! ## 光滑点以外只有有限个待修补的几何点 -/

def Good (ι : X → M) (p : Path x x) (a : ℝ) : Prop :=
  ImmersedAt (ι ∘ view p a) 0

lemma Good.of_view (h : ImmersedAt (ι ∘ view p a) s) :
    Good ι p (a+s) := by
  let f : ℝ → ℝ := fun t => s+t
  have hf : f 0 = s := by simp [f]
  have h' : ImmersedAt (ι ∘ view p a) (f 0) := hf.symm ▸ h
  apply (h'.comp (show ContDiffAt ℝ ∞ f 0 by unfold f; fun_prop)
    ((hasDerivAt_id' (0:ℝ)).const_add s) one_ne_zero).congr
  exact Eventually.of_forall (fun t => by simp [view,f,add_assoc])

lemma Good.reverse (h : Good ι p (-a)) : Good ι p.symm a := by
  unfold Good at *
  have h' : ImmersedAt (ι ∘ view p (-a)) (-(0:ℝ)) := by simpa
  apply (h'.comp (show ContDiffAt ℝ ∞ (fun t : ℝ => -t) 0 by fun_prop)
    (hasDerivAt_id' (0:ℝ)).neg (by norm_num)).congr
  exact Eventually.of_forall fun t => by simp only [Function.comp_apply,view_reverse]

def Pending (ι : X → M) (p : Path x x) (F : Finset X) : Prop :=
  ∀ a : ℝ, Good ι p a ∨ (run p a ∈ F ∧ Broken (view p a))

lemma Pending.reverse {F : Finset X} (h : Pending ι p F) : Pending ι p.symm F := by
  intro a
  rcases h (-a) with h' | ⟨ha,h'⟩
  · exact .inl h'.reverse
  exact .inr ⟨by rwa [run_reverse],h'.reverse.congr
    (Eventually.of_forall (view_reverse p a))⟩

section Finite

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

lemma Normal.ray_regular {C : Normal ι y T} {v : T} (hv : v ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), ImmersedAt (ι ∘ C.dec ∘ (fun t : ℝ => t • v)) s := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).continuousAt
      (x := 0) |>.tendsto
  filter_upwards [ht.eventually C.reg] with s hs
  exact hs _ s rfl (by fun_prop) _ hv
    (by simpa using (hasDerivAt_id' s).smul_const v)

lemma Corner.regular_near {C : Normal ι y T} (H : Corner (view p a) C) :
    ∃ r > 0, ∀ t ∈ Metric.ball a r, t ≠ a → Good ι p t := by
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp
    ((Normal.ray_regular (C := C) H.incoming).and (Normal.ray_regular (C := C) H.outgoing))
  refine ⟨min d H.r,lt_min hd H.pos,?_⟩
  intro t ht ht'
  rw [Metric.mem_ball,Real.dist_eq] at ht
  let s := t-a
  have hs : s ≠ 0 := sub_ne_zero.mpr ht'
  have hsr : |s| < H.r := ht.trans_le (min_le_right _ _)
  have hh := he (show dist s 0 < d by
    rw [Real.dist_eq,sub_zero]; exact ht.trans_le (min_le_left _ _))
  suffices hx : Good ι p (a+s) by rwa [show a+s=t by unfold s; ring] at hx
  apply Good.of_view
  rcases lt_or_gt_of_ne hs with hs | hs
  · apply hh.1.congr
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hsr).1 hs] with u hu
    exact congrArg ι (H.left u (Ioo_subset_Icc_self hu))
  apply hh.2.congr
  filter_upwards [Ioo_mem_nhds hs (abs_lt.mp hsr).2] with u hu
  exact congrArg ι (H.right u (Ioo_subset_Icc_self hu))

/-- 使用紧参数区间选有限子覆盖。待处理点以几何位置记录，因此参数反向、
    跨接缝和选择新的起点都不改变点数。 -/
theorem finite_pending {T : X → Type*} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] (charts : ∀ x, Nonempty (Normal ι x (T x)))
    (hs : Simple p) (hp : Polygonal p) : ∃ F, Pending ι p F := by
  classical
  have ex (a : ℝ) : ∃ r > 0, ∀ t ∈ Metric.ball a r, t ≠ a → Good ι p t := by
    obtain ⟨C⟩ := charts (run p a)
    obtain ⟨H⟩ := corner_exists hs C (broken_view hp a)
    exact H.regular_near
  choose r hr he using ex
  obtain ⟨s,hs'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_finite_subcover
    (fun t => Metric.ball t (r t)) (fun _ => Metric.isOpen_ball)
    (fun t _ => mem_iUnion.mpr ⟨t,Metric.mem_ball_self (hr t)⟩)
  refine ⟨s.image (run p),?_⟩
  intro t
  obtain ⟨u,hu,hut⟩ := AddCircle.eq_coe_Ico (t:Circle)
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hs' (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1,hu.2.le⟩))
  obtain ⟨ha',hua⟩ := mem_iUnion.mp ha
  by_cases eq : u = a
  · subst a
    exact .inr ⟨Finset.mem_image.mpr ⟨u,ha',run_congr p hut⟩,broken_view hp t⟩
  left
  unfold Good
  rw [← view_congr p hut]
  exact he a u hua eq

end Finite

/-! ## 局部圆角的定量控制 -/

variable {r δ K τ : ℝ} {g : ℝ → X}

/-- 补丁仅影响 [0,δ]。更大区间 (-r,r) 上的单射性与正则性也一并保留。 -/
structure Patch (ι : X → M) (p : Path x x) (a r δ K : ℝ) (g : ℝ → X) : Prop where
  pos : 0 < δ
  inside : δ < r
  small : r < 1/2
  room : a + δ < 1
  start : 0 ≤ a
  lip : ∀ s ∈ Icc (0:ℝ) δ, ∀ t ∈ Icc (0:ℝ) δ, dist (g s) (g t) ≤ K * |s-t|
  continuous : ContinuousOn g (Ioo (-r) r)
  regular : ∀ t ∈ Ioo (-r) r, ImmersedAt (ι ∘ g) t
  agree : ∀ t ∈ Ioo (-r) r, (t ≤ 0 ∨ δ/2 ≤ t) → g t = view p a t
  inj : InjOn g (Ioo (-r) r)
  isolated : ∀ t ∈ Icc (0:ℝ) δ, ∀ w, g t = run p w →
    ∃ u : ℝ, |u| < r ∧ ((a+u:ℝ):Circle) = (w:ℝ)

namespace Patch
variable (h : Patch ι p a r δ K g)

lemma rpos (h : Patch ι p a r δ K g) : 0 < r := h.pos.trans h.inside

lemma inner (h : Patch ι p a r δ K g) : Icc (0:ℝ) δ ⊆ Ioo (-r) r :=
  Icc_subset_Ioo (neg_neg_of_pos h.rpos) h.inside

lemma zero (h : Patch ι p a r δ K g) : g 0 = run p a := by
  rw [h.agree 0 (h.inner (left_mem_Icc.mpr h.pos.le)) (.inl le_rfl),view_zero]

lemma finish (h : Patch ι p a r δ K g) : g δ = run p (a+δ) :=
  h.agree δ (h.inner (right_mem_Icc.mpr h.pos.le)) (.inr (half_le_self h.pos.le))

end Patch

section Construct
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {C : Normal ι y T}

lemma Bend.size (u v : T) (δ s : ℝ) :
    ‖Bend.profile u v δ s‖ ≤ |s| * (‖u‖+‖v-u‖) := by
  apply le_trans (norm_add_le _ _)
  rw [Bend.amount,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.smoothTransition.nonneg _),mul_add]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
    (Real.smoothTransition.le_one _)) (norm_nonneg _)

/-- 给定任意正的参数宽度上界 η 和长度上界 τ，可同时满足两项要求。
    与原图其余部分的分离由单射闭路的紧性决定。 -/
theorem make_patch (hp : Simple p) (ha : a ∈ Ico (0:ℝ) 1)
    (H : Corner (view p a) C) (hf : Bend.Forward H.u H.v)
    {η τ : ℝ} (he : 0 < η) (ht : 0 < τ) :
    ∃ r δ K g, Patch ι p a r δ K g ∧ δ < η ∧ 0 < K ∧ K * δ < τ := by
  obtain ⟨L,U,hU,hL⟩ := C.lip
  obtain ⟨ρ,hρ,hu⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (0:T), z ∈ U from hU).and (C.inv'.and C.reg))
  obtain ⟨B,hB,hb⟩ := Bend.uniform_lip H.u H.v
  let K := (L:ℝ) * B + 1
  have hk : 0 < K := by unfold K; positivity
  let J := ‖H.u‖ + ‖H.v-H.u‖
  have hj : 0 < J := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr H.incoming) (norm_nonneg _)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (lt_min H.pos (div_pos hρ hj))
    (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨hrr,hrρ⟩ := lt_min_iff.mp (hr'.trans_le (min_le_left _ _))
  obtain ⟨ε,hε,hiso⟩ := hp.isolate a hr
  have hgood : 0 < min (min r η) (min (1-a) (min (ε/K) (τ/K))) :=
    lt_min (lt_min hr he) (lt_min (sub_pos.mpr ha.2) (lt_min (div_pos hε hk) (div_pos ht hk)))
  obtain ⟨δ,hd,hd'⟩ := exists_between hgood
  obtain ⟨hdr,hde⟩ := lt_min_iff.mp (hd'.trans_le (min_le_left _ _))
  obtain ⟨hda,hdd⟩ := lt_min_iff.mp (hd'.trans_le (min_le_right _ _))
  obtain ⟨hdε,hdτ⟩ := lt_min_iff.mp hdd
  let f := Bend.profile H.u H.v δ
  let g := C.dec ∘ f
  have hsmall (s : ℝ) (hs : s ∈ Ioo (-r) r) : dist (f s) 0 < ρ := by
    rw [dist_zero_right]
    exact (Bend.size _ _ _ _).trans_lt ((mul_lt_mul_of_pos_right (abs_lt.mpr hs) hj).trans
      ((lt_div_iff₀ hj).mp hrρ))
  have hm : MapsTo f (Ioo (-r) r) U := fun s hs => (hu (hsmall s hs)).1
  have hin : Icc (0:ℝ) δ ⊆ Ioo (-r) r := Icc_subset_Ioo (neg_neg_of_pos hr) hdr
  have h₀ : g 0 = run p a := by
    have hh := H.right 0 (left_mem_Icc.mpr H.pos.le)
    rw [view_zero] at hh
    exact (congrArg C.dec (Bend.left H.u H.v hd le_rfl)).trans
      (by simpa only [zero_smul] using hh.symm)
  have hlip (s : ℝ) (hs : s ∈ Icc (0:ℝ) δ) (t : ℝ) (ht' : t ∈ Icc (0:ℝ) δ) :
      dist (g s) (g t) ≤ K * |s-t| := by
    apply (hL.dist_le_mul _ (hm (hin hs)) _ (hm (hin ht'))).trans
    apply le_trans (mul_le_mul_of_nonneg_left (hb δ hd s hs t ht') L.coe_nonneg)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (abs_nonneg _)
  refine ⟨r,δ,K,g,⟨hd,hdr,hr'.trans_le (min_le_right _ _),by linarith,ha.1,hlip,
    hL.continuousOn.comp (Bend.smooth _ _ _).continuous.continuousOn hm,?_,?_,?_,?_⟩,
    hde,hk,(mul_comm _ _).trans_lt ((lt_div_iff₀ hk).mp hdτ)⟩
  · intro t ht'
    obtain ⟨v,hv,dv⟩ := Bend.regular hf hd t
    exact (hu (hsmall _ ht')).2.2 f t rfl (Bend.smooth _ _ _).contDiffAt v hv dv
  · intro t ht' hc
    change C.dec (Bend.profile H.u H.v δ t) = _
    rcases hc with hc | hc
    · rw [Bend.left _ _ hd hc]
      exact (H.left t ⟨by linarith [ht'.1],hc⟩).symm
    rw [Bend.right _ _ hd hc]
    exact (H.right t ⟨by linarith,ht'.2.le.trans hrr.le⟩).symm
  · intro s hs t ht' eq
    apply Bend.injective hf hd
    exact (hu (hsmall _ hs)).2.1.symm.trans
      ((congrArg C.enc eq).trans (hu (hsmall _ ht')).2.1)
  intro t ht' w hw
  apply hiso
  rw [← hw,← h₀]
  have hl := hlip t ht' 0 (left_mem_Icc.mpr hd.le)
  rw [sub_zero,abs_of_nonneg ht'.1] at hl
  exact hl.trans_lt ((mul_le_mul_of_nonneg_left ht'.2 hk.le).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hk).mp hdε)))

end Construct

/-! ## 拼接为一条单射闭路 -/

/-- 在参数区间中替换一段。用闭区间和开区间的补集表示，端点同时满足两条等式。 -/
structure Changed (p q : Path x x) (a δ : ℝ) (g : ℝ → X) : Prop where
  inside : ∀ i : I, (i:ℝ) ∈ Icc a (a+δ) → q i = g ((i:ℝ)-a)
  outside : ∀ i : I, (i:ℝ) ∉ Ioo a (a+δ) → q i = p i

theorem Patch.change (h : Patch ι p a r δ K g) :
    ∃ q : Path x x, Changed p q a δ g := by
  let f (i : I) := if (i:ℝ) ∈ Icc a (a+δ) then g ((i:ℝ)-a) else p i
  have hin (i : I) (hi : (i:ℝ) ∈ Icc a (a+δ)) : f i = g ((i:ℝ)-a) :=
    ite_eq_left hi
  have hout (i : I) (hi : (i:ℝ) ∉ Ioo a (a+δ)) : f i = p i := by
    by_cases he : (i:ℝ) ∈ Icc a (a+δ)
    · rw [hin i he,← run_eq p i]
      rcases eq_or_lt_of_le he.1 with hi' | hi'
      · rw [← hi',sub_self,h.zero]
      have ht : (i:ℝ) = a+δ := eq_of_le_of_not_lt he.2 (fun ht => hi ⟨hi',ht⟩)
      rw [ht,add_sub_cancel_left,h.finish]
    exact ite_eq_right he
  have hc : Continuous f := by
    let A := (Subtype.val : I → ℝ) ⁻¹' Icc a (a+δ)
    let B := ((Subtype.val : I → ℝ) ⁻¹' Ioo a (a+δ))ᶜ
    have hA : ContinuousOn f A := by
      apply (h.continuous.comp
        (show ContinuousOn (fun i : I => (i:ℝ) - a) A by fun_prop) ?_).congr
      · exact fun i h' => hin i h'
      intro i h'
      change (i:ℝ) ∈ Icc a (a+δ) at h'
      exact h.inner ⟨sub_nonneg.mpr h'.1,by linarith [h'.2]⟩
    have hB : ContinuousOn f B := p.continuous.continuousOn.congr (fun i h' => hout i h')
    have hu : A ∪ B = univ := eq_univ_of_forall fun i => by
      by_cases hi : (i:ℝ) ∈ Ioo a (a+δ)
      · exact .inl (Ioo_subset_Icc_self hi)
      exact .inr hi
    apply continuousOn_univ.mp
    rw [← hu]
    exact hA.union_of_isClosed hB (isClosed_Icc.preimage continuous_subtypeVal)
      (isOpen_Ioo.preimage continuous_subtypeVal).isClosed_compl
  have h₀ : f 0 = x := (hout 0 (fun hi => h.start.not_gt hi.1)).trans p.source
  have h₁ : f 1 = x := (hout 1 (fun hi => h.room.not_gt hi.2)).trans p.target
  exact ⟨⟨⟨f,hc⟩,h₀,h₁⟩,hin,hout⟩

namespace Changed

lemma run_cases (c : Changed p q a δ g) (w : ℝ) :
    run q w = run p w ∨ ∃ s ∈ Icc (0:ℝ) δ,
      ((a+s:ℝ):Circle) = (w:ℝ) ∧ run q w = g s := by
  obtain ⟨u,hu,he⟩ := AddCircle.eq_coe_Ico (w:Circle)
  let i : I := ⟨u,hu.1,hu.2.le⟩
  have hq : run q w = q i := (run_congr q he.symm).trans (run_eq q i)
  by_cases hi : u ∈ Ioo a (a+δ)
  · exact .inr ⟨u-a,⟨sub_nonneg.mpr hi.1.le,by linarith [hi.2]⟩,
      by rwa [add_sub_cancel],hq.trans (c.inside i (Ioo_subset_Icc_self hi))⟩
  exact .inl (hq.trans ((c.outside i hi).trans ((run_eq p i).symm.trans (run_congr p he))))

lemma at_time (c : Changed p q a δ g) (h : Patch ι p a r δ K g)
    (hs : s ∈ Icc (0:ℝ) δ) : view q a s = g s := by
  let i : I := ⟨a+s,add_nonneg h.start hs.1,(add_le_add_right hs.2 a).trans h.room.le⟩
  have hi : (i:ℝ) ∈ Icc a (a+δ) := ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 a⟩
  exact (run_eq q i).trans ((c.inside i hi).trans (congrArg g (add_sub_cancel_left a s)))

lemma local_eq (c : Changed p q a δ g) (h : Patch ι p a r δ K g) :
    EqOn (view q a) g (Ioo (-r) r) := by
  intro s hs
  by_cases hc : s ∈ Icc (0:ℝ) δ
  · exact c.at_time h hc
  rcases c.run_cases (a+s) with he | ⟨t,ht,ht',he⟩
  · apply he.trans
    apply (h.agree s hs _).symm
    rcases le_total s 0 with hs | hs
    · exact .inl hs
    exact .inr ((half_le_self h.pos.le).trans (le_of_not_ge fun h' => hc ⟨hs,h'⟩))
  have hts : a+t = a+s := coe_short (by
    rw [abs_lt]
    constructor <;> linarith [hs.1,hs.2,(h.inner ht).1,(h.inner ht).2,h.small]) ht'
  exact he.trans (congrArg g (add_left_cancel hts))

/-- 检查新弧与整条闭路的交点，不限于两个相邻的原边。 -/
lemma simple (c : Changed p q a δ g) (h : Patch ι p a r δ K g) (hs : Simple p) :
    Simple q := by
  have unique (s : ℝ) (hs' : s ∈ Icc (0:ℝ) δ) (w : ℝ) (he : g s = run q w) :
      ((a+s:ℝ):Circle) = (w:ℝ) := by
    rcases c.run_cases w with hw | ⟨u,hu,hu',hw⟩
    · obtain ⟨u,hu,hu'⟩ := h.isolated s hs' w (he.trans hw)
      have eq : s = u := h.inj (h.inner hs') (abs_lt.mp hu)
        (he.trans ((run_congr q hu'.symm).trans (c.local_eq h (abs_lt.mp hu))))
      rwa [eq]
    have eq : s = u := h.inj (h.inner hs') (h.inner hu) (he.trans hw)
    rwa [eq]
  intro u v he
  obtain ⟨s,_,rfl⟩ := AddCircle.eq_coe_Ico u
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico v
  change run q s = run q t at he
  rcases c.run_cases s with hs' | ⟨b,hb,hb',he'⟩
  · rcases c.run_cases t with ht | ⟨b,hb,hb',he'⟩
    · exact hs (hs'.symm.trans (he.trans ht))
    exact (unique b hb s (he'.symm.trans he.symm)).symm.trans hb'
  exact hb'.symm.trans (unique b hb t (he'.symm.trans he))

/-- 补丁所在的整个开弧变为正则开弧，补丁之外的点在某个邻域内完全不变。
    特别地，替换无需在参数接缝处再增添一个拐角。 -/
lemma pending [DecidableEq X] {F : Finset X} (c : Changed p q a δ g)
    (h : Patch ι p a r δ K g) (hs : Simple p) (hf : Pending ι p F) :
    Pending ι q (F.erase (run p a)) := by
  intro t
  by_cases ht : ∃ s ∈ Ioo (-r) r, ((a+s:ℝ):Circle) = (t:ℝ)
  · obtain ⟨s,hs',he⟩ := ht
    left
    unfold Good
    rw [← view_congr q he]
    apply Good.of_view
    apply (h.regular s hs').congr
    filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
    exact congrArg ι (c.local_eq h hu)
  let P := (fun u : ℝ => ((a+u:ℝ):Circle)) '' Icc (0:ℝ) δ
  have hc : IsClosed P := (isCompact_Icc.image ((AddCircle.continuous_mk' 1).comp
    (continuous_const.add continuous_id))).isClosed
  have hm : ((t+0:ℝ):Circle) ∈ Pᶜ := by
    rw [add_zero]
    exact fun ⟨s,hs',he⟩ => ht ⟨s,h.inner hs',he⟩
  have hout : ∀ᶠ u in 𝓝 (0:ℝ), ((t+u:ℝ):Circle) ∈ Pᶜ :=
    (show Continuous (fun u : ℝ => ((t+u:ℝ):Circle)) from
      (AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id)).continuousAt
        (hc.isOpen_compl.mem_nhds hm)
  have he : view q t =ᶠ[𝓝 0] view p t := by
    filter_upwards [hout] with u hu
    rcases c.run_cases (t+u) with he | ⟨v,hv,hv',_⟩
    · exact he
    exact False.elim (hu ⟨v,hv,hv'⟩)
  rcases hf t with hg | ⟨hmem,hb⟩
  · exact .inl (ImmersedAt.congr hg (he.fun_comp _))
  refine .inr ⟨?_,hb.congr he⟩
  have he' : run q t = run p t := by simpa only [view_zero] using he.self_of_nhds
  rw [he',Finset.mem_erase]
  refine ⟨fun h' => ht ⟨0,h.inner (left_mem_Icc.mpr h.pos.le),?_⟩,hmem⟩
  rw [add_zero]
  exact hs h'.symm

/-! ## 补丁的长度和链 -/

variable {i j : I}

lemma before (c : Changed p q a δ g) (hi : (i:ℝ) = a) :
    (q.subpath 0 i).toContinuousMap = (p.subpath 0 i).toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  exact c.outside (Icc.convexComb 0 i t) (fun h => h.1.not_ge
    (show (Icc.convexComb 0 i t:ℝ) ≤ a by
      rw [← hi]
      exact Icc.convexComb_le (unitInterval.nonneg i) t))

lemma after (c : Changed p q a δ g) (hj : (j:ℝ) = a+δ) :
    (q.subpath j 1).toContinuousMap = (p.subpath j 1).toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  exact c.outside (Icc.convexComb j 1 t) (fun h => h.2.not_ge
    (show a+δ ≤ (Icc.convexComb j 1 t:ℝ) by
      rw [← hj]
      exact Icc.le_convexComb (unitInterval.le_one j) t))

lemma cost (c : Changed p q a δ g) (h : Patch ι p a r δ K g)
    (hi : (i:ℝ) = a) (hj : (j:ℝ) = a+δ) (hk : 0 < K) :
    (q.subpath i j).length ≤ ENNReal.ofReal (K*δ) := by
  have hm (t : I) : δ*(t:ℝ) ∈ Icc (0:ℝ) δ :=
    ⟨mul_nonneg h.pos.le t.property.1,mul_le_of_le_one_right h.pos.le t.property.2⟩
  have eq (t : I) : q.subpath i j t = g (δ*(t:ℝ)) := by
    let u := Icc.convexComb i j t
    have he : (u:ℝ) = a+δ*(t:ℝ) := by
      unfold u
      rw [Icc.coe_convexComb,hi,hj]
      ring
    have hu : (u:ℝ) ∈ Icc a (a+δ) := by
      rw [he]
      exact ⟨le_add_of_nonneg_right (hm t).1,add_le_add_right (hm t).2 a⟩
    exact (c.inside u hu).trans (congrArg g (by rw [he,add_sub_cancel_left]))
  apply Geodesic.Speed.length _ (mul_pos hk h.pos).le
  intro s t
  rw [eq,eq,Subtype.dist_eq,Real.dist_eq]
  apply (h.lip _ (hm s) _ (hm t)).trans
  rw [← mul_sub,abs_mul,abs_of_pos h.pos,mul_assoc]

lemma length_eq_of_map {u v y z : X} {P : Path u v} {Q : Path y z}
    (he : P.toContinuousMap = Q.toContinuousMap) : P.length = Q.length := by
  rw [Path.length_eq_eVariationOn,Path.length_eq_eVariationOn]
  exact congrArg (fun f : C(I,X) => eVariationOn f univ) he

lemma length_split (p : Path x x) (hij : i ≤ j) :
    (p.subpath 0 i).length + (p.subpath i j).length + (p.subpath j 1).length = p.length := by
  rw [subpath_add p (unitInterval.nonneg _) hij,subpath_add p (unitInterval.nonneg _)
    (unitInterval.le_one _),Path.subpath_zero_one]
  rfl

lemma total (c : Changed p q a δ g) (hij : i ≤ j)
    (hi : (i:ℝ) = a) (hj : (j:ℝ) = a+δ) :
    q.length ≤ p.length + (q.subpath i j).length := by
  rw [← length_split q hij,← length_split p hij,length_eq_of_map (c.before hi),
    length_eq_of_map (c.after hj),add_right_comm]
  exact add_le_add_left (add_le_add_left le_self_add _) _

lemma homologous (c : Changed p q a δ g)
    (hi : (i:ℝ) = a) (hj : (j:ℝ) = a+δ) {ρ : ℝ}
    (hnull : ∀ x ∈ range p, ∀ b : Path x x, b.length < ENNReal.ofReal ρ → loopClass F₂ b = 0)
    (hcost : (p.subpath i j).length + (q.subpath i j).length < ENNReal.ofReal ρ) :
    loopClass F₂ q = loopClass F₂ p := by
  have hi' : p i = q i := (c.outside i (fun h => h.1.ne hi.symm)).symm
  have hj' : p j = q j := (c.outside j (fun h => h.2.ne hj)).symm
  let w := (q.subpath i j).cast hi' hj'
  have hw : ((p.subpath i j).trans w.symm).length < ENNReal.ofReal ρ := by
    rw [Path.length_trans,Path.length_symm]
    exact hcost
  have he := congrArg Subtype.val (hnull (p i) (mem_range_self _) _ hw)
  change edge F₂ ((p.subpath i j).trans w.symm).toContinuousMap = 0 at he
  rw [Singular.join,reverse,← sub_eq_add_neg] at he
  have eq : edge F₂ (p.subpath i j).toContinuousMap = edge F₂ (q.subpath i j).toContinuousMap :=
    sub_eq_zero.mp he
  apply Subtype.ext
  change edge F₂ q.toContinuousMap = edge F₂ p.toContinuousMap
  rw [← split_whole F₂ q j,← split_whole F₂ p j,← split_path F₂ q 0 i j,
    ← split_path F₂ p 0 i j,c.before hi,c.after hj,eq]

end Changed

/-! ## 每次少一个待处理点 -/

section Repair
variable [ChartedSpace Plane X] [DecidableEq X] {F : Finset X}
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {C : Normal ι y T}

/-- 同时控制新弧长度和被删除的原弧长度。由此得到留在 X 内的短零调圈。
    后面 X 是给定开集，故无需穿过开集的边界。 -/
theorem repair_right (hs : Simple p) (hp : p.length ≠ ⊤) (hf : Pending ι p F)
    (ha : a ∈ Ico (0:ℝ) 1) (H : Corner (view p a) C) (fo : Bend.Forward H.u H.v)
    (ht : 0 < τ) :
    ∃ q : Path x x, Simple q ∧ Pending ι q (F.erase (run p a)) ∧
      loopClass F₂ q = loopClass F₂ p ∧ q.length ≤ p.length + ENNReal.ofReal τ := by
  let i : I := ⟨a,ha.1,ha.2.le⟩
  have hi : (i:ℝ) = a := rfl
  obtain ⟨ρ,hρ,hnull⟩ := small_loops_on (isCompact_range p.continuous)
  have hρ' : 0 < ρ/2 := by positivity
  obtain ⟨η,hη,hsmall⟩ := Metric.eventually_nhds_iff.mp (short_subpaths hp i hρ')
  obtain ⟨r,δ,K,g,h,hd,hk,hcost⟩ := make_patch hs ha H fo hη (lt_min ht hρ')
  obtain ⟨hτ,hρδ⟩ := lt_min_iff.mp hcost
  let j : I := ⟨a+δ,add_nonneg ha.1 h.pos.le,h.room.le⟩
  have hj : (j:ℝ) = a+δ := rfl
  have hij : i ≤ j := le_add_of_nonneg_right h.pos.le
  have hdist : dist j i < η := by
    rwa [Subtype.dist_eq,Real.dist_eq,hj,hi,add_sub_cancel_left,abs_of_pos h.pos]
  obtain ⟨q,c⟩ := h.change
  have hq := c.cost h hi hj hk
  refine ⟨q,c.simple h hs,c.pending h hs hf,?_,(c.total hij hi hj).trans
    (add_le_add_right (hq.trans (ENNReal.ofReal_le_ofReal hτ.le)) _)⟩
  apply c.homologous hi hj hnull
  have hlt := ENNReal.add_lt_add (hsmall hdist)
    (hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ').mpr hρδ))
  rwa [← ENNReal.ofReal_add hρ'.le hρ'.le,add_halves] at hlt

theorem repair_periodic (hs : Simple p) (hp : p.length ≠ ⊤) (hf : Pending ι p F)
    (ho : ∃ H : Corner (view p a) C, Bend.Forward H.u H.v) (ht : 0 < τ) :
    ∃ q : Path x x, Simple q ∧ Pending ι q (F.erase (run p a)) ∧
      loopClass F₂ q = loopClass F₂ p ∧ q.length ≤ p.length + ENNReal.ofReal τ := by
  obtain ⟨u,hu,he⟩ := AddCircle.eq_coe_Ico (a:Circle)
  rw [← run_congr p he]
  rw [← view_congr p he] at ho
  obtain ⟨H,hH⟩ := ho
  exact repair_right hs hp hf hu H hH ht

omit [ChartedSpace Plane X] [DecidableEq X] in
lemma loop_reverse (p : Path x x) : loopClass F₂ p.symm = loopClass F₂ p :=
  Subtype.ext (Pair.chain_reverse p)

theorem repair (hs : Simple p) (hp : p.length ≠ ⊤) (hf : Pending ι p F)
    (H : Corner (view p a) C) (ht : 0 < τ) :
    ∃ q : Path x x, Simple q ∧ Pending ι q (F.erase (run p a)) ∧
      loopClass F₂ q = loopClass F₂ p ∧ q.length ≤ p.length + ENNReal.ofReal τ := by
  rcases Bend.orient H.incoming H.outgoing H.sep with ho | ho
  · exact repair_periodic (C := C) hs hp hf ⟨H,ho⟩ ht
  have ho' : ∃ H' : Corner (view p.symm (-a)) C, Bend.Forward H'.u H'.v := by
    rw [show view p.symm (-a) = (fun t => view p a (-t)) by
      funext t; rw [view_reverse,neg_neg]]
    obtain ⟨H',h₁,h₂⟩ := H.reverse
    exact ⟨H',by rwa [h₁,h₂]⟩
  obtain ⟨q,hs',hf',he,hl⟩ := repair_periodic hs.reverse
    (by rwa [Path.length_symm]) hf.reverse ho' ht
  rw [run_reverse,neg_neg] at hf'
  refine ⟨q.symm,hs'.reverse,hf'.reverse,?_,?_⟩
  · rw [loop_reverse,he,loop_reverse]
  rwa [Path.length_symm,← Path.length_symm p]

end Repair

/-- 参数按模一延拓。用浸入而非仅仅无自交，保证闭路在接缝处也有非零速度。 -/
structure SmoothSimple {X : Type*} [MetricSpace X] {M : Type*}
    [MetricSpace M] [ChartedSpace Plane M] (ι : X → M) where
  base : X
  path : Path base base
  simple : InjOn path (Ico (0:I) 1)
  regular : ∀ t : ℝ, ImmersedAt (ι ∘ run path) t
  finite : path.length ≠ ⊤

lemma Good.immersed (h : Good ι p a) : ImmersedAt (ι ∘ run p) a := by
  have h' : ImmersedAt (ι ∘ view p a) (a-a) := by rw [sub_self]; exact h
  apply (h'.comp (g := fun t : ℝ => t-a) (show ContDiffAt ℝ ∞ (fun t : ℝ => t-a) a by fun_prop)
    ((hasDerivAt_id' a).sub_const a) one_ne_zero).congr
  exact Eventually.of_forall (fun t => by simp [view])

section RoundingAll
variable [ChartedSpace Plane X]
    {T : X → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]

/-- 有限归纳。在剩余误差内取前一半作当前补丁的长度上界，后一半留给其余顶点。 -/
theorem finish_pending (charts : ∀ x, Nonempty (Normal ι x (T x)))
    {F : Finset X} (hs : Simple p) (hp : p.length ≠ ⊤) (hf : Pending ι p F)
    (ht : 0 < τ) :
    ∃ q : Path x x, Simple q ∧ (∀ t, ImmersedAt (ι ∘ run q) t) ∧
      loopClass F₂ q = loopClass F₂ p ∧ q.length ≤ p.length + ENNReal.ofReal τ := by
  classical
  induction F using Finset.strongInductionOn generalizing p τ with
  | _ F ih =>
    by_cases h : ∀ a, Good ι p a
    · exact ⟨p,hs,fun a => (h a).immersed,rfl,le_self_add⟩
    obtain ⟨a,ha⟩ := not_forall.mp h
    obtain ⟨hmem,hb⟩ := (hf a).resolve_left ha
    obtain ⟨C⟩ := charts (run p a)
    obtain ⟨H⟩ := corner_exists hs C hb
    have half : 0 < τ/2 := by positivity
    obtain ⟨q,hs',hf',he,hl⟩ := repair hs hp hf H half
    have hq : q.length ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨hp,ENNReal.ofReal_ne_top⟩) hl
    obtain ⟨q',hs'',hr,he',hl'⟩ := ih _ (Finset.erase_ssubset hmem) hs' hq hf' half
    refine ⟨q',hs'',hr,he'.trans he,hl'.trans ((add_le_add_left hl _).trans ?_)⟩
    rw [add_assoc,← ENNReal.ofReal_add half.le half.le,add_halves]

theorem smooth_polygon (charts : ∀ x, Nonempty (Normal ι x (T x)))
    (c : SimplePolygon X) (hp : c.path.length ≠ ⊤) (ht : 0 < τ) :
    ∃ d : SmoothSimple ι, d.base = c.base ∧ loopClass F₂ d.path = loopClass F₂ c.path ∧
      d.path.length ≤ c.path.length + ENNReal.ofReal τ := by
  have hs := simple_iff.mpr c.simple
  obtain ⟨F,hf⟩ := finite_pending charts hs c.polygonal
  obtain ⟨q,hs',hr,he,hl⟩ := finish_pending charts hs hp hf ht
  exact ⟨⟨c.base,q,simple_iff.mp hs',hr,ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩) hl⟩,rfl,he,hl⟩

theorem smooth_family (charts : ∀ x, Nonempty (Normal ι x (T x)))
    {n : ℕ} (c : Fin n → SimplePolygon X)
    (hp : (∑ i, (c i).path.length) ≠ ⊤) (ht : 0 < τ) :
    ∃ d : Fin n → SmoothSimple ι, (∀ i, (d i).base = (c i).base) ∧
      (∀ i, loopClass F₂ (d i).path = loopClass F₂ (c i).path) ∧
      (∑ i, (d i).path.length) ≤ (∑ i, (c i).path.length) + ENNReal.ofReal τ := by
  have hf (i : Fin n) : (c i).path.length ≠ ⊤ :=
    ne_top_of_le_ne_top hp (Finset.single_le_sum (f := fun j => (c j).path.length)
      (fun _ _ => zero_le) (Finset.mem_univ i))
  have hb : 0 < τ / ((n:ℝ)+1) := by positivity
  choose d hbase he hl using fun i => smooth_polygon charts (c i) (hf i) hb
  refine ⟨d,hbase,he,(Finset.sum_le_sum fun i _ => hl i).trans ?_⟩
  rw [Finset.sum_add_distrib]
  apply add_le_add_right
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hb.le),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end RoundingAll

namespace SmoothSimple

/-- 单圈在商参数圆上是拓扑嵌入。 -/
theorem embedding (c : SmoothSimple ι) : Topology.IsClosedEmbedding (loop c.path) :=
  (loop_continuous c.path).isClosedEmbedding (simple_iff.mpr c.simple)

variable [IsManifold J₀ ∞ M]

/-- 坐标定义的光滑性也给出 Mathlib 的流形光滑性。 -/
theorem contMDiff (c : SmoothSimple ι) (hι : Continuous ι) :
    ContMDiff 𝓘(ℝ, ℝ) J₀ ∞ (ι ∘ run c.path) := by
  intro t
  obtain ⟨x,hx,hs,_⟩ := c.regular t
  rw [extChartAt_source] at hx
  apply (contMDiffAt_iff_of_mem_source (x := t) (mem_chart_source _ _) hx).mpr
  refine ⟨(hι.comp (run_continuous c.path)).continuousAt,?_⟩
  rw [extChartAt_model_space_eq_id]
  exact hs.contDiffWithinAt

/-- 非零速度在实际切空间中成立，故不会产生尖点或停点。 -/
theorem velocity_ne_zero (c : SmoothSimple ι) (hι : Continuous ι) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) J₀ (ι ∘ run c.path) t ((NormedSpace.fromTangentSpace t).symm 1) ≠ 0 := by
  intro he
  obtain ⟨x,hx,_,v,hv,hd⟩ := c.regular t
  rw [extChartAt_source] at hx
  let f := ι ∘ run c.path
  let d := (NormedSpace.fromTangentSpace t (𝕜 := ℝ)).symm 1
  have h₁ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (extChartAt J₀ x ∘ f) t d = 0 := by
    have hchart : MDifferentiableAt J₀ 𝓘(ℝ, Plane) (extChartAt J₀ x) (f t) :=
      mdifferentiableAt_extChartAt hx
    rw [mfderiv_comp t hchart ((c.contMDiff hι t).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
    exact (congrArg _ he).trans (map_zero _)
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at h₁
  unfold d at h₁
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv] at h₁
  exact hv (hd.deriv.symm.trans ((map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).mp h₁))

end SmoothSimple

section Surface
variable [CompactSpace M] [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

/-- 展开稿引理 11。对给定开集 U 内任一有限长闭路，得到有限族光滑单圈。
    同调等式在 U 自身的模二奇异同调中成立，且只对总长额外使用一次 τ。
    不要求不同圈之间互不相交。 -/
theorem surface_simple_loops (h : DiagonalSmooth M)
    {U : Set M} (hu : IsOpen U) {v : ↥U} (p : Path v v)
    (hp : p.length ≠ ⊤) (ht : 0 < τ) :
    ∃ (n : ℕ) (c : Fin n → SmoothSimple (Subtype.val : ↥U → M)),
      (∑ i, loopClass F₂ (c i).path) = loopClass F₂ p ∧
      (∑ i, (c i).path.length) ≤ p.length + ENNReal.ofReal τ := by
  let _ : ChartedSpace Plane (↥U) :=
    TopologicalSpace.Opens.instChartedSpace (H := Plane) (⟨U,hu⟩ : TopologicalSpace.Opens M)
  have charts (x : ↥U) :
      Nonempty (Normal (Subtype.val : ↥U → M) x (TangentSpace J₀ x.val)) := by
    obtain ⟨C⟩ := normal_surface h x.val
    exact Normal.restrict hu x C
  obtain ⟨n,c,he,hl⟩ := surface_simple_polygons h.two hu p hp
  obtain ⟨d,_,hd,hld⟩ := smooth_family (T := fun x : ↥U => TangentSpace J₀ x.val)
    charts c (ne_top_of_le_ne_top hp hl) ht
  exact ⟨n,d,(Finset.sum_congr rfl fun i _ => hd i).trans he,
    hld.trans (add_le_add_left hl _)⟩

end Surface

end BKP.Rounding
