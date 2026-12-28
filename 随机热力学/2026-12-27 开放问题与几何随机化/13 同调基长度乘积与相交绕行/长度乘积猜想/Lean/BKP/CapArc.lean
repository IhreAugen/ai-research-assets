module

public import BKP.CapContract
public import BKP.CapRoutes

/-!
# 投回原曲面的赤道短弧

在实轴上选择一个增量，允许跨越周期的端点。按归一化弧长参数投影，
得到的长度等于短弧费用。单侧缝的边界是二重覆盖，周长在 circ 中已翻倍。
-/

@[expose] public noncomputable section
namespace BKP.Tube.System
open Rounding Tree.Paired Set Filter Function unitInterval Coarea Manifold Bundle Topology
open scoped Topology ContDiff Bundle Classical ENNReal
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

local notation "J₁" => 𝓘(ℝ, ℝ)

theorem arc_increment (u v : I) :
    ∃ d : ℝ, |d| = min |(u : ℝ) - v| (1 - |(u : ℝ) - v|) ∧
      Polar.pol 1 ((u : ℝ) + d) = Polar.pol 1 v := by
  rcases le_total |(u : ℝ) - v| (1 - |(u : ℝ) - v|) with h|h
  · refine ⟨(v : ℝ) - u,?_,by rw [add_sub_cancel]⟩
    rw [min_eq_left h,abs_sub_comm]
  rw [min_eq_right h]
  rcases le_total (u : ℝ) v with huv | huv
  · refine ⟨(v : ℝ) - u - 1,?_,?_⟩
    · rw [abs_of_nonpos (by linarith [v.property.2,u.property.1] :
        (v : ℝ) - u - 1 ≤ 0),abs_of_nonpos (sub_nonpos.mpr huv)]
      ring
    · rw [show (u : ℝ) + ((v : ℝ) - u - 1) = (v : ℝ) - 1 by ring]
      exact (Polar.pol_periodic 1).sub_eq _
  refine ⟨(v : ℝ) - u + 1,?_,?_⟩
  · rw [abs_of_nonneg (by linarith [u.property.2,v.property.1] :
      0 ≤ (v : ℝ) - u + 1),abs_of_nonneg (sub_nonneg.mpr huv)]
    ring
  rw [show (u : ℝ) + ((v : ℝ) - u + 1) = (v : ℝ) + 1 by ring]
  exact (Polar.pol_periodic 1) _

def walk (i : ↥A) (u d : ℝ) :=
  run i.val.path ∘ (S.param i ∘ fun t : ℝ => u + d * t)

theorem walk_speed (i : ↥A) (u d t : ℝ) :
    velocity (S.walk i u d) t = S.circ i * |d| := by
  let g := S.param i ∘ fun z : ℝ => u + d * z
  have hd : HasDerivAt g (S.rate i (u + d * t) * d) t := by
    have hg : HasDerivAt (fun z : ℝ => u + d * z) d t := by
      simpa using ((hasDerivAt_id' t).const_mul d).const_add u
    exact (S.param_deriv _ _).comp t hg
  have hm : MDifferentiableAt J₁ J (run i.val.path) (g t) :=
    (i.val.contMDiff continuous_id _).mdifferentiableAt (by simp)
  have he := mfderiv_comp t hm (mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt)
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv] at he
  unfold velocity walk
  rw [he]
  change ‖mfderiv J₁ J (run i.val.path) (g t) ((1 : ℝ) • (S.rate i (u + d * t) * d))‖ = _
  rw [one_smul,← mul_one (S.rate _ _ * d),← smul_eq_mul]
  change ‖mfderiv J₁ J (run i.val.path) (g t)
    ((S.rate i (u + d * t) * d) • (1 : TangentSpace J₁ (g t)))‖ = _
  rw [map_smul,norm_smul,
    Real.norm_eq_abs,abs_mul,abs_of_pos (S.rate_pos _ _)]
  change S.rate i (u + d * t) * |d| * velocity (run i.val.path) (S.param i (u+d*t)) = _
  rw [rate,mul_right_comm,div_mul_cancel₀ _ (velocity_pos _ _).ne']

theorem walk_length (i : ↥A) (u d : ℝ) {x y : M} (p : Path x y)
    (hp : ∀ t : I, S.walk i u d t = p t) :
    p.length = ENNReal.ofReal (S.circ i * |d|) := by
  have hg : ContDiff ℝ ∞ (fun t : ℝ => u + d * t) := by fun_prop
  have hf : ContMDiff J₁ J 1 (S.walk i u d) :=
    (i.val.contMDiff continuous_id |>.comp (contMDiff_iff_contDiff.mpr
      ((S.param_smooth i).comp hg))).of_le (by simp)
  have he : velocity (S.walk i u d) = (fun _ => S.circ i * |d|) := funext (S.walk_speed i u d)
  rw [length_of_integral p hp hf (he.symm ▸ continuous_const),he]
  simp

variable [T2Space S.Capped]

omit [T2Space S.Capped] in
theorem project_rim (a : S.Side) (t : ℝ) :
    S.project (S.attach a (Polar.pol 1 t)) =
      run a.val.1.val.path (S.param a.val.1 t) := by
  have hm := S.patch_mem a (show rad (Polar.pol 1 t) ≤ 1 from (rad_pol zero_le_one _).le)
  rw [S.project_attach a hm,S.ann_pol a t zero_lt_one,show S.height a 1 = 0 by simp [height],
    S.rim_axis]

theorem rim_arc (a : S.Side) {x y : S.Capped}
    (hx : x ∈ frontier (S.hat a)) (hy : y ∈ frontier (S.hat a)) :
    ∃ q : Path x y, range q ⊆ frontier (S.hat a) ∧
      eVariationOn (S.project ∘ q) univ =
        ENNReal.ofReal (shortArc (S.circ a.val.1) (S.phase a x) (S.phase a y)) := by
  let u := S.phase a x
  let v := S.phase a y
  obtain ⟨d,hd,he⟩ := arc_increment u v
  let f (t : I) := Polar.pol 1 ((u : ℝ) + d * t)
  have hf : Continuous f := by unfold f Polar.pol; fun_prop
  have hc := (S.attach_cont a).comp_continuous hf
    (fun t => S.patch_mem a (show rad (f t) ≤ 1 from (rad_pol zero_le_one _).le))
  have hs : S.attach a (f 0) = x := by simpa [f,u] using S.phase_on a hx
  have ht : S.attach a (f 1) = y := by
    simpa [f,he,v] using S.phase_on a hy
  let p : Path x y := ⟨⟨_,hc⟩,hs,ht⟩
  have hp : range p ⊆ frontier (S.hat a) := by
    rintro _ ⟨t,rfl⟩
    exact S.on_rim a ((u : ℝ) + d * t)
  refine ⟨p,hp,?_⟩
  let q := p.map' (S.project_cont.mono (hp.trans (S.hat_base a)))
  have hw := S.walk_length a.val.1 u d q (fun t => (S.project_rim a ((u : ℝ) + d * t)).symm)
  rw [Path.length_eq_eVariationOn,hd] at hw
  exact hw

theorem project_rim_edist (a : S.Side) {x y : S.Capped}
    (hx : x ∈ frontier (S.hat a)) (hy : y ∈ frontier (S.hat a)) :
    edist (S.project x) (S.project y) ≤
      ENNReal.ofReal (shortArc (S.circ a.val.1) (S.phase a x) (S.phase a y)) := by
  obtain ⟨q,hq,he⟩ := S.rim_arc a hx hy
  rw [← he]
  let p := q.map' (S.project_cont.mono (hq.trans (S.hat_base a)))
  have hd := p.edist_le_length
  rw [Path.length_eq_eVariationOn] at hd
  exact hd

end BKP.Tube.System
