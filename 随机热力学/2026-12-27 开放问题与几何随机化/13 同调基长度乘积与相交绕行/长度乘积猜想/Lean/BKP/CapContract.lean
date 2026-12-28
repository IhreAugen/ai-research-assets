module

public import BKP.CapBoundary

/-!
# 在粘合面上收缩闭帽并给赤道赋予角坐标

角度只用于确定两个端点之间的短弧，允许在零度处跳跃。
收缩在整个闭帽上连续，不借助角坐标。
-/

@[expose] public noncomputable section
namespace BKP.Tube.System
open Set Filter Function unitInterval Coarea Manifold Bundle Topology
open scoped Topology ContDiff Bundle Classical ENNReal
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

theorem shrink_disc {p : Point} (hp : p ∈ Disc) (t : I) :
    (1 - (t : ℝ)) • p ∈ Disc := by
  change rad p ≤ 1 at hp
  change rad _ ≤ 1
  have he : rad ((1 - (t : ℝ)) • p) = (1 - (t : ℝ)) * rad p := by
    apply (sq_eq_sq₀ (rad_nonneg _) (mul_nonneg (sub_nonneg.mpr t.property.2)
      (rad_nonneg _))).mp
    rw [mul_pow,rad_sq,rad_sq]
    simp only [Polar.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  exact (mul_le_of_le_one_left (rad_nonneg _) (sub_le_self _ t.property.1)).trans hp

/-- 赤道上的相位由一个半开的周期区间选取。 -/
def phase (a : S.Side) (x : S.Capped) : I :=
  let p := (S.attach_chart a).symm x
  ⟨angle p,(angle_mem _).1,(angle_mem _).2.le⟩

variable [T2Space S.Capped]

theorem on_rim (a : S.Side) (t : ℝ) :
    S.attach a (Polar.pol 1 t) ∈ frontier (S.hat a) := by
  rw [S.hat_frontier]
  exact ⟨_,rad_pol zero_le_one t,rfl⟩

theorem phase_on (a : S.Side) {x : S.Capped} (hx : x ∈ frontier (S.hat a)) :
    S.attach a (Polar.pol 1 (S.phase a x)) = x := by
  rw [S.hat_frontier] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  change rad p = 1 at hp
  have he : (S.attach_chart a).symm (S.attach a p) = p :=
    (S.attach_chart a).left_inv (S.patch_mem a hp.le)
  change S.attach a (Polar.pol 1 (angle ((S.attach_chart a).symm _))) = _
  rw [he, ← hp, pol_angle]

theorem disc_coord (a : S.Side) {x : S.Capped} (hx : x ∈ closure (S.hat a)) :
    (S.attach_chart a).symm x ∈ Disc := by
  rw [S.hat_closure] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  have he : (S.attach_chart a).symm (S.attach a p) = p :=
    (S.attach_chart a).left_inv (S.patch_mem a hp)
  rwa [he]

theorem disc_contract (a : S.Side) :
    ∃ z, ∃ H : C(I × ↥(closure (S.hat a)),S.Capped),
      (∀ x, H (0,x) = x.val) ∧ ∀ x, H (1,x) = z := by
  let e := S.attach_chart a
  have ht : closure (S.hat a) ⊆ e.target := by
    rw [S.hat_closure]
    exact S.closed_hat_sub a
  let f (p : I × ↥(closure (S.hat a))) := (1 - (p.1 : ℝ)) • e.symm p.2.val
  have hc : Continuous f := by
    have h : Continuous (fun x : ↥(closure (S.hat a)) => e.symm x.val) :=
      continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono ht)
    exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (h.comp continuous_snd)
  have hm : ∀ p, f p ∈ S.patch a :=
    fun p => S.patch_mem a (shrink_disc (S.disc_coord a p.2.property) p.1)
  refine ⟨S.attach a 0,⟨S.attach a ∘ f, (S.attach_cont a).comp_continuous hc hm⟩,?_,?_⟩
  · intro x
    change e ((1 - (0 : ℝ)) • e.symm x.val) = x.val
    simpa only [sub_zero,one_smul] using e.right_inv (ht x.property)
  intro x
  change S.attach a ((1 - (1 : ℝ)) • e.symm x.val) = S.attach a 0
  rw [sub_self,zero_smul]

end BKP.Tube.System
