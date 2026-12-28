module
public import BKP.SignedForm
public import BKP.IntersectionCrossingSigned

/-!
# 与切开读数、横弧和模二交形式衔接

切开的正常弧从正侧到负侧，因而是作为第一自变量时读数为正。
局部坐标是否同定向由面积形式的符号给出。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
namespace BKP.Intersection

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 95000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

namespace Ribbon
variable {A : Finset (Seam.Loop M)} (S : Tube.System A) (i : ↥A)
  (hi : (S.band i).sign = 1)

theorem level_plus {x : M} (hx : x ∈ S.zone i) :
    0 < (ofSystem S i hi).level x ↔ x ∈ S.plusRegion i := by
  obtain ⟨⟨s,r⟩,hr,rfl⟩ := hx
  change |r| < S.width at hr
  exact (iff_of_eq (congrArg (fun u => 0 < u)
    ((ofSystem S i hi).level_axis hr s))).trans (S.plus_iff i hi s r hr).symm

variable [IsManifold J ∞ M]

theorem signed_seam (V : SignedVolume M) {x : M} (p : Path x x) :
    -(ofSystem S i hi).row V (loopClass ℤ p) =
      (ofSystem S i hi).face V * S.seamRead i ℤ hi (loopClass ℤ p) := by
  let B := ofSystem S i hi
  rw [← neg_one_mul]
  apply Potential.integral_linear (B.potential B.center_lt (B.face V))
    (S.seamPotential i ℤ hi) p p (-1) (B.face V) (fun _ => 0) rfl
  intro t
  by_cases ht : p t ∈ S.zone i
  · refine ⟨true,ht,true,ht,?_⟩
    filter_upwards [p.continuous.continuousAt.preimage_mem_nhds ((S.opened i).mem_nhds ht)]
      with s hs
    change -1 * (if 0 < B.level (p s) then B.face V else 0) -
      B.face V * (if p s ∈ S.plusRegion i then -1 else 0) = 0
    have h : 0 < B.level (p s) ↔ p s ∈ S.plusRegion i := level_plus S i hi hs
    simp only [h]
    split <;> ring
  have hn : p t ∉ range (B.loop B.center_lt) := by
    rw [B.loop_range]
    exact fun h => ht h.1
  refine ⟨false,hn,false,fun h => ht (S.center i h),Eventually.of_forall fun _ => ?_⟩
  exact sub_eq_zero.mpr ((mul_zero _).trans (mul_zero _).symm)

end Ribbon

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace M] [Nonempty M]

namespace SignedVolume
variable (V : SignedVolume M)
  {A : Finset (Seam.Loop M)} (S : Tube.System A) (i : ↥A) (hi : (S.band i).sign = 1)

theorem form_seam (z : H1 ℤ M) :
    V.form z (loopClass ℤ i.val.path) =
      (Ribbon.ofSystem S i hi).face V * S.seamRead i ℤ hi z := by
  obtain ⟨p,_,rfl⟩ := loop_of_class_int riemannian_intrinsic (local_null_ball ℤ)
    (Classical.arbitrary M) z
  rw [← Ribbon.ofSystem_cls S i hi,V.right]
  exact Ribbon.signed_seam S i hi V p

theorem form_normal {u : ℝ} (hu : u ∈ Ioo 0 S.width)
    (q : Path (S.rim (S.back i hi) (0,u)) (S.rim (S.front i) (0,u)))
    (hq : range q ⊆ Seam.space A) (j : ↥A) (hj : (S.band j).sign = 1) :
    V.form (loopClass ℤ ((S.normalArc i hi hu).trans q)) (loopClass ℤ j.val.path) =
      if i = j then (Ribbon.ofSystem S j hj).face V else 0 := by
  rw [V.form_seam S j hj,S.normalArc_signed i hi hu ℤ q hq j hj]
  split <;> simp

theorem form_off {U : Set M} (c : Seam.Loop M)
    (hu : U ⊆ (Seam.carrier c)ᶜ) (z : H1 ℤ ↥U) :
    V.form (induced ℤ (Seam.into U) z) (loopClass ℤ c.path) = 0 := by
  obtain ⟨T,_⟩ := one_system c
  let j : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
  have hj := AreaForm.band_sign (T.band j) V.orientable
  exact (V.form_seam T j hj _).trans (by rw [T.seamRead_interior j hj ℤ hu z,mul_zero])

/-- 将整个形式降模二，恰得到无定向构造。 -/
theorem form_reduce (z w : H1 ℤ M) :
    (V.form z w : F₂) = surfaceForm M (fromInt F₂ z) (fromInt F₂ w) := by
  have hw : w ∈ Submodule.span ℤ (range (fun c : Seam.Loop M => loopClass ℤ c.path)) :=
    (surface_seam_span ℤ (M := M)).ge Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨c,rfl⟩ := hw
    obtain ⟨T,_⟩ := one_system c
    let j : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
    have hj := AreaForm.band_sign (T.band j) V.orientable
    have he : ((Ribbon.ofSystem T j hj).face V : F₂) = 1 := by
      rcases (Ribbon.ofSystem T j hj).face_unit V with h|h <;> simp [h,CharTwo.neg_eq]
    change (V.form z (loopClass ℤ j.val.path) : F₂) = _
    rw [V.form_seam T j hj,Int.cast_mul,he,one_mul,T.seamRead_reduce j hj z,fromInt_loop]
    rfl
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,Int.cast_add,hx,hy,map_add,map_add]
  | smul c x _ hx =>
    rw [map_smul,map_smul,← Int.cast_smul_eq_zsmul F₂ c (fromInt F₂ x),map_smul,
      smul_eq_mul,smul_eq_mul,Int.cast_mul,hx]

end SignedVolume
end BKP.Intersection
