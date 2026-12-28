module
public import BKP.SignedExchange

/-!
# 从整读数延拓到整数同调交形式

光滑单圈生成一维整同调。交换律使任何生成元关系自动成为相应行泛函的关系。
因此无须先选基，也无须预设同调无挠。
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

/-- 取实际双侧带。 -/
def ofSystem (hi : (S.band i).sign = 1) : Ribbon M where
  U := (S.band i).U
  width := S.width
  pos := S.pos
  period r hr t := by
    change (S.band i).U (t+1,r) = (S.band i).U (t,r)
    rw [(S.band i).period t r (hr.trans (S.small i)),hi,one_mul]
  regular z hz := (S.band i).diffeo z (hz.trans (S.small i))
  inj z w hz hw := (S.band i).unique z w (hz.trans (S.small i)) (hw.trans (S.small i))

theorem ofSystem_loop :
    let B := ofSystem S i hi
    (B.loop B.center_lt).toContinuousMap = i.val.path.toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  change (S.band i).U (t,0) = i.val.path t
  rw [(S.band i).center,Rounding.run_eq]

theorem ofSystem_cls : (ofSystem S i hi).cls = loopClass ℤ i.val.path := by
  apply Subtype.ext
  change edge ℤ ((ofSystem S i hi).loop _).toContinuousMap = _
  rw [ofSystem_loop]
  rfl

end Ribbon

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

namespace SignedVolume
variable (V : SignedVolume M)

include V in
theorem realizes (c : Seam.Loop M) : ∃ B : Ribbon M, B.cls = loopClass ℤ c.path := by
  obtain ⟨S,_⟩ := one_system c
  let i : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
  have hi := AreaForm.band_sign (S.band i) V.orientable
  exact ⟨Ribbon.ofSystem S i hi,Ribbon.ofSystem_cls S i hi⟩

variable [CompactSpace M] [Nonempty M]

include V in
theorem spanning : Submodule.span ℤ (range (Ribbon.cls (M := M))) = ⊤ := by
  apply top_unique
  rw [← surface_seam_span (M := M) ℤ]
  apply Submodule.span_mono
  rintro _ ⟨c,rfl⟩
  exact V.realizes c

include V in
theorem ext {f g : H1 ℤ M →ₗ[ℤ] ℤ} (h : ∀ B : Ribbon M, f B.cls = g B.cls) : f = g := by
  ext z
  have hz : z ∈ Submodule.span ℤ (range (Ribbon.cls (M := M))) := by rw [V.spanning]; trivial
  induction hz using Submodule.span_induction with
  | mem _ h' => obtain ⟨B,rfl⟩ := h'; exact h B
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,map_smul,hx]

theorem row_exists (z : H1 ℤ M) :
    ∃ f : H1 ℤ M →ₗ[ℤ] ℤ, ∀ B : Ribbon M, f B.cls = -B.row V z := by
  have hz : z ∈ Submodule.span ℤ (range (Ribbon.cls (M := M))) := by rw [V.spanning]; trivial
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨C,rfl⟩ := h
    exact ⟨C.row V,fun B => C.exchange B V⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun B => by rw [LinearMap.add_apply,hf,hg,map_add,neg_add]⟩
  | smul c _ _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨c • f,fun B => by rw [LinearMap.smul_apply,hf,map_smul,smul_neg]⟩

/-- 以形如 (第一条圈的切向，第二条圈的切向) 的正向标架为正交点。 -/
def form : LinearMap.BilinForm ℤ (H1 ℤ M) where
  toFun z := (V.row_exists z).choose
  map_add' x y := V.ext fun B => by
    rw [LinearMap.add_apply,(V.row_exists _).choose_spec,(V.row_exists _).choose_spec,
      (V.row_exists _).choose_spec,map_add,neg_add]
  map_smul' c x := V.ext fun B => by
    rw [RingHom.id_apply,LinearMap.smul_apply,(V.row_exists _).choose_spec,
      (V.row_exists _).choose_spec,map_smul,smul_neg]

theorem right (z : H1 ℤ M) (B : Ribbon M) : V.form z B.cls = -B.row V z :=
  (V.row_exists z).choose_spec B

theorem left (B : Ribbon M) : V.form B.cls = B.row V := by
  apply V.ext
  intro C
  rw [V.right,B.exchange C V]

theorem skew (z w : H1 ℤ M) : V.form z w = -V.form w z := by
  have he : V.form z = -V.form.flip z := by
    apply V.ext
    intro B
    rw [V.right,LinearMap.neg_apply]
    change _ = -V.form B.cls z
    rw [V.left]
  exact DFunLike.congr_fun he w

theorem alternating (z : H1 ℤ M) : V.form z z = 0 := by
  have h := V.skew z z
  omega

/-- 两条定向管带只要中心圈同调相同，便给出完全相同的整数读数。 -/
theorem independent {B C : Ribbon M} (h : B.cls = C.cls) : B.row V = C.row V := by
  rw [← V.left,← V.left,h]

end SignedVolume
end BKP.Intersection
