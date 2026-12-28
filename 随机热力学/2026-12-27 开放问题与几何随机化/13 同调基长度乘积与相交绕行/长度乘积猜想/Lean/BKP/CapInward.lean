module

public import BKP.CapMove
public import BKP.CapLift

/-!
# 从闭底面内推到开补集

推移量 u 可任意小。对每条缝的所有配对点同时向内移动 u。
把结果看回封帽面时，得到与原包含同伦的映射。
-/

@[expose] public noncomputable section
namespace BKP.Tube.System
open Singular Set Filter Function unitInterval Coarea Manifold Bundle Topology
open scoped Topology ContDiff Bundle Classical ENNReal
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

def projected (u : ℝ) (x : ↥S.bottom) : M := S.project (S.move u x.val)

def inward {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) : C(↥S.bottom,↥(Seam.space A)) where
  toFun x := (S.move_inside hu x.property).choose
  continuous_toFun := by
    apply S.put_open.isEmbedding.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := S.move_cont x.property (show u ∈ Ico 0 (S.width/2) from ⟨hu.1.le,hu.2⟩)
    have hf : Continuous (fun y : ↥S.bottom => (u,y.val)) :=
      continuous_const.prodMk continuous_subtypeVal
    apply (h.comp_of_eq hf.continuousAt rfl).congr
    exact Eventually.of_forall (fun y => (S.move_inside hu y.property).choose_spec.symm)

theorem put_inward {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (x : ↥S.bottom) :
    S.put (S.inward hu x) = S.move u x.val := (S.move_inside hu x.property).choose_spec

theorem inward_val {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (x : ↥S.bottom) :
    (S.inward hu x).val = S.projected u x := congrArg S.project (S.put_inward hu x)

theorem inward_same (R : Type) [CommRing R] {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) :
    induced R (S.put.comp (S.inward hu)) = induced R (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥S.bottom,S.Capped)) := by
  let F (z : I × ↥S.bottom) := ((z.1 : ℝ)*u,z.2.val)
  have hc : Continuous F := by unfold F; fun_prop
  have hm : Continuous (uncurry S.move ∘ F) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : (z.1 : ℝ) * u ∈ Ico 0 (S.width/2) :=
      ⟨mul_nonneg z.1.property.1 hu.1.le,
        (mul_le_of_le_one_left hu.1.le z.1.property.2).trans_lt hu.2⟩
    exact (S.move_cont z.2.property hz).comp_of_eq hc.continuousAt rfl
  symm
  refine induced_homotopy R ⟨_,hm⟩ ?_ ?_
  · intro x
    change S.move (0 * u) x.val = x.val
    rw [zero_mul,S.move_zero]
  intro x
  change S.move (1 * u) x.val = S.put (S.inward hu x)
  rw [one_mul,S.put_inward]

def fixedRim (a : S.Side) : ↥S.bottom :=
  ⟨S.attach a (Polar.pol 1 0),S.hat_base a (S.on_rim _ _)⟩

theorem inward_fixed {u : ℝ} (hu : u ∈ Ioo 0 (S.width/2)) (a : S.Side) :
    (S.inward hu (S.fixedRim a)).val = S.rim a (0,u) := by
  rw [S.inward_val]
  have hr := rad_pol (r := 1) zero_le_one 0
  have hw := S.patch_mem a hr.le
  change S.project (S.move u (S.attach a (Polar.pol 1 0))) = _
  rw [S.move_attach u a hw,S.project_attach _ (S.slide_patch a hr.ge hw ⟨hu.1.le,hu.2⟩),
    S.slide_axis a 0 hu.1.le]

end BKP.Tube.System
