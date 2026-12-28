module
public import BKP.SignedTransport
public import BKP.SignedOpen

/-!
# 有向整数交形式在公共开集上的自然性

在第一变量取光滑单圈，在第二变量取任意连续闭路，利用两侧管带的局部比较。
两次使用开集整数读数检验，推广到公共开集的全部一维整同调。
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

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace M] [Nonempty M]

variable {N : Type*} [MetricSpace N] [ChartedSpace Plane N]
  [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : N => TangentSpace J x)]
  [IsRiemannianManifold J N]
  [CompactSpace N] [Nonempty N]

namespace SignedChart
variable {V : SignedVolume M} {W : SignedVolume N} {U : Set M} {j : C(↥U,N)}
  (D : SignedChart V W U j)

include D

theorem form_loop (c : Rounding.SmoothSimple (Subtype.val : ↥U → M))
    {x : ↥U} (p : Path x x) :
    V.form (induced ℤ (Seam.into U) (loopClass ℤ c.path))
      (induced ℤ (Seam.into U) (loopClass ℤ p)) =
    W.form (induced ℤ j (loopClass ℤ c.path)) (induced ℤ j (loopClass ℤ p)) := by
  let a := Seam.liftLoop c
  obtain ⟨S,_⟩ := one_system a
  let i : ↥({a} : Finset (Seam.Loop M)) := ⟨a,Finset.mem_singleton_self _⟩
  have hi := AreaForm.band_sign (S.band i) V.orientable
  let B := Ribbon.ofSystem S i hi
  have hB (t : I) : B.U (t,0) = (c.path t).val :=
    DFunLike.congr_fun (Ribbon.ofSystem_loop S i hi) t
  have hB' : range (B.loop B.center_lt) ⊆ D.e.source := by
    rintro _ ⟨t,rfl⟩
    rw [B.loop_apply,hB]
    exact D.source (c.path t).property
  obtain ⟨d,hd,hb,hs⟩ := B.narrow D.e.open_source hB'
  let C := D.move B hd hb hs
  have hc : C.cls = loopClass ℤ (c.path.map j.continuous) := by
    apply Subtype.ext
    change edge ℤ (C.loop _).toContinuousMap = edge ℤ (c.path.map j.continuous).toContinuousMap
    apply congrArg (edge ℤ)
    apply ContinuousMap.ext
    intro t
    change D.e (B.U (t,0)) = j (c.path t)
    rw [hB,D.agree]
  rw [induced_loop,induced_loop,induced_loop,induced_loop]
  change V.form (loopClass ℤ i.val.path) _ = _
  rw [← Ribbon.ofSystem_cls S i hi,← hc,V.left,W.left]
  exact (D.row_map B hd hb hs p).symm

theorem form_simple (hu : IsOpen U) (c : Rounding.SmoothSimple (Subtype.val : ↥U → M))
    (y : H1 ℤ ↥U) :
    V.form (induced ℤ (Seam.into U) (loopClass ℤ c.path)) (induced ℤ (Seam.into U) y) =
    W.form (induced ℤ j (loopClass ℤ c.path)) (induced ℤ j y) := by
  let f := induced ℤ (Seam.into U)
  let g := induced ℤ j
  exact DFunLike.congr_fun
    (ext_on_simple_int hu ((V.form (f (loopClass ℤ c.path))).comp f)
      ((W.form (g (loopClass ℤ c.path))).comp g) (fun b => D.form_loop c b.path)) y

/-- 两侧仅须在共同开集上光滑同向，度量可不同。 -/
theorem form_open (hu : IsOpen U) (x y : H1 ℤ ↥U) :
    V.form (induced ℤ (Seam.into U) x) (induced ℤ (Seam.into U) y) =
    W.form (induced ℤ j x) (induced ℤ j y) := by
  let f := induced ℤ (Seam.into U)
  let g := induced ℤ j
  refine DFunLike.congr_fun
    (ext_on_simple_int hu ((V.form (f x)).comp f) ((W.form (g x)).comp g) ?_) y
  intro c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,V.skew,W.skew]
  exact congrArg Neg.neg (D.form_simple hu c x)

end SignedChart
end BKP.Intersection
