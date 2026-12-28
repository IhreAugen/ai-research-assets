module

public import BKP.Original

/-!
# 展开稿中的两个短论证

附录 C 只对挠元作一次二分。第七节从整数交数绝对值至多一和奇偶性，
直接得到所选的那一对圈的有向结论，不更换其几何像。
-/

@[expose] public noncomputable section
namespace BKP.Paper
open Manifold Bundle Intersection Singular Set
open scoped ContDiff Bundle
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [ConnectedSpace M]

/-- $z=2w$ 且 $az=0$，故 $2a$ 消去 $w$。应用一般曲面挠元界一次即得 $z=0$。 -/
theorem no_torsion (ho : SurfaceOrientable M) {z : H1 ℤ M} {a : ℤ}
    (ha : a ≠ 0) (hz : a • z = 0) : z = 0 := by
  obtain ⟨w,hw⟩ := torsion_even ho ha hz
  have ht : (a * 2) • w = 0 := by rw [mul_smul,hw,hz]
  exact hw.symm.trans (surface_torsion_twice (mul_ne_zero ha (by decide)) ht)

/-- 唯一交点处交数为奇数时，以次序给出正号。 -/
theorem sign_of_single_meeting (V : SignedVolume M) {c d : ClosedGeodesic M}
    (hc : Pair.Simple c) (hd : Pair.Simple d) {x : M}
    (hx : range c.path ∩ range d.path = {x})
    (h : surfaceForm M (loopClass F₂ c.path) (loopClass F₂ d.path) = 1) :
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) = 1 ∨
      V.form (loopClass ℤ d.path) (loopClass ℤ c.path) = 1 := by
  have he := V.form_reduce (loopClass ℤ c.path) (loopClass ℤ d.path)
  rw [fromInt_loop,fromInt_loop,h] at he
  have hn : V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at he
    exact zero_ne_one he
  rcases SingleSign.unit_of_ne V hc hd hx hn with hp | hm
  · exact Or.inl hp
  · exact Or.inr (by rw [V.skew,hm,neg_neg])

end BKP.Paper
