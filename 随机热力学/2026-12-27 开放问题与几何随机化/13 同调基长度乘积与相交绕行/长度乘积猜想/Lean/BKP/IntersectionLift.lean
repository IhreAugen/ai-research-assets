module

public import BKP.IntersectionReduction
public import BKP.IntersectionGeodesicSpan

/-!
# 可定向曲面上的模二交数提升

在每一条光滑简单闭路周围取单管带系统。定向使管带双侧，每条缝都有整数读数。
这使得每一个模二线性泛函都可通过整数线性泛函实现。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Tube
open scoped Topology

open scoped Bundle ContDiff Classical


local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 单条缝的管带系统，不要求缝短或非分离。 -/
theorem one_system (c : Seam.Loop M) :
    ∃ S : Tube.System ({c} : Finset (Seam.Loop M)), S.Framed := by
  let A : Finset (Seam.Loop M) := {c}
  let i : ↥A := ⟨c,Finset.mem_singleton_self _⟩
  have he (j : ↥A) : j = i := Subtype.ext (Finset.mem_singleton.mp j.property)
  choose B h₁ h₂ h₃ using (fun j : ↥A => normal_band j.val)
  refine ⟨⟨B,h₂,(B i).width / 2,half_pos (B i).pos,?_,?_⟩,h₁⟩
  · intro j
    rw [he j]
    exact half_lt_self (B i).pos
  · intro j k hne
    exact (hne ((he j).trans (he k).symm)).elim

variable [CompactSpace M] [Nonempty M]

/-- 可定向时，和任何一条光滑简单闭路的模二交数可以提升为整数读数。 -/
theorem lift_seam (ho : SurfaceOrientable M) (c : Seam.Loop M) :
    ∃ f : H1 ℤ M →ₗ[ℤ] ℤ, ∀ z : H1 ℤ M,
      (f z : F₂) = surfaceForm M (Seam.cls c) (fromInt F₂ z) := by
  obtain ⟨S,_⟩ := one_system c
  let i : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
  have hs := AreaForm.band_sign (S.band i) ho
  exact ⟨S.seamRead i ℤ hs, fun z =>
    (S.seamRead_reduce i hs z).trans (surfaceForm_symmetric _ _)⟩

theorem lift_row (ho : SurfaceOrientable M) (u : H1 F₂ M) :
    ∃ f : H1 ℤ M →ₗ[ℤ] ℤ, ∀ z : H1 ℤ M,
      (f z : F₂) = surfaceForm M u (fromInt F₂ z) := by
  have hu : u ∈ Submodule.span F₂ (Set.range (Seam.cls (M := M))) :=
    (surface_seam_span F₂ (M := M)).ge Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c,rfl⟩ := h
    exact lift_seam ho c
  | zero => exact ⟨0,fun z => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨f+g,fun z => by simp [hf,hg]⟩
  | smul r a _ ha =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
    exact ⟨b • f,fun z => by simp [hf]⟩

/-- 每一个模二同调泛函都有整数提升。 -/
theorem lift_form (ho : SurfaceOrientable M) (g : H1 F₂ M →ₗ[F₂] F₂) :
    ∃ f : H1 ℤ M →ₗ[ℤ] ℤ, ∀ z : H1 ℤ M, (f z : F₂) = g (fromInt F₂ z) := by
  obtain ⟨u,rfl⟩ := surfaceDuality.surjective g
  exact lift_row ho u


/-- 若所有整数泛函在一个类上消失，则由模二对偶性可知该类是二的倍数。 -/
theorem even_of_silent (ho : SurfaceOrientable M) (z : H1 ℤ M)
    (hz : ∀ f : H1 ℤ M →ₗ[ℤ] ℤ, f z = 0) : ∃ y : H1 ℤ M, (2:ℤ) • y = z := by
  have hz' : fromInt F₂ z = 0 := by
    apply surfaceDuality.injective
    rw [map_zero]
    apply LinearMap.ext
    intro u
    change surfaceForm M (fromInt F₂ z) u = 0
    obtain ⟨f,hf⟩ := lift_row ho u
    rw [surfaceForm_symmetric,← hf,hz,Int.cast_zero]
  exact (fromInt_zero_iff 2 z).mp hz'

theorem torsion_even (ho : SurfaceOrientable M) {z : H1 ℤ M}
    {a : ℤ} (ha : a ≠ 0) (hz : a • z = 0) : ∃ y : H1 ℤ M, (2:ℤ) • y = z := by
  apply even_of_silent ho
  intro f
  have he : a • f z = 0 := by rw [← map_smul,hz,map_zero]
  exact (smul_eq_zero.mp he).resolve_left ha

theorem torsion_divisible_two_pow (ho : SurfaceOrientable M) {z : H1 ℤ M}
    {a : ℤ} (ha : a ≠ 0) (hz : a • z = 0) (n : ℕ) :
    ∃ y : H1 ℤ M, ((2:ℤ)^n) • y = z := by
  induction n with
  | zero => exact ⟨z,by simp⟩
  | succ n ih =>
    obtain ⟨u,rfl⟩ := ih
    rw [smul_smul] at hz
    obtain ⟨y,hy⟩ := torsion_even ho (mul_ne_zero ha (pow_ne_zero n (by decide))) hz
    exact ⟨y,by rw [pow_succ,mul_smul,hy]⟩


/-- 二的乘法是单射。利用有限生成性使递增的二幂零化子稳定。 -/
theorem two_torsion_free (ho : SurfaceOrientable M) {z : H1 ℤ M}
    (hz : (2:ℤ) • z = 0) : z = 0 := by
  let : Module.Finite ℤ (H1 ℤ M) := finite_H1 riemannian_intrinsic (local_null_ball ℤ)
  let K (n : ℕ) : Submodule ℤ (H1 ℤ M) :=
    LinearMap.ker ((2:ℤ)^n • (LinearMap.id : H1 ℤ M →ₗ[ℤ] H1 ℤ M))
  have hm : Monotone K := by
    apply monotone_nat_of_le_succ
    intro i v hv
    change (2:ℤ)^i • v = 0 at hv
    change (2:ℤ)^(i+1) • v = 0
    rw [pow_succ',mul_smul,hv,smul_zero]
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ (H1 ℤ M)) ⟨K,hm⟩
  obtain ⟨y,hy⟩ := torsion_divisible_two_pow ho (by decide : (2:ℤ) ≠ 0) hz n
  have hy' : y ∈ K (n+1) := by
    change (2:ℤ)^(n+1) • y = 0
    rw [pow_succ',mul_smul,hy,hz]
  have hs : K n = K (n+1) := hn _ (Nat.le_succ n)
  exact hy.symm.trans (show (2:ℤ)^n • y = 0 from hs.ge hy')

theorem cancel_two (ho : SurfaceOrientable M) {z w : H1 ℤ M} :
    (2:ℤ) • z = (2:ℤ) • w ↔ z = w := by
  refine ⟨fun h => sub_eq_zero.mp (two_torsion_free ho ?_),congrArg _⟩
  rw [smul_sub,h,sub_self]

theorem two_pow_torsion_free (ho : SurfaceOrientable M) {z : H1 ℤ M}
    {n : ℕ} (hz : (2:ℤ)^n • z = 0) : z = 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ',mul_smul] at hz
    exact ih (two_torsion_free ho hz)

end BKP.Intersection
