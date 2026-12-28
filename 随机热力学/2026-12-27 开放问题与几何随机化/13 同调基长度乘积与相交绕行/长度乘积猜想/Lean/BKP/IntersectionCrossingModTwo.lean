module

public import BKP.IntersectionCrossingSigned
public import BKP.IntersectionTransport

/-!
# 有向局部势与实际曲面交数的模二兼容性

同一条双侧缝在法向图和任意局部侧别图中的两个二值标记，在缝外只差一个常数。
对奇异边使用稠密开集延拓的势差公式，无需假定待测闭路横截。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical


variable {M ι : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A) (i : ↥A) (hi : (S.band i).sign = 1)
  (T : Sides (Seam.carrier i.val) ι)

/-- 轴邻域中的有向二值势与局部标记之差，缝上可以不作比较。 -/
theorem seamPotential_axis {x : M} (hx : x ∈ Seam.carrier i.val)
    (k : ι) (hk : x ∈ T.U k) :
    ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ Seam.carrier i.val →
      T.side k y = a + (S.seamPotential i F₂ hi).value true y := by
  obtain ⟨t,rfl⟩ := hx
  rw [← run_eq i.val.path t] at hk ⊢
  let B := S.band i
  have h₀ : |(0:ℝ)| < B.width := by simpa using B.pos
  have h := B.diffeo (t,0) h₀
  obtain ⟨e,hs,he,_⟩ := h.2
  have he' : ∀ᶠ u in 𝓝 (t:ℝ), e (u,0) = run i.val.path u := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually he]
      with u hu
    exact hu.symm.trans (B.center u)
  have ht : run i.val.path t ∈ e.target := he'.self_of_nhds ▸ e.map_source hs
  obtain ⟨a,ha⟩ := T.compare_axis e.symm ht (Seam.near_axis i.val t e hs he') k hk
  have hb : ∀ᶠ z : Strip in 𝓝 ((t:ℝ),0), |z.2| < S.width :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using S.pos))
  have him := h.image_mem (he.and (hb.and (e.open_source.eventually_mem hs)))
  rw [B.center] at him
  refine ⟨a,?_⟩
  filter_upwards [him,ha] with y hy hy' hn
  obtain ⟨z,⟨hz,hw,hm⟩,rfl⟩ := hy
  rw [hy' hn]
  congr 1
  have h₁ : e.symm (B.U z) = z := hz ▸ e.left_inv hm
  rw [h₁]
  change PlaneRays.sign z.2 = if B.U z ∈ S.plusRegion i then (-1:F₂) else 0
  rw [S.plus_iff i hi z.1 z.2 hw]
  simp [PlaneRays.sign,show (-1:F₂) = 1 by decide]

theorem seamRead_parity : S.seamRead i F₂ hi = T.parity := by
  let P := S.seamPotential i F₂ hi
  have he (k : ι) (b : Bool) (x : M) (hk : x ∈ T.U k) (hb : x ∈ P.U b) :
      ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ Seam.carrier i.val →
        T.potentialValue k y - P.value b y = a := by
    by_cases hx : x ∈ Seam.carrier i.val
    · cases b
      · exact False.elim (hb hx)
      obtain ⟨a,ha⟩ := S.seamPotential_axis i hi T hx k hk
      refine ⟨a,?_⟩
      filter_upwards [ha,(T.isOpen k).eventually_mem hk] with y hy hy' hn
      rw [T.value_off _ _ hy' hn,hy hn]
      exact add_sub_cancel_right _ _
    refine ⟨T.side k x - P.value b x,?_⟩
    filter_upwards [T.off k x hk hx,(T.isOpen k).eventually_mem hk,
      P.shifts b false x hb hx] with y hy hy' h hn
    have h₀ : P.value b y = P.value b x := sub_eq_zero.mp (h.trans (sub_self _))
    rw [T.value_off _ _ hy' hn,hy.2,h₀]
  apply LinearMap.ext
  intro z
  have hh := T.potential.induced_of_dense P (.id M) (.id M) T.dense_off he z
  rw [induced_id] at hh
  exact hh.symm

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [Nonempty M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 在模二上，所构造的有向读数与同调交形式完全一致。 -/
theorem seamRead_surface (z : H1 F₂ M) :
    S.seamRead i F₂ hi z = surfaceForm M z (Seam.cls i.val) := by
  rw [surfaceForm_symmetric,surfaceForm_seam i.val (Seam.markers i.val),
    S.seamRead_parity i hi (Seam.markers i.val)]

/-- 任意连续闭路的整数配对模二化，包含相切、重走以及停留在轴上的情形。 -/
theorem seamRead_mod_two {x : M} (p : Path x x) :
    (S.seamRead i ℤ hi (loopClass ℤ p) : F₂) =
      surfaceForm M (loopClass F₂ p) (Seam.cls i.val) := by
  rw [S.seamRead_cast,S.seamRead_surface]

end BKP.Tube.System
