module

public import BKP.Geodesic

/-!
# 从紧致性和坐标盘推出一致的短圈阈值

先在一张坐标图里把整条闭路沿线段收缩。再取这组开集的 Lebesgue 数，
统一所有可能移动的基点。最后与同调类极小化相接。
-/

@[expose] public noncomputable section

namespace BKP
open Set Metric unitInterval Singular
open scoped ContDiff ENNReal Bundle
variable (R : Type*) [CommRing R] {X : Type*} [MetricSpace X]

theorem vanish_in_chart (e : OpenPartialHomeomorph X Plane)
    {U : Set Plane} (hc : Convex ℝ U) (ht : U ⊆ e.target)
    {x : X} (p : Path x x) (h : ∀ t, p t ∈ e.source ∩ e ⁻¹' U) :
    loopClass R p = 0 := by
  have hx : x ∈ e.source ∩ e ⁻¹' U := by simpa using h 0
  let f (v : I × I) := (1 - (v.1 : ℝ)) • e (p v.2) + (v.1 : ℝ) • e x
  have cf : Continuous f := by
    have hp : Continuous (fun t => e (p t)) :=
      e.continuousOn.comp_continuous p.continuous (fun t => (h t).1)
    have h₂ : Continuous (fun v : I × I => e (p v.2)) := hp.comp continuous_snd
    have h₁ : Continuous (fun v : I × I => (v.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub h₁).smul h₂).add (h₁.smul continuous_const)
  have hf (v : I × I) : f v ∈ e.target :=
    ht (hc (h v.2).2 hx.2 (sub_nonneg.mpr v.1.property.2) v.1.property.1
      (sub_add_cancel 1 (v.1 : ℝ)))
  let H : C(I × I, X) := ⟨e.symm ∘ f, e.symm.continuousOn.comp_continuous cf hf⟩
  have h₀ (t : I) : H (0, t) = p t := by
    simp [H, f, e.left_inv (h t).1]
  have h₁ (t : I) : H (1, t) = (Path.refl x) t := by
    simp [H, f, e.left_inv hx.1]
  have hends (t : I) : H (t, 0) = H (t, 1) := by simp [H, f]
  rw [free_homotopy R H h₀ h₁ hends]
  exact Subtype.ext (constant_edge R x)

variable [ChartedSpace Plane X] [CompactSpace X]

theorem local_null_ball :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x),
      (∀ t, dist (p t) x < r) → loopClass R p = 0 := by
  let e := chartAt Plane (M := X)
  have rad (x : X) : ∃ r > 0, ball (e x x) r ⊆ (e x).target :=
    Metric.isOpen_iff.mp (e x).open_target _ ((e x).map_source (mem_chart_source Plane x))
  choose r hr hsub using rad
  let U := fun x : X => (e x).source ∩ e x ⁻¹' ball (e x x) (r x)
  have ho (x : X) : IsOpen (U x) := (e x).isOpen_inter_preimage isOpen_ball
  have cov : univ ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_chart_source Plane x, mem_ball_self (hr x)⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho cov
  refine ⟨δ, hδ, fun x p hp => ?_⟩
  obtain ⟨y, hy⟩ := h x (mem_univ x)
  exact vanish_in_chart R (e y) (convex_ball _ _) (hsub y) p (fun t => hy (hp t))

theorem local_null_length :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (p : Path x x), p.length < ENNReal.ofReal r →
      loopClass R p = 0 := by
  obtain ⟨r, hr, h⟩ := local_null_ball R (X := X)
  refine ⟨r, hr, fun x p hp => h x p ?_⟩
  intro t
  have hdist := (on_path_edist p t 0).trans_lt hp
  rw [p.source, edist_dist] at hdist
  exact lt_of_not_ge fun hge => hdist.not_ge (ENNReal.ofReal_le_ofReal hge)

open Manifold Bundle
variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) X]

/-- 极小化允许移动基点。主定理中最后一次缩短，对整数和模二系数统一适用。 -/
theorem surface_minimizer {x : X} (p : Path x x) (hf : p.length ≠ ⊤)
    (hn : loopClass R p ≠ 0) :
    ∃ γ : ClosedGeodesic X, loopClass R γ.path = loopClass R p ∧
      ∀ {y : X} (q : Path y y), loopClass R q = loopClass R p → γ.path.length ≤ q.length :=
  geodesic_minimizer riemannian_intrinsic (local_null_length R) p hf hn

end BKP
