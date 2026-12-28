module
public import BKP.Target

@[expose] public noncomputable section
namespace BKP
open scoped Bundle ContDiff ENNReal
open Set unitInterval MeasureTheory Bundle Manifold Singular

/-!
# 黎曼距离与拓扑路径长度之间的桥梁

Mathlib 的黎曼距离由 C¹ 路径的导数积分下确界定义。
在同调和网格论证中使用的是由任意分割的距离和定义的长度。
逐段使用黎曼距离的下确界性质，再把各段积分相加，即得所需方向。
-/

/-- 只要求比距离略长的路径。无需先假设存在最短测地线。 -/
def Intrinsic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ r : ℝ≥0∞, edist x y < r → ∃ p : Path x y, p.length < r

section Riemannian
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Plane) x)]
  [IsRiemannianManifold 𝓘(ℝ, Plane) M]

theorem path_length_le_integral {γ : ℝ → M}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) 1 γ (Icc 0 1))
    {x y : M} (p : Path x y) (hp : ∀ t : I, p t = γ t) :
    p.length ≤ pathELength 𝓘(ℝ, Plane) γ 0 1 := by
  rw [Path.length_eq_eVariationOn]
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  have step (i : ℕ) :
      edist (p (u (i + 1))) (p (u i)) ≤
        pathELength 𝓘(ℝ, Plane) γ (u i) (u (i+1)) := by
    rw [edist_comm, hp, hp, IsRiemannianManifold.out («I» := 𝓘(ℝ, Plane))]
    apply riemannianEDist_le_pathELength _ rfl rfl (show (u i : ℝ) ≤ u (i+1) from
      hu (Nat.le_succ i))
    exact hs.mono (Icc_subset_Icc (u i).property.1 (u (i+1)).property.2)
  have telescopes (m : ℕ) :
      ∑ i ∈ Finset.range m, pathELength 𝓘(ℝ, Plane) γ (u i) (u (i+1)) =
        pathELength 𝓘(ℝ, Plane) γ (u 0) (u m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact pathELength_add (show (u 0 : ℝ) ≤ u m from hu (Nat.zero_le _))
        (show (u m : ℝ) ≤ u (m+1) from hu (Nat.le_succ _))
  exact (Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)).trans
    ((telescopes n).le.trans (pathELength_mono (u 0).property.1 (u n).property.2))

theorem riemannian_intrinsic : Intrinsic M := by
  intro x y r h
  rw [IsRiemannianManifold.out («I» := 𝓘(ℝ, Plane))] at h
  obtain ⟨γ, hx, hy, hs, hc⟩ := exists_lt_of_riemannianEDist_lt h
  let p : Path x y := ⟨⟨fun t => γ t, hs.continuousOn.domRestrict⟩, hx, hy⟩
  exact ⟨p, lt_of_le_of_lt (path_length_le_integral hs p (fun _ => rfl)) hc⟩

end Riemannian

section Metric
variable {X : Type*} [MetricSpace X] {x y : X}

theorem Intrinsic.path_lt (hi : Intrinsic X) {r : ℝ} (h : dist x y < r) :
    ∃ p : Path x y, p.length < ENNReal.ofReal r := by
  apply hi
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt h)]
  exact h

theorem length_subpath (p : Path x y) {s t : I} (h : s ≤ t) :
    (p.subpath s t).length = arcLength p s t := by
  have hm : Monotone (Icc.convexComb s t) := by
    intro a b hab
    change ((Icc.convexComb s t a : I) : ℝ) ≤ Icc.convexComb s t b
    simp only [Icc.coe_convexComb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
      (sub_nonneg.mpr (show (s : ℝ) ≤ t from h))]
  rw [Path.length_eq_eVariationOn]
  change eVariationOn (p ∘ Icc.convexComb s t) univ = _
  rw [eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn _), image_univ,
    Path.range_subpathAux, uIcc_of_le h]
  rfl

theorem subpath_add (p : Path x y) {s t u : I} (h : s ≤ t) (h' : t ≤ u) :
    (p.subpath s t).length + (p.subpath t u).length = (p.subpath s u).length := by
  rw [length_subpath p h, length_subpath p h', length_subpath p (h.trans h')]
  exact arcLength_add_arcLength p h h'

theorem dist_lt_of_length_lt {p : Path x y} {r : ℝ} (h : p.length < ENNReal.ofReal r) :
    dist x y < r := by
  have ha := lt_of_le_of_lt p.edist_le_length h
  rw [edist_dist] at ha
  exact lt_of_not_ge (fun hge => ha.not_ge (ENNReal.ofReal_le_ofReal hge))

theorem on_path_edist (p : Path x y) (s t : I) :
    edist (p s) (p t) ≤ p.length := by
  rw [Path.length_eq_eVariationOn]
  exact eVariationOn.edist_le _ (mem_univ _) (mem_univ _)

end Metric
end BKP
