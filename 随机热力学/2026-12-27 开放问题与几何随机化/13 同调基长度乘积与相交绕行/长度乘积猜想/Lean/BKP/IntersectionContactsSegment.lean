module

public import BKP.IntersectionContactsBase

/-!
# 小凸片中有限接触的折线替换

先冻结度量后比较点对距离。偏离横轴的折点可以任意靠近原起点，
因此只支付任意小的额外长度，原来在横轴上的两个端点均可保留。
-/

@[expose] public noncomputable section

namespace BKP.Contact

open Set Filter unitInterval Singular Manifold Bundle Metric Coarea
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal


open AffineMap
variable {X : Type*} [MetricSpace X] {F : Set X}

theorem line_finite {a b : Point} (h : a.2 ≠ 0 ∨ b.2 ≠ 0) :
    {s : I | (lineMap a b (s:ℝ)).2 = 0}.Finite := by
  apply Set.Subsingleton.finite
  intro t ht s hs
  change (lineMap a b (t:ℝ)).2 = 0 at ht
  change (lineMap a b (s:ℝ)).2 = 0 at hs
  simp only [lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.snd_add] at ht hs
  change (t:ℝ) * (b.2 - a.2) + a.2 = 0 at ht
  change (s:ℝ) * (b.2 - a.2) + a.2 = 0 at hs
  have hn : b.2 - a.2 ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at ht
    exact h.elim (fun H => H ht) (fun H => H ((sub_eq_zero.mp he).trans ht))
  exact Subtype.ext (mul_right_cancel₀ hn (add_right_cancel (ht.trans hs.symm)))

/-- 固定折点后，近等距上界直接沿线段逐点给出速度界。 -/
theorem segment (e : OpenPartialHomeomorph Point X)
    (hF : ∀ u ∈ e.source, e u ∈ F ↔ u.2 = 0) {W : Set Point}
    (hc : Convex ℝ W) (hs : W ⊆ e.source) (L : Point →L[ℝ] Plane)
    (r : ℝ≥0) (hb : ∀ u ∈ W, ∀ v ∈ W, dist (e u) (e v) ≤ (r:ℝ) * dist (L u) (L v))
    {a b : Point} (ha : a ∈ W) (hb' : b ∈ W) (h : a.2 ≠ 0 ∨ b.2 ≠ 0) :
    ∃ q : Path (e a) (e b), Set.range q ⊆ e '' W ∧ FiniteHits F q ∧
      q.length ≤ ENNReal.ofReal ((r:ℝ) * dist (L a) (L b)) := by
  let z := fun t : I => lineMap a b (t:ℝ)
  have hm (t : I) : z t ∈ W := hc.lineMap_mem ha hb' t.property
  have hz : Continuous z := by
    simp only [z,lineMap_apply,vsub_eq_sub,vadd_eq_add]
    fun_prop
  let q : Path (e a) (e b) :=
    ⟨⟨e ∘ z,e.continuousOn.comp_continuous hz (fun t => hs (hm t))⟩,
      by simp [z],by simp [z]⟩
  refine ⟨q,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨z t,hm t,rfl⟩
  · exact (line_finite h).subset (fun t ht => (hF _ (hs (hm t))).mp ht)
  apply Geodesic.Speed.length _ (by positivity)
  intro s t
  have he (w : I) : L (z w) = lineMap (L a) (L b) (w:ℝ) := by
    simp [z,lineMap_apply]
  apply (hb _ (hm s) _ (hm t)).trans
  rw [he,he,dist_lineMap_lineMap,Subtype.dist_eq]
  exact le_of_eq (by ring)

theorem off_axis {a : Point} {V : Set Point} (hv : V ∈ 𝓝 a) :
    ∃ w ∈ V, w.2 ≠ 0 := by
  by_cases h : a.2 = 0
  · obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨(a.1,δ/2),hs ?_,show δ/2 ≠ 0 by positivity⟩
    simp only [mem_ball,Prod.dist_eq,dist_self,h,dist_zero_right,Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact max_lt hδ (by linarith)
  exact ⟨a,mem_of_mem_nhds hv,h⟩

theorem bend (L : Point →L[ℝ] Plane) (r : ℝ≥0)
    {a : Point} {W : Set Point} (hw : W ∈ 𝓝 a) (b : Point) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ W, w.2 ≠ 0 ∧
      (r:ℝ) * dist (L a) (L w) + (r:ℝ) * dist (L w) (L b) ≤
        (r:ℝ) * dist (L a) (L b) + ε := by
  let f := fun w => (r:ℝ) * dist (L a) (L w) + (r:ℝ) * dist (L w) (L b)
  have hf : Continuous f := by unfold f; fun_prop
  have ha : f a < (r:ℝ) * dist (L a) (L b) + ε := by simpa [f] using hε
  obtain ⟨w,⟨hw',hi⟩,hn⟩ := off_axis
    (inter_mem hw (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds ha)))
  exact ⟨w,hw',hn,le_of_lt hi⟩

/-- 每条原弧只需一个折点；拼合时原端点不动。 -/
theorem patch_piece (R : Type*) [CommRing R] (e : OpenPartialHomeomorph Point X)
    (hF : ∀ u ∈ e.source, e u ∈ F ↔ u.2 = 0) {W : Set Point}
    (ho : IsOpen W) (hc : Convex ℝ W) (hs : W ⊆ e.source)
    (L : Point →L[ℝ] Plane) (r : ℝ≥0) (hb : ∀ u ∈ W, ∀ v ∈ W,
      dist (e u) (e v) ≤ (r:ℝ) * dist (L u) (L v) ∧
      dist (L u) (L v) ≤ (r:ℝ) * dist (e u) (e v))
    {x y : X} (p : Path x y) (hp : Set.range p ⊆ e '' W) :
    Piece R F (ENNReal.ofReal ((r:ℝ)^2)) p := by
  obtain ⟨a,ha,rfl⟩ := hp (show x ∈ Set.range p from ⟨0,p.source⟩)
  obtain ⟨b,hb',rfl⟩ := hp (show y ∈ Set.range p from ⟨1,p.target⟩)
  intro ε hε
  obtain ⟨w,hw,hn,hl⟩ := bend L r (ho.mem_nhds ha) b hε
  have hm (u) (hu : u ∈ W) (v) (hv : v ∈ W) := (hb u hu v hv).1
  obtain ⟨q,hq,hf,hq'⟩ := segment e hF hc hs L r hm ha hw (Or.inr hn)
  obtain ⟨s,ht,hg,ht'⟩ := segment e hF hc hs L r hm hw hb' (Or.inl hn)
  refine ⟨q.trans s,chart_edge R e hc hs _ p ?_ hp,?_,hf.trans hg⟩
  · rw [Path.trans_range]
    exact union_subset hq ht
  rw [Path.length_trans]
  apply (add_le_add hq' ht').trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_le_ofReal hl).trans
  rw [ENNReal.ofReal_add (by positivity) hε.le]
  apply add_le_add_left
  have he := mul_le_mul_of_nonneg_left (hb a ha b hb').2 r.coe_nonneg
  rw [← mul_assoc,← sq] at he
  apply (ENNReal.ofReal_le_ofReal he).trans
  rw [ENNReal.ofReal_mul (sq_nonneg _),← edist_dist]
  exact mul_le_mul_of_nonneg_left p.edist_le_length bot_le

end BKP.Contact
