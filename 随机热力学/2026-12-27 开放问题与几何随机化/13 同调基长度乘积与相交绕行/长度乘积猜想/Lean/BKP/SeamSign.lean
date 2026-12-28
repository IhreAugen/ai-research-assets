module

public import BKP.SeamRank
public import BKP.IntersectionBends
public import BKP.TubeWidth

/-!
# 管带绕行的符号与模二自交数

从管带的正横坐标取一条平行弧。两端落在同侧时，平行弧本身是
避开原缝的闭路。两端落在异侧时，参数矩形的两条端边贡献一次跳变。
-/

@[expose] public noncomputable section
namespace BKP.Tube.Band
open Set Filter Function unitInterval Singular Intersection Rounding
open scoped Topology
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {ι : Type*}
  {c : Seam.Loop M} (B : Band c) (S : Sides (Seam.carrier c) ι)

theorem sign_at (s : ℝ) (i : ι) (hi : run c.path s ∈ S.U i) :
    ∃ a : F₂, ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 →
      S.side i (B.U (s,r)) = a + PlaneRays.sign r := by
  have h₀ : |(0:ℝ)| < B.width := by simpa using B.pos
  obtain ⟨hd,e,hs,he,_⟩ := B.diffeo (s,0) h₀
  have he' : ∀ᶠ t in 𝓝 s, e (t,0) = run c.path t := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually he]
      with t ht
    exact ht.symm.trans (B.center t)
  have ht : run c.path s ∈ e.target := he'.self_of_nhds ▸ e.map_source hs
  obtain ⟨a,ha⟩ := S.compare_axis e.symm ht (Seam.near_axis c s e hs he') i hi
  refine ⟨a,?_⟩
  have ht' : Tendsto (fun r : ℝ => (s,r)) (𝓝 0) (𝓝 (s,0)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  rw [← B.center] at ha
  filter_upwards [ht'.eventually he,ht'.eventually (e.open_source.mem_nhds hs),
    ht'.eventually (hd.continuousAt.eventually ha),
    continuousAt_id.abs.eventually (gt_mem_nhds h₀)] with r hr hm hu hw
  intro hn
  apply (hu (B.avoid s r hn hw)).trans
  change a + PlaneRays.sign (e.symm (B.U (s,r))).2 = _
  rw [hr,e.left_inv hm]

theorem parity : S.parity (Seam.cls c) = if B.sign = 1 then 0 else 1 := by
  let r := fun t : I => B.width / 2 * (t:ℝ)
  let f := fun z : I × I => ((z.1:ℝ),r z.2)
  have hw (t : I) : |r t| < B.width := by
    rw [abs_of_nonneg (mul_nonneg (half_pos B.pos).le t.property.1)]
    exact (mul_le_of_le_one_right (half_pos B.pos).le t.property.2).trans_lt
      (half_lt_self B.pos)
  have hp (t : I) (ht : 0 < t) : 0 < r t := mul_pos (half_pos B.pos) ht
  have hc : Continuous (B.U ∘ f) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (B.diffeo (f z) (hw z.2)).1.continuousAt.comp (f := f)
      (show ContinuousAt f z by unfold f r; fun_prop)
  let H : C(I × I,M) := ⟨B.U ∘ f,hc⟩
  have hb (t : I) : H (t,0) = c.path t := by
    change B.U (t,B.width / 2 * (0:ℝ)) = c.path t
    rw [mul_zero,B.zero]
  have off (s t : I) (ht : 0 < t) : H (s,t) ∉ Seam.carrier c :=
    B.avoid s _ (hp t ht).ne' (hw t)
  have he (t : I) : H (1,t) = B.U (0,B.sign * r t) := by
    change B.U (1,r t) = _
    simpa only [zero_add] using B.period 0 _ (hw t)
  split
  · rename_i hs
    apply S.two_sided c.path H hb (fun t => off t 1 zero_lt_one)
    intro t
    rw [he,hs,one_mul]
    rfl
  rename_i hs
  have hm := B.signs.resolve_left hs
  obtain ⟨i,hi⟩ := S.cover c.base
  have h0 : run c.path 0 = c.base := (run_eq c.path 0).trans c.path.source
  obtain ⟨a,ha⟩ := B.sign_at S 0 i (h0.symm ▸ hi)
  apply S.one_sided c.path H hb off hi
  have hr : Tendsto r (𝓝[>] (0:I)) (𝓝 (0:ℝ)) := by
    have hv : Continuous r := by unfold r; fun_prop
    have hz : r 0 = 0 := by simp [r]
    exact hz ▸ (hv.continuousWithinAt (s := Ioi (0:I)) (x := (0:I)))
  have hr' : Tendsto (fun t => -r t) (𝓝[>] (0:I)) (𝓝 (0:ℝ)) := by simpa using hr.neg
  filter_upwards [hr.eventually ha,hr'.eventually ha,self_mem_nhdsWithin] with t h ht h'
  have hpos := hp t h'
  rw [he,hm,neg_one_mul]
  change S.side i (B.U (0,r t)) ≠ _
  rw [h hpos.ne',ht (neg_ne_zero.mpr hpos.ne'),PlaneRays.sign_pos hpos,
    PlaneRays.sign_neg (neg_lt_zero.mpr hpos)]
  exact fun h => one_ne_zero (add_left_cancel h)

end BKP.Tube.Band
