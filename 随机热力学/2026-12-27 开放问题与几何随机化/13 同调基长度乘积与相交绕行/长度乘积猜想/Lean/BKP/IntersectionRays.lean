module

public import BKP.IntersectionArcs

/-!
# 两条不同的出射线可以同时化为横轴

利用线性坐标分离两个方向，再以分段线性函数剪切纵坐标。
原点处不需要可微性，正好允许多边形的拐角。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


namespace PlaneRays

abbrev P := ℝ × ℝ

def coord (a b : ℝ) (u : P) := a*u.1 + b*u.2

/-- 两条同向的射线必须事先排除。允许反向共线。 -/
theorem separate {u v : P} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 < t → t • u ≠ v) :
    ∃ a b : ℝ, 0 < coord a b u ∧ coord a b v < 0 := by
  let d := u.1*v.2 - u.2*v.1
  by_cases hd : d = 0
  · have hdep : ∃ k : ℝ, k • u = v := by
      have he : u.1*v.2 = u.2*v.1 := sub_eq_zero.mp hd
      by_cases hx : u.1 = 0
      · have hy : u.2 ≠ 0 := fun h' => hu (Prod.ext hx h')
        have hx' : v.1 = 0 := (mul_eq_zero.mp (he.symm.trans (by rw [hx,zero_mul]))).resolve_left hy
        refine ⟨v.2/u.2, Prod.ext ?_ ?_⟩
        · change v.2/u.2*u.1 = v.1
          rw [hx,hx',mul_zero]
        exact div_mul_cancel₀ _ hy
      refine ⟨v.1/u.1,Prod.ext (div_mul_cancel₀ _ hx) ?_⟩
      change v.1/u.1*u.2 = v.2
      rw [div_mul_eq_mul_div,div_eq_iff hx,mul_comm,← he,mul_comm]
    obtain ⟨k,hk⟩ := hdep
    have hneg : k < 0 := lt_of_not_ge fun h' => by
      rcases h'.eq_or_lt with he|he
      · subst k
        exact hv (hk.symm.trans (zero_smul ℝ u))
      exact h k he hk
    have hp : 0 < u.1*u.1 + u.2*u.2 := by
      by_cases h₁ : u.1 = 0
      · have h₂ : u.2 ≠ 0 := fun h' => hu (Prod.ext h₁ h')
        rw [h₁,zero_mul,zero_add]
        exact mul_self_pos.mpr h₂
      exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h₁) (mul_self_nonneg _)
    refine ⟨u.1,u.2,hp,?_⟩
    rw [← hk]
    change u.1*(k*u.1) + u.2*(k*u.2) < 0
    linarith only [mul_neg_of_neg_of_pos hneg hp]
  have hp : 0 < d*d := mul_self_pos.mpr hd
  refine ⟨(u.2+v.2)*d,-(u.1+v.1)*d,?_,?_⟩
  · convert hp using 1
    unfold coord d
    ring
  · convert neg_neg_of_pos hp using 1
    unfold coord d
    ring

/-- 横坐标为指定线性泛函的平面同胚。 -/
def rotate (a b : ℝ) (h : a*a+b*b ≠ 0) : P ≃ₜ P where
  toFun z := (coord a b z, a*z.2-b*z.1)
  invFun w := ((a*w.1-b*w.2)/(a*a+b*b), (b*w.1+a*w.2)/(a*a+b*b))
  left_inv z := by
    ext <;> simp only [coord] <;> rw [div_eq_iff h] <;> ring
  right_inv z := by
    ext <;> simp only [coord,← mul_div_assoc,← add_div,← sub_div] <;> rw [div_eq_iff h] <;> ring
  continuous_toFun := by unfold coord; fun_prop
  continuous_invFun := by fun_prop

/-- 纵向剪切将一个折线图像化为横轴。 -/
def shear (m n : ℝ) : P ≃ₜ P where
  toFun z := (z.1, z.2 - (m * max z.1 0 + n * min z.1 0))
  invFun z := (z.1, z.2 + (m * max z.1 0 + n * min z.1 0))
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem straighten {u v : P} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 < t → t • u ≠ v) :
    ∃ (e : P ≃ₜ P) (a b : ℝ), 0 < a ∧ b < 0 ∧
      ∀ t : ℝ, 0 ≤ t → e (t • u) = (t*a,0) ∧ e (t • v) = (t*b,0) := by
  obtain ⟨a,b,ha,hb⟩ := separate hu hv h
  have hn : a*a + b*b ≠ 0 := by
    by_cases h' : a = 0
    · have h'' : b ≠ 0 := fun h => by simp [coord,h',h] at ha
      rw [h',zero_mul,zero_add]
      exact mul_ne_zero h'' h''
    exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h') (mul_self_nonneg b)).ne'
  let r := rotate a b hn
  have hr (t : ℝ) (z : P) : r (t • z) = (t*coord a b z,t*(r z).2) := by
    apply Prod.ext
    · change a*(t*z.1) + b*(t*z.2) = t*coord a b z
      unfold coord
      ring
    change a*(t*z.2) - b*(t*z.1) = t*(a*z.2-b*z.1)
    ring
  let m := (r u).2 / coord a b u
  let n := (r v).2 / coord a b v
  refine ⟨r.trans (shear m n),coord a b u,coord a b v,ha,hb,?_⟩
  intro t ht
  simp only [Homeomorph.trans_apply,hr]
  constructor
  · have hk := mul_nonneg ht ha.le
    change (_,t*(r u).2 - (m*max (t*coord a b u) 0 + n*min (t*coord a b u) 0)) = _
    rw [max_eq_left hk,min_eq_right hk,mul_zero,add_zero]
    unfold m
    congr 1
    field_simp
    ring
  · have hk := mul_nonpos_of_nonneg_of_nonpos ht hb.le
    change (_,t*(r v).2 - (m*max (t*coord a b v) 0 + n*min (t*coord a b v) 0)) = _
    rw [max_eq_right hk,min_eq_left hk,mul_zero,zero_add]
    unfold n
    congr 1
    field_simp [hb.ne]
    ring

end PlaneRays


open PlaneRays

variable {X : Type*} [MetricSpace X] {x y z : X}

/-- 只在非负时间的局部成立，所用时间是原最短弧的单位参数。 -/
def LinearRay (e : OpenPartialHomeomorph X P) (p : Path x y) (u : P) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → e (p.extend t) = t • u

/-- 一个点处同时适用于所有出射最短弧的径向图。 -/
structure RayChart (x : X) where
  chart : OpenPartialHomeomorph X P
  mem : x ∈ chart.source
  zero : chart x = 0
  ray : ∀ {y : X} (p : Path x y), Minimizing p → x ≠ y → ∃ v, LinearRay chart p v

namespace RayChart

variable {p : Path x y} {q : Path x z} {u v : P} (D : RayChart x)

theorem depart (hp : Minimizing p) (hx : x ≠ y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p.extend t ≠ x := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin] with t ht h₀
  have hpos : 0 < t := h₀
  rw [p.extend_apply ⟨hpos.le,(show t < 1 from ht).le⟩]
  intro he
  have h := hp.inj hx (he.trans p.source.symm)
  exact hpos.ne' (congrArg Subtype.val h)

theorem local_source (p : Path x y) :
    ∀ᶠ t : ℝ in 𝓝 0, p.extend t ∈ D.chart.source :=
  p.continuous_extend.continuousAt.eventually (D.chart.open_source.mem_nhds
    (by rw [p.extend_zero]; exact D.mem))

theorem nonzero (hp : Minimizing p) (hn : x ≠ y) (h : LinearRay D.chart p u) :
    u ≠ 0 := by
  intro hu
  obtain ⟨t,he,hs,hne,ht⟩ := (((h.filter_mono nhdsWithin_le_nhds).and
    ((D.local_source p).filter_mono nhdsWithin_le_nhds |>.and
      ((depart hp hn).and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ))))))).exists
  apply hne
  apply D.chart.injOn hs D.mem
  rw [he (le_of_lt ht),hu,smul_zero,D.zero]

/-- 如果两条出射向量相差正因子，则可沿两条弧找到同一个非起点，
与短弧模型的单点相交矛盾。 -/
theorem distinct (hq : Minimizing q) (hn : x ≠ z)
    (hi : ∀ w, w ∈ Set.range p → w ∈ Set.range q → w = x)
    (hu : LinearRay D.chart p u) (hv : LinearRay D.chart q v) :
    ∀ a : ℝ, 0 < a → a • u ≠ v := by
  intro a ha he
  have ht : Tendsto (fun t : ℝ => a*t) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => a*t) 0 := by fun_prop
    simpa using hc.tendsto
  have hs : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → p.extend (a*t) = q.extend t := by
    filter_upwards [ht.eventually (D.local_source p),D.local_source q,
      ht.eventually hu,hv] with t h₁ h₂ h₃ h₄ hpos
    apply D.chart.injOn h₁ h₂
    rw [h₃ (mul_pos ha hpos).le,h₄ hpos.le,← he,smul_smul,mul_comm]
  obtain ⟨t,hg,hne,hpos⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and
    ((depart hq hn).and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ))))).exists
  apply hne
  apply hi
  · rw [← hg hpos,← p.extend_range]
    exact ⟨_,rfl⟩
  rw [← q.extend_range]
  exact ⟨_,rfl⟩

end RayChart


namespace Axial

variable {e : OpenPartialHomeomorph X P} {p : Path x y} {k : ℝ}

/-- 由最短弧的速度直接从空间位置读出时间，不用假定整条弧都在图内。 -/
theorem on_axis (hp : Minimizing p) (hn : x ≠ y)
    (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → e (p.extend t) = (t*k,0)) :
    ∀ᶠ w in 𝓝 x, w ∈ Set.range p → (e w).2 = 0 := by
  have ht : Tendsto (fun w => dist x w / dist x y) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun w => dist x w / dist x y) x := by fun_prop
    simpa using hc.tendsto
  filter_upwards [ht.eventually h] with w hw hmem
  obtain ⟨t,rfl⟩ := hmem
  have htime : dist x (p t) / dist x y = (t:ℝ) := by
    rw [hp.source,mul_div_cancel_left₀ _ (dist_pos.mpr hn).ne']
  change 0 ≤ dist x (p t) / dist x y →
    e (p.extend (dist x (p t) / dist x y)) = _ at hw
  rw [htime,Path.extend_apply _ t.property] at hw
  rw [hw t.property.1]

/-- 反向包含。横坐标除以速度即为候选时间。它随空间点趋于原点而趋于零，
因此相应的弧上点和所测试的点都在同一张图内，可用单射性。 -/
theorem filled (hx : x ∈ e.source) (h0 : e x = 0) (hk : k ≠ 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → e (p.extend t) = (t*k,0)) :
    ∀ᶠ w in 𝓝 x, (e w).2 = 0 → 0 ≤ (e w).1 / k → w ∈ Set.range p := by
  have ht : Tendsto (fun w => (e w).1 / k) (𝓝 x) (𝓝 0) := by
    simpa [h0] using ((e.continuousAt hx).fst.div_const k).tendsto
  have hs : ∀ᶠ t : ℝ in 𝓝 0, p.extend t ∈ e.source :=
    p.continuous_extend.continuousAt.eventually (e.open_source.mem_nhds
      (by rw [p.extend_zero];exact hx))
  filter_upwards [ht.eventually h,ht.eventually hs,e.open_source.mem_nhds hx]
    with w hw hs' hwe hw0 hw'
  rw [← p.extend_range]
  refine ⟨(e w).1/k, e.injOn hs' hwe ?_⟩
  rw [hw hw',div_mul_cancel₀ _ hk]
  exact Prod.ext rfl hw0.symm

end Axial

namespace RayChart

/-- 出射半线的像是横轴的正负两半，随后把坐标图的源缩至该等式成立的开邻域。 -/
theorem flatten {C : Set X} (D : RayChart x) (h : ShortArcs.At C x) :
    ∃ e : OpenPartialHomeomorph X P, x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ C ↔ (e y).2 = 0 := by
  obtain ⟨y,z,p,q,hxy,hxz,hp,hq,hi,hl⟩ := h
  obtain ⟨u,hu⟩ := D.ray p hp hxy
  obtain ⟨v,hv⟩ := D.ray q hq hxz
  obtain ⟨L,a,b,ha,hb,hL⟩ := PlaneRays.straighten (D.nonzero hp hxy hu)
    (D.nonzero hq hxz hv) (D.distinct hq hxz hi hu hv)
  let e := D.chart.trans L.toOpenPartialHomeomorph
  have he : x ∈ e.source := ⟨D.mem,Set.mem_univ _⟩
  have he0 : e x = 0 := by
    change L (D.chart x) = 0
    rw [D.zero]
    change L 0 = ((0:ℝ),(0:ℝ))
    simpa using (hL 0 le_rfl).1
  have hp' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → e (p.extend t) = (t*a,0) := by
    filter_upwards [hu] with t ht hpos
    exact (congrArg L (ht hpos)).trans (hL t hpos).1
  have hq' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → e (q.extend t) = (t*b,0) := by
    filter_upwards [hv] with t ht hpos
    exact (congrArg L (ht hpos)).trans (hL t hpos).2
  have hh : ∀ᶠ w in 𝓝 x, w ∈ C ↔ (e w).2 = 0 := by
    filter_upwards [hl,Axial.on_axis hp hxy hp',Axial.on_axis hq hxz hq',
      Axial.filled he he0 ha.ne' hp',Axial.filled he he0 hb.ne hq'] with w hw h₁ h₂ h₃ h₄
    rw [hw]
    constructor
    · exact fun h => h.elim h₁ h₂
    intro hw0
    rcases le_total 0 (e w).1 with hw'|hw'
    · exact Or.inl (h₃ hw0 (div_nonneg hw' ha.le))
    exact Or.inr (h₄ hw0 (div_nonneg_of_nonpos hw' hb.le))
  let W := {w | w ∈ C ↔ (e w).2 = 0}
  refine ⟨e.restr W,⟨he,mem_interior_iff_mem_nhds.mpr hh⟩,?_⟩
  intro y hy
  exact show y ∈ W from interior_subset hy.2

end RayChart

theorem flatPolygons_of_rayCharts (D : ∀ x : X, Nonempty (RayChart x)) :
    GraphResolution.FlatPolygons X :=
  fun c x hx => (Classical.choice (D x)).flatten (ShortArcs.polygon c hx)

end BKP.Intersection
