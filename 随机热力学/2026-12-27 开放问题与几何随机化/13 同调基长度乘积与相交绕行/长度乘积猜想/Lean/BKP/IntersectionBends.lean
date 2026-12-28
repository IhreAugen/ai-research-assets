module

public import BKP.IntersectionJumps

/-!
# 共用横坐标的局部折线图

先把第一条折线送到横轴。正齐次的变换仍将第二条折线的两支送到不同的射线。
再取保持横轴的倾斜坐标，使第二条折线在两侧各自成为一个线性图像。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


open PlaneRays

namespace PlaneRays

def Homogeneous (L : P ≃ₜ P) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ u : P, L (t • u) = t • L u

/-- 水平倾斜不改变横轴本身。 -/
def tilt (k : ℝ) : P ≃ₜ P where
  toFun z := (z.1+k*z.2,z.2)
  invFun z := (z.1-k*z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem tilt_hom (k : ℝ) : Homogeneous (tilt k) := by
  intro t _ u
  refine Prod.ext ?_ rfl
  change t*u.1 + k*(t*u.2) = t*(u.1+k*u.2)
  ring

theorem rotate_hom (a b : ℝ) (h : a*a+b*b ≠ 0) : Homogeneous (rotate a b h) := by
  intro t _ u
  apply Prod.ext
  · change a*(t*u.1) + b*(t*u.2) = t*(a*u.1+b*u.2)
    ring
  change a*(t*u.2) - b*(t*u.1) = t*(a*u.2-b*u.1)
  ring

theorem shear_hom (m n : ℝ) : Homogeneous (shear m n) := by
  intro t ht u
  refine Prod.ext rfl ?_
  change t*u.2 - (m*max (t*u.1) 0 + n*min (t*u.1) 0) =
    t*(u.2 - (m*max u.1 0 + n*min u.1 0))
  rcases le_total 0 u.1 with h|h
  · have h' := mul_nonneg ht h
    rw [max_eq_left h',min_eq_right h',max_eq_left h,min_eq_right h]
    ring
  have h' := mul_nonpos_of_nonneg_of_nonpos ht h
  rw [max_eq_right h',min_eq_left h',max_eq_right h,min_eq_left h]
  ring

/-- 分离第二对方向时，选择不垂直于横轴的投影。严格不等式允许
对第一个系数作任意小的微扰。 -/
theorem tilt_exists {u v : P} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 < t → t • u ≠ v) :
    ∃ k : ℝ, ((tilt k u).1 > 0 ∧ (tilt k v).1 < 0) ∨
      ((tilt k v).1 > 0 ∧ (tilt k u).1 < 0) := by
  obtain ⟨a,b,ha,hb⟩ := separate hu hv h
  have hg : ∀ᶠ c in 𝓝 a, 0 < coord c b u ∧ coord c b v < 0 := by
    have hu' : Continuous (fun c => coord c b u) := by unfold coord; fun_prop
    have hv' : Continuous (fun c => coord c b v) := by unfold coord; fun_prop
    exact (hu'.continuousAt.eventually (eventually_gt_nhds ha)).and
      (hv'.continuousAt.eventually (eventually_lt_nhds hb))
  obtain ⟨c,⟨hc,hc'⟩,hne⟩ :=
    ((hg.filter_mono (nhdsWithin_le_nhds (s := ({a} : Set ℝ)ᶜ))).and
      eventually_mem_nhdsWithin).exists
  have hex : ∃ c : ℝ, c ≠ 0 ∧ 0 < coord c b u ∧ coord c b v < 0 := by
    by_cases hz : a = 0
    · exact ⟨c,hz ▸ (show c ≠ a from hne),hc,hc'⟩
    exact ⟨a,hz,ha,hb⟩
  obtain ⟨d,hd,h₁,h₂⟩ := hex
  refine ⟨b/d,?_⟩
  have htilt (z : P) : (tilt (b/d) z).1 = coord d b z / d := by
    change z.1+b/d*z.2 = (d*z.1+b*z.2)/d
    field_simp
  rw [htilt,htilt]
  rcases lt_or_gt_of_ne hd with hd|hd
  · exact Or.inr ⟨div_pos_of_neg_of_neg h₂ hd,div_neg_of_pos_of_neg h₁ hd⟩
  exact Or.inl ⟨div_pos h₁ hd,div_neg_of_neg_of_pos h₂ hd⟩

def bend (m n s : ℝ) : ℝ := m * max s 0 + n * min s 0

theorem bend_pos {s : ℝ} (hs : 0 < s) (m n : ℝ) : bend m n s = m*s := by
  simp [bend,max_eq_left hs.le,min_eq_right hs.le]

theorem bend_neg {s : ℝ} (hs : s < 0) (m n : ℝ) : bend m n s = n*s := by
  simp [bend,max_eq_right hs.le,min_eq_left hs.le]

end PlaneRays

variable {X : Type*} [MetricSpace X] {x y z : X}

namespace RayChart

def transform (D : RayChart x) {L : P ≃ₜ P} (hL : Homogeneous L) : RayChart x where
  chart := D.chart.trans L.toOpenPartialHomeomorph
  mem := ⟨D.mem,Set.mem_univ _⟩
  zero := by
    change L (D.chart x) = 0
    rw [D.zero]
    simpa using hL 0 le_rfl (0:P)
  ray := by
    intro y p hp hn
    obtain ⟨v,hv⟩ := D.ray p hp hn
    refine ⟨L v,?_⟩
    filter_upwards [hv] with t ht ht'
    exact (congrArg L (ht ht')).trans (hL t ht' v)

theorem move_ray (D : RayChart x) {L : P ≃ₜ P} (hL : Homogeneous L)
    {p : Path x y} {u : P} (hu : LinearRay D.chart p u) :
    LinearRay (D.transform hL).chart p (L u) := by
  filter_upwards [hu] with t ht ht'
  exact (congrArg L (ht ht')).trans (hL t ht' u)


/-- 两条射线的横坐标异号时，局部图像是折线函数。 -/
theorem bend_of_arcs {C : Set X} (D : RayChart x) {p : Path x y} {q : Path x z}
    (hp : Minimizing p) (hq : Minimizing q) (hxy : x ≠ y) (hxz : x ≠ z)
    {u v : P} (hu : LinearRay D.chart p u) (hv : LinearRay D.chart q v)
    (ha : 0 < u.1) (hb : v.1 < 0)
    (hl : ∀ᶠ w in 𝓝 x, w ∈ C ↔ w ∈ Set.range p ∪ Set.range q) :
    ∃ m n : ℝ, ∀ᶠ w in 𝓝 x, w ∈ C ↔ (D.chart w).2 = bend m n (D.chart w).1 := by
  let m := u.2/u.1
  let n := v.2/v.1
  let G := D.transform (shear_hom m n)
  have hu' : shear m n u = (u.1,0) := by
    change (u.1,u.2 - bend m n u.1) = _
    rw [bend_pos ha,show m * u.1 = u.2 from div_mul_cancel₀ _ ha.ne',sub_self]
  have hv' : shear m n v = (v.1,0) := by
    change (v.1,v.2 - bend m n v.1) = _
    rw [bend_neg hb,show n * v.1 = v.2 from div_mul_cancel₀ _ hb.ne,sub_self]
  have hp' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → G.chart (p.extend t) = (t*u.1,0) := by
    filter_upwards [D.move_ray (shear_hom m n) hu] with t ht ht'
    unfold G
    rw [ht ht',hu']
    exact Prod.ext rfl (mul_zero t)
  have hq' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → G.chart (q.extend t) = (t*v.1,0) := by
    filter_upwards [D.move_ray (shear_hom m n) hv] with t ht ht'
    unfold G
    rw [ht ht',hv']
    exact Prod.ext rfl (mul_zero t)
  refine ⟨m,n,?_⟩
  filter_upwards [hl,Axial.on_axis hp hxy hp',Axial.on_axis hq hxz hq',
    Axial.filled G.mem G.zero ha.ne' hp',Axial.filled G.mem G.zero hb.ne hq']
    with w hw h₁ h₂ h₃ h₄
  rw [hw,← sub_eq_zero]
  change _ ↔ (G.chart w).2 = 0
  constructor
  · exact fun h => h.elim h₁ h₂
  intro hw0
  rcases le_total 0 (G.chart w).1 with hw'|hw'
  · exact Or.inl (h₃ hw0 (div_nonneg hw' ha.le))
  exact Or.inr (h₄ hw0 (div_nonneg_of_nonpos hw' hb.le))


theorem horizontal {C : Set X} (D : RayChart x) (h : ShortArcs.At C x) :
    ∃ G : RayChart x, ∀ᶠ w in 𝓝 x, w ∈ C ↔ (G.chart w).2 = 0 := by
  obtain ⟨y,z,p,q,hxy,hxz,hp,hq,hi,hl⟩ := h
  obtain ⟨u,hu⟩ := D.ray p hp hxy
  obtain ⟨v,hv⟩ := D.ray q hq hxz
  obtain ⟨a,b,ha,hb⟩ := separate (D.nonzero hp hxy hu)
    (D.nonzero hq hxz hv) (D.distinct hq hxz hi hu hv)
  have hn : a*a + b*b ≠ 0 := by
    by_cases h' : a = 0
    · have h'' : b ≠ 0 := fun h => by simp [coord,h',h] at ha
      rw [h',zero_mul,zero_add]
      exact mul_ne_zero h'' h''
    exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h') (mul_self_nonneg b)).ne'
  let E := D.transform (rotate_hom a b hn)
  obtain ⟨m,n,hb⟩ := E.bend_of_arcs hp hq hxy hxz
    (D.move_ray (rotate_hom a b hn) hu) (D.move_ray (rotate_hom a b hn) hv) ha hb hl
  refine ⟨E.transform (shear_hom m n),?_⟩
  filter_upwards [hb] with w hw
  change w ∈ C ↔ (E.chart w).2 - bend m n (E.chart w).1 = 0
  rwa [sub_eq_zero]

/-- 在同一张开局部同胚中，两条圈是共用横坐标的两张图。
第一条为横轴，第二条在正负半轴分别有固定斜率。 -/
theorem common {C B : Set X} (D : RayChart x) (hc : ShortArcs.At C x)
    (hd : ShortArcs.At B x) :
    ∃ (e : OpenPartialHomeomorph X P) (m n : ℝ), x ∈ e.source ∧ e x = 0 ∧
      (∀ᶠ w in 𝓝 x, w ∈ C ↔ (e w).2 = 0) ∧
      (∀ᶠ w in 𝓝 x, w ∈ B ↔ (e w).2 = bend m n (e w).1) := by
  obtain ⟨G,hg⟩ := D.horizontal hc
  obtain ⟨y,z,p,q,hxy,hxz,hp,hq,hi,hl⟩ := hd
  obtain ⟨u,hu⟩ := G.ray p hp hxy
  obtain ⟨v,hv⟩ := G.ray q hq hxz
  obtain ⟨k,hk⟩ := tilt_exists (G.nonzero hp hxy hu) (G.nonzero hq hxz hv)
    (G.distinct hq hxz hi hu hv)
  let H := G.transform (tilt_hom k)
  have hu' := G.move_ray (tilt_hom k) hu
  have hv' := G.move_ray (tilt_hom k) hv
  rcases hk with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨m,n,he⟩ := H.bend_of_arcs hp hq hxy hxz hu' hv' ha hb hl
    exact ⟨H.chart,m,n,H.mem,H.zero,hg,he⟩
  have hl' : ∀ᶠ w in 𝓝 x, w ∈ B ↔ w ∈ Set.range q ∪ Set.range p := by
    rwa [Set.union_comm]
  obtain ⟨m,n,he⟩ := H.bend_of_arcs hq hp hxz hxy hv' hu' ha hb hl'
  exact ⟨H.chart,m,n,H.mem,H.zero,hg,he⟩

end RayChart


namespace PlaneRays

def sign (t : ℝ) : F₂ := if 0 < t then 1 else 0

theorem sign_pos {t : ℝ} (ht : 0 < t) : sign t = 1 := by simp [sign,ht]

theorem sign_neg {t : ℝ} (ht : t < 0) : sign t = 0 := by simp [sign,ht.not_gt]

theorem sign_near {t : ℝ} (ht : t ≠ 0) : ∀ᶠ s in 𝓝 t, sign s = sign t := by
  rcases lt_or_gt_of_ne ht with h|h
  · filter_upwards [Iio_mem_nhds h] with s hs
    exact (sign_neg hs).trans (sign_neg h).symm
  filter_upwards [Ioi_mem_nhds h] with s hs
  exact (sign_pos hs).trans (sign_pos h).symm

@[fun_prop]
theorem continuous_bend (m n : ℝ) : Continuous (bend m n) := by unfold bend; fun_prop

@[simp]
theorem bend_zero (m n : ℝ) : bend m n 0 = 0 := by simp [bend]

end PlaneRays

namespace Sides

variable {C : Set X} {ι : Type*} (S : Sides C ι)

/-- 任意额外的局部平直图都可以纳入原图册，原有侧标记不必改变。 -/
def addChart (e : OpenPartialHomeomorph X P)
    (h : ∀ y ∈ e.source, y ∈ C ↔ (e y).2 = 0) : Sides C (Option ι) where
  U i := match i with
    | none => e.source
    | some j => S.U j
  isOpen := by
    rintro (_|j)
    · exact e.open_source
    exact S.isOpen j
  cover x := by
    obtain ⟨i,hi⟩ := S.cover x
    exact ⟨some i,hi⟩
  side i y := match i with
    | none => LocallyFlat.mark (e y)
    | some j => S.side j y
  off := by
    rintro (_|j)
    · exact LocallyFlat.chart_off e h
    exact S.off j
  split := by
    rintro (_|j)
    · exact LocallyFlat.chart_split e h
    exact S.split j

/-- 原图册在任何新横轴图中读出的值，都等于纵坐标的符号加同一个常数。 -/
theorem compare_axis (e : OpenPartialHomeomorph X P) (he : x ∈ e.source)
    (h : ∀ᶠ y in 𝓝 x, y ∈ C ↔ (e y).2 = 0) (i : ι) (hi : x ∈ S.U i) :
    ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ C → S.side i y = a + PlaneRays.sign (e y).2 := by
  let W := {y | y ∈ C ↔ (e y).2 = 0}
  have h₀ : x ∈ (e.restr W).source := ⟨he,mem_interior_iff_mem_nhds.mpr h⟩
  have ha : ∀ y ∈ (e.restr W).source, y ∈ C ↔ (e.restr W y).2 = 0 :=
    fun y hy => show y ∈ W from interior_subset hy.2
  obtain ⟨a,hh⟩ := (S.addChart _ ha).overlap (some i) none x hi h₀
  exact ⟨a,hh.mono fun _ hy hn => sub_eq_iff_eq_add.mp (hy hn)⟩

end Sides

/-- 曲线在局部是一张分段线性图。 -/
structure BendAt (C : Set X) (x : X) (e : OpenPartialHomeomorph X P) (m n : ℝ) : Prop where
  mem : x ∈ e.source
  zero : e x = 0
  graph : ∀ᶠ y in 𝓝 x, y ∈ C ↔ (e y).2 = bend m n (e y).1

namespace BendAt

variable {C : Set X} {e : OpenPartialHomeomorph X P} {m n : ℝ} (h : BendAt C x e m n)

theorem axis (he : x ∈ e.source) (hz : e x = 0)
    (h : ∀ᶠ y in 𝓝 x, y ∈ C ↔ (e y).2 = 0) : BendAt C x e 0 0 :=
  ⟨he,hz,by simpa [bend] using h⟩

include h in
theorem read {ι : Type*} (S : Sides C ι) (i : ι) (hi : x ∈ S.U i) :
    ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ C →
      S.side i y = a + PlaneRays.sign ((e y).2 - bend m n (e y).1) := by
  let G := e.trans (shear m n).toOpenPartialHomeomorph
  have hw : ∀ᶠ y in 𝓝 x, y ∈ C ↔ (G y).2 = 0 := by
    filter_upwards [h.graph] with y hy
    change y ∈ C ↔ (e y).2 - bend m n (e y).1 = 0
    rwa [sub_eq_zero]
  exact S.compare_axis G ⟨h.mem,Set.mem_univ _⟩ hw i hi

include h in
theorem punctured : ∀ᶠ y in 𝓝 x, y ∈ C → y ≠ x → (e y).1 ≠ 0 := by
  filter_upwards [h.graph,e.open_source.mem_nhds h.mem] with y hy hy' hcy hn he
  apply hn
  apply e.injOn hy' h.mem
  rw [h.zero]
  refine Prod.ext he ?_
  change (e y).2 = 0
  simpa only [he,bend_zero] using hy.mp hcy

include h in
theorem sign_occurs (a : F₂) {W : Set X} (hw : W ∈ 𝓝 x) :
    ∃ y ∈ W, y ∈ C ∧ y ≠ x ∧ PlaneRays.sign (e y).1 = a := by
  let f : ℝ → P := fun t => (t,bend m n t)
  have hf : Tendsto f (𝓝 0) (𝓝 (e x)) := by
    have hc : Continuous f := by unfold f; fun_prop
    rw [h.zero]
    have h0 : f 0 = 0 := Prod.ext rfl (bend_zero _ _)
    exact h0 ▸ (hc.continuousAt (x := 0)).tendsto
  have ht := e.map_source h.mem
  have hg : Tendsto (fun t => e.symm (f t)) (𝓝 0) (𝓝 x) := by
    simpa only [Function.comp_def, e.left_inv h.mem] using
      (e.symm.continuousAt ht).tendsto.comp hf
  have hu : ∀ᶠ t : ℝ in 𝓝 0, e.symm (f t) ∈ W ∧ e.symm (f t) ∈ C ∧
      e (e.symm (f t)) = f t := by
    filter_upwards [hg.eventually hw,hg.eventually h.graph,
      hf.eventually (e.open_target.mem_nhds ht)] with t h₁ h₂ h₃
    exact ⟨h₁,h₂.mpr (by rw [e.right_inv h₃]), e.right_inv h₃⟩
  have exists_t : ∃ t, (e.symm (f t) ∈ W ∧ e.symm (f t) ∈ C ∧
      e (e.symm (f t)) = f t) ∧ t ≠ 0 ∧ PlaneRays.sign t = a := by
    rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) a with rfl|rfl
    · obtain ⟨t,ht,hneg⟩ := ((hu.filter_mono (nhdsWithin_le_nhds (s := Iio (0:ℝ)))).and
        eventually_mem_nhdsWithin).exists
      exact ⟨t,ht,(show t < 0 from hneg).ne,sign_neg hneg⟩
    obtain ⟨t,ht,hpos⟩ := ((hu.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact ⟨t,ht,(show 0 < t from hpos).ne',sign_pos hpos⟩
  obtain ⟨t,⟨hw,hc,he⟩,hne,hs⟩ := exists_t
  refine ⟨_,hw,hc,?_,by rw [he];exact hs⟩
  intro heq
  rw [heq,h.zero] at he
  exact hne (congrArg Prod.fst he.symm)

end BendAt

end BKP.Intersection
