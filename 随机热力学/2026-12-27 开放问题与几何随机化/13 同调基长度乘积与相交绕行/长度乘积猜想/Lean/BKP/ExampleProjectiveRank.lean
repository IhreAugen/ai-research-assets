module

public import BKP.ExampleProjectiveMetric
public import BKP.Germ
public import BKP.IntersectionPair

/-!
# 实射影平面的第一模二奇异同调

三个仿射图的两两交叠分成坐标比值正、负两片。正片与公共基点相连。
负片的全部差分只需一条显式闭路作检验。坐标符号给出的局部势在该闭路上的
取值为一，反过来商去这条闭路之后，各图上的任一局部原函数可以粘合。
因此这里直接计算奇异同调，未引用射影空间的同调表。
-/

@[expose] public noncomputable section

namespace BKP.ExampleProjective

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped LinearAlgebra.Projectivization
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

lemma ratio_ne (i j : Fin 3) {p : X} (hi : p ∈ U i) (hj : p ∈ U j) :
    ratio i j p ≠ 0 := div_ne_zero hj hi

lemma mem_of_ratio (i j : Fin 3) {p : X} (h : ratio i j p ≠ 0) :
    p ∈ U j := by
  intro he
  exact h (by rw [ratio,show p.rep j = 0 from he,zero_div])

def label (i : Fin 3) (p : X) : F₂ := if p.rep i < 0 then 1 else 0

lemma label_change (i j : Fin 3) {p : X} (hi : p ∈ U i) (hj : p ∈ U j) :
    label i p - label j p = if ratio i j p < 0 then 1 else 0 := by
  unfold label ratio
  rcases lt_or_gt_of_ne (show p.rep i ≠ 0 from hi) with h | h <;>
    rcases lt_or_gt_of_ne (show p.rep j ≠ 0 from hj) with k | k
  · rw [ite_eq_left h,ite_eq_left k,ite_eq_right (div_pos_of_neg_of_neg k h).not_gt,sub_self]
  · rw [ite_eq_left h,ite_eq_right k.not_gt,ite_eq_left (div_neg_of_pos_of_neg k h),sub_zero]
  · rw [ite_eq_right h.not_gt,ite_eq_left k,ite_eq_left (div_neg_of_neg_of_pos k h)]
    decide
  · rw [ite_eq_right h.not_gt,ite_eq_right k.not_gt,ite_eq_right (div_pos k h).not_gt,sub_self]

/-- 更换射影代表元可以同时翻转三个符号。差分只取决于坐标比值的符号。 -/
def parity : Potential X (Fin 3) F₂ where
  U := U
  isOpen := Uopen
  cover := cover
  value := label
  shifts i j x hi hj := by
    have hc := (ratio_cont i j).continuousAt ((Uopen i).mem_nhds hi)
    have he : ∀ᶠ y in 𝓝 x, (ratio i j y < 0 ↔ ratio i j x < 0) := by
      rcases lt_or_gt_of_ne (ratio_ne i j hi hj) with h | h
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
        exact iff_of_true hy h
      · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
        exact iff_of_false (not_lt_of_ge (le_of_lt hy)) h.not_gt
    filter_upwards [he,(Uopen i).mem_nhds hi,(Uopen j).mem_nhds hj] with y hy yi yj
    have hh : label i y - label j y = label i x - label j x := by
      simp only [label_change i j yi yj,label_change i j hi hj,hy]
    calc
      _ = (label i y - label j y) - (label i x - label j x) + (label j y - label j x) := by abel
      _ = _ := by rw [hh,sub_self,zero_add]

def cornerVector (k : Fin 3) : V := fun j => if k = j then -1 else 1

lemma corner_nonzero (k : Fin 3) : cornerVector k ≠ 0 := by
  intro h
  simpa [cornerVector] using congrFun h k

def corner (k : Fin 3) : X :=
  Projectivization.mk ℝ (cornerVector k) (corner_nonzero k)

lemma corner_mem (k i : Fin 3) : corner k ∈ U i := by
  apply (mk_mem _ _ _).mpr
  unfold cornerVector
  split <;> norm_num

lemma corner_ratio (k i j : Fin 3) :
    ratio i j (corner k) = (if k = j then -1 else 1) / (if k = i then -1 else 1) := by
  rw [corner,ratio_mk]
  rfl

/-- 从公共基点到符号点 [-1:1:1]，去程和回程使用不同的仿射坐标图。 -/
def leg (i : Fin 3) : Path center (corner 0) :=
  stroke i (center_mem i) (corner_mem 0 i)

lemma leg_mem (i : Fin 3) (t : I) : leg i t ∈ U i := stroke_mem i _ _ t

def circuit : Path center center := (leg 0).trans (leg 1).symm

def generatorClass : H1 F₂ X := loopClass F₂ circuit

lemma leg_value (i : Fin 3) :
    parity.onChains (edge F₂ (leg i).toContinuousMap) = label i (corner 0) - label i center := by
  rw [parity.eval_edge, Potential.integral,
    parity.inc_chart _ isPreconnected_univ (i := i)
      (fun t _ => leg_mem i t) (mem_univ _) (mem_univ _)]
  change label i (leg i 1) - label i (leg i 0) = _
  rw [Path.target,Path.source]

theorem detect : parity.functional generatorClass = 1 := by
  change parity.onChains (edge F₂ ((leg 0).trans (leg 1).symm).toContinuousMap) = 1
  rw [Singular.join,Singular.reverse,map_add,map_neg,leg_value,leg_value]
  calc
    _ = (label 0 (corner 0) - label 1 (corner 0)) -
      (label 0 center - label 1 center) := by abel
    _ = _ := by
      rw [label_change _ _ (corner_mem _ _) (corner_mem _ _),
        label_change _ _ (center_mem _) (center_mem _),corner_ratio,center_ratio]
      norm_num

theorem generator_ne : generatorClass ≠ 0 := by
  intro h
  have hh := detect
  rw [h,map_zero] at hh
  exact zero_ne_one hh


lemma U_contract (i : Fin 3) (p : Path center center) (h : ∀ t, p t ∈ U i) :
    loopClass F₂ p = 0 := by
  let _ := distance
  exact Pair.chart_zero (chart i) (U := univ) (Subset.refl _) convex_univ p
    (fun t => ⟨h t,mem_univ _⟩)

section Upper
variable {W : Type*} [AddCommGroup W] [Module F₂ W]
  (E : ChainsMod F₂ X →ₗ[F₂] W)

/-- 在公共基点处把每个原函数规范为零。 -/
lemma primitives :
    ∃ g : Fin 3 → X → W, (∀ i, g i center = 0) ∧
      ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
        E (edge F₂ p.toContinuousMap) = g i y - g i x := by
  choose f hf using fun i => Germ.local_val E center (U i) (center_mem i)
    (U_connected i) (U_contract i)
  refine ⟨fun i x => f i x - f i center,fun i => sub_self _,?_⟩
  intro i x y p hp
  rw [hf i p hp,sub_sub_sub_cancel_right]

/-- 同一符号片内可直接用一条仿射线段比较两个原函数。 -/
lemma move {g : Fin 3 → X → W}
    (hg : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
      E (edge F₂ p.toContinuousMap) = g i y - g i x)
    (i j : Fin 3) {p q : X} (hp : p ∈ U i) (hq : q ∈ U i)
    {s : Set ℝ} (hs : Convex ℝ s) (h0 : 0 ∉ s)
    (hs₁ : ratio i j p ∈ s) (hs₂ : ratio i j q ∈ s)
    (h : g i p = g j p) : g i q = g j q := by
  have he : ∀ t, stroke i hp hq t ∈ U j := by
    intro t
    apply mem_of_ratio i j
    rw [stroke_ratio]
    intro ha
    apply h0
    rw [← ha]
    exact hs hs₁ hs₂ (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have hq' := hg i (stroke i hp hq) (stroke_mem i hp hq)
  rw [hg j _ he,h] at hq'
  exact (sub_left_inj.mp hq').symm


/-- 负片的三项协调条件中只需检验一项。点 [-1:1:1] 给出 01、02 两项，
再经 [1:-1:1] 传到 12。 -/
lemma agree {g : Fin 3 → X → W}
    (hg₀ : ∀ i, g i center = 0)
    (hg : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
      E (edge F₂ p.toContinuousMap) = g i y - g i x)
    (he : E generatorClass.val = 0) :
    ∀ (i j : Fin 3) (p : X), p ∈ U i → p ∈ U j → g i p = g j p := by
  have hp (i j : Fin 3) (p : X) (hi : p ∈ U i) (hr : 0 < ratio i j p) :
      g i p = g j p :=
    move E hg i j (center_mem i) hi (convex_Ioi 0) (by simp)
      (by rw [center_ratio]; exact one_pos) hr (by rw [hg₀,hg₀])
  let A (i j : Fin 3) := ∀ (p : X), p ∈ U i → p ∈ U j → g i p = g j p
  have hn (i j k : Fin 3) (hk : ratio i j (corner k) < 0)
      (heq : g i (corner k) = g j (corner k)) : A i j := by
    intro p hi hj
    rcases lt_or_gt_of_ne (ratio_ne i j hi hj) with h | h
    · exact move E hg i j (corner_mem k i) hi (convex_Iio 0) (by simp) hk h heq
    exact hp i j p hi h
  have h01 : A 0 1 := by
    apply hn 0 1 0 (by norm_num [corner_ratio])
    change E (edge F₂ ((leg 0).trans (leg 1).symm).toContinuousMap) = 0 at he
    rw [Singular.join,Singular.reverse,map_add,map_neg,hg 0 _ (leg_mem 0),
      hg 1 _ (leg_mem 1),hg₀,hg₀,sub_zero,sub_zero,← sub_eq_add_neg,sub_eq_zero] at he
    exact he
  have h02 : A 0 2 := by
    apply hn 0 2 0 (by norm_num [corner_ratio])
    exact (h01 _ (corner_mem 0 0) (corner_mem 0 1)).trans
      (hp 1 2 _ (corner_mem 0 1) (by norm_num [corner_ratio]))
  have h12 : A 1 2 := by
    apply hn 1 2 1 (by norm_num [corner_ratio])
    exact (h01 _ (corner_mem 1 0) (corner_mem 1 1)).symm.trans
      (h02 _ (corner_mem 1 0) (corner_mem 1 2))
  intro i j
  fin_cases i <;> fin_cases j
  · exact fun _ _ _ => rfl
  · exact h01
  · exact h02
  · exact fun x hi hj => (h01 x hj hi).symm
  · exact fun _ _ _ => rfl
  · exact h12
  · exact fun x hi hj => (h02 x hj hi).symm
  · exact fun x hi hj => (h12 x hj hi).symm
  · exact fun _ _ _ => rfl

theorem vanishes (he : E generatorClass.val = 0) (z : H1 F₂ X) : E z.val = 0 := by
  obtain ⟨g,hg₀,hg⟩ := primitives E
  let f := fun x => g (cover x).choose x
  have heq (i : Fin 3) (x : X) (hi : x ∈ U i) : g i x = f x :=
    agree E hg₀ hg he i _ x hi (cover x).choose_spec
  apply Germ.zero_on_cycles E f _ z
  intro x
  obtain ⟨i,hi⟩ := cover x
  refine ⟨U i,(Uopen i).mem_nhds hi,?_⟩
  intro a b p hp
  have ha : a ∈ U i := by simpa using hp 0
  have hb : b ∈ U i := by simpa using hp 1
  rw [hg i _ hp,heq i b hb,heq i a ha]

end Upper

/-- 将生成元的张成空间商掉之后，任一循环都映到零。 -/
theorem spans : Submodule.span F₂ {generatorClass} = ⊤ := by
  let D := Submodule.span F₂ {generatorClass.val}
  have he : D.mkQ generatorClass.val = 0 :=
    (Submodule.Quotient.mk_eq_zero D).mpr (Submodule.subset_span (mem_singleton _))
  apply top_unique
  intro z _
  have hz : z.val ∈ D := (Submodule.Quotient.mk_eq_zero D).mp (vanishes D.mkQ he z)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hz
  exact Submodule.mem_span_singleton.mpr ⟨a,Subtype.ext ha⟩

theorem rank_one : modTwoRank X = 1 := by
  have h := finrank_span_singleton (K := F₂) generator_ne
  rw [spans,finrank_top] at h
  exact h

end BKP.ExampleProjective
