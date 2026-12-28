module

public import BKP.LevelHits
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Connected.Clopen

/-!
# 局部两侧与模二交数

在每个小邻域内用一位数区分曲线的两侧。重叠处允许换边，从而不要求
曲线具有全局法向量。沿一条奇异边拼接局部增量，在参数方形上作两次
连通归纳，证明三角形边界的增量为零。这就给出奇异同调上的线性泛函。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

variable {X ι R : Type*} [TopologicalSpace X]

/-- 连通集上局部常值的函数为常值。不要求值域有拓扑。 -/
theorem constant_on {Y A : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsPreconnected s) (g : Y → A)
    (hg : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, g y = g x) {a b : Y} (ha : a ∈ s) (hb : b ∈ s) :
    g a = g b :=
  hs.induction₂ (fun a b => g a = g b)
    (fun x hx => (hg x hx).mono fun _ h => h.symm)
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) ha hb

theorem constant_of_local {Y A : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (g : Y → A) (hg : ∀ x, ∀ᶠ y in 𝓝 x, g y = g x) (a b : Y) : g a = g b :=
  constant_on isPreconnected_univ g (fun x _ => (hg x).filter_mono nhdsWithin_le_nhds)
    (mem_univ a) (mem_univ b)

/-- 局部势在重叠处相差局部常数。势本身可以跳跃。 -/
structure Potential (X ι R : Type*) [TopologicalSpace X] [CommRing R] where
  U : ι → Set X
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  value : ι → X → R
  shifts : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, value i y - value i x = value j y - value j x

namespace Potential

variable [CommRing R] (A : Potential X ι R) (p : C(I, X))

/-- g 在 t 附近的差分等于任一可用的局部势差。 -/
def Fits (g : I → R) (t : I) : Prop :=
  ∀ i, p t ∈ A.U i → ∀ᶠ u in 𝓝 t, g u - g t = A.value i (p u) - A.value i (p t)

private def Reach (a b : I) : Prop := ∃ g, ∀ t ∈ Icc a b, A.Fits p g t

private theorem reach_near (a : I) :
    ∀ᶠ b in 𝓝 a, A.Reach p a b ∧ A.Reach p b a := by
  obtain ⟨i, hi⟩ := A.cover (p a)
  have hh : p ⁻¹' A.U i ∈ 𝓝 a := (A.isOpen i).preimage p.continuous |>.mem_nhds hi
  obtain ⟨l, r, ha, hU, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hh
  have hg (t : I) (ht : t ∈ Icc l r) : A.Fits p (A.value i ∘ p) t :=
    fun j hj => p.continuous.continuousAt.eventually (A.shifts i j (p t) (hsub ht) hj)
  filter_upwards [hU] with b hb
  exact ⟨⟨_, fun t ht => hg t (Icc_subset_Icc ha.1 hb.2 ht)⟩,
    ⟨_, fun t ht => hg t (Icc_subset_Icc hb.1 ha.2 ht)⟩⟩

private theorem reach_trans (a b d : I) (h : A.Reach p a b) (k : A.Reach p b d) :
    A.Reach p a d := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hf⟩ := k
  rcases le_or_gt b a with hba | hab
  · exact ⟨f, fun t ht => hf t (Icc_subset_Icc hba le_rfl ht)⟩
  rcases le_or_gt d b with hdb | hbd
  · exact ⟨g, fun t ht => hg t (Icc_subset_Icc le_rfl hdb ht)⟩
  let u := fun s => if s ≤ b then g s - g b else f s - f b
  refine ⟨u, ?_⟩
  intro t ht i hi
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · filter_upwards [Iio_mem_nhds hlt, hg t ⟨ht.1, hlt.le⟩ i hi] with s hs he
    rw [← he]
    simp [u, hlt.le, (show s < b from hs).le]
  · filter_upwards [hg t ⟨hab.le, le_rfl⟩ i hi, hf t ⟨le_rfl, hbd.le⟩ i hi] with s hs hf'
    by_cases hst : s ≤ t
    · simp [u, hst, hs]
    simp [u, hst, hf']
  · filter_upwards [Ioi_mem_nhds hgt, hf t ⟨hgt.le, ht.2⟩ i hi] with s hs he
    rw [← he]
    simp [u, hgt.not_ge, (show b < s from hs).not_ge]

/-- 任意连续路径均有原函数。构造只沿参数区间延拓，不取可微性或有限长度。 -/
theorem primitive_exists : ∃ g, ∀ t, A.Fits p g t := by
  obtain ⟨g, hg⟩ := PreconnectedSpace.induction₂' (A.Reach p)
    (A.reach_near p) ⟨A.reach_trans p⟩ 0 1
  exact ⟨g, fun t => hg t ⟨bot_le, le_top⟩⟩

def primitive : I → R := Classical.choose (A.primitive_exists p)

theorem primitive_fits (t : I) : A.Fits p (A.primitive p) t :=
  Classical.choose_spec (A.primitive_exists p) t

/-- 从 u 到 v 的交数增量。 -/
def inc (u v : I) := A.primitive p v - A.primitive p u

theorem inc_add (u v w : I) : A.inc p u v + A.inc p v w = A.inc p u w := by
  unfold inc
  abel

private theorem exchange {a b c d : R} (h : a - b = c - d) : a - c = b - d := by
  calc
    _ = (a - b) - (c - d) + (b - d) := by abel
    _ = _ := by rw [h, sub_self, zero_add]

theorem inc_chart {i : ι} {s : Set I} (hs : IsPreconnected s)
    (hp : MapsTo p s (A.U i)) {a b : I} (ha : a ∈ s) (hb : b ∈ s) :
    A.inc p a b = A.value i (p b) - A.value i (p a) := by
  have he := constant_on hs (fun x => A.primitive p x - A.value i (p x)) (by
    intro x hx
    filter_upwards [(A.primitive_fits p x i (hp hx)).filter_mono nhdsWithin_le_nhds] with y hy
    exact exchange hy) hb ha
  exact exchange he


def integral := A.inc p 0 1

theorem integral_const (x : X) : A.integral (ContinuousMap.const I x) = 0 := by
  obtain ⟨i, hi⟩ := A.cover x
  rw [integral, A.inc_chart _ isPreconnected_univ (i := i) (fun _ _ => hi)
    (mem_univ _) (mem_univ _)]
  exact sub_self _

variable (H : C(I × I, X))

private def vertical (s : I) : C(I, X) := ⟨fun t => H (s, t), by fun_prop⟩
private def horizontal (t : I) : C(I, X) := ⟨fun s => H (s, t), by fun_prop⟩

private def Box (x y a b : I) : Prop :=
  A.inc (vertical H x) a b + A.inc (horizontal H b) x y =
    A.inc (horizontal H a) x y + A.inc (vertical H y) a b

private theorem box_vsymm {x y a b : I} (h : A.Box H x y a b) : A.Box H x y b a := by
  unfold Box inc at *
  linear_combination -h

private theorem box_hsymm {x y a b : I} (h : A.Box H x y a b) : A.Box H y x a b := by
  unfold Box inc at *
  linear_combination -h

private theorem box_vadd {x y a b d : I}
    (h : A.Box H x y a b) (k : A.Box H x y b d) : A.Box H x y a d := by
  unfold Box inc at *
  linear_combination h + k

private theorem box_hadd {x y z a b : I}
    (h : A.Box H x y a b) (k : A.Box H y z a b) : A.Box H x z a b := by
  unfold Box inc at *
  linear_combination h + k

/-- 足够小的矩形整个落在同一邻域，边界上四个增量只剩角点的势差。 -/
private theorem small_box (x a : I) :
    ∀ᶠ b in 𝓝 a, ∀ᶠ y in 𝓝 x, A.Box H x y a b := by
  obtain ⟨i, hi⟩ := A.cover (H (x, a))
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp
    (((A.isOpen i).preimage H.continuous).mem_nhds hi)
  obtain ⟨l, r, hx, hw, hu⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  obtain ⟨m, n, ha, hk, hv⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  have h₁ (z : I) (hz : z ∈ Icc l r) : MapsTo (vertical H z) (Icc m n) (A.U i) :=
    fun t ht => hsub (show (z, t) ∈ U ×ˢ V from ⟨hu hz, hv ht⟩)
  have h₂ (t : I) (ht : t ∈ Icc m n) : MapsTo (horizontal H t) (Icc l r) (A.U i) :=
    fun z hz => hsub (show (z, t) ∈ U ×ˢ V from ⟨hu hz, hv ht⟩)
  filter_upwards [hk] with b hb
  filter_upwards [hw] with y hy
  rw [Box, A.inc_chart _ isPreconnected_Icc (h₁ _ hx) ha hb,
    A.inc_chart _ isPreconnected_Icc (h₂ _ hb) hx hy,
    A.inc_chart _ isPreconnected_Icc (h₂ _ ha) hx hy,
    A.inc_chart _ isPreconnected_Icc (h₁ _ hy) ha hb]
  simp only [vertical, horizontal, ContinuousMap.coe_mk]
  abel

/-- 先沿竖向把小矩形拼成窄条，再沿横向拼完整个方形。 -/
private theorem box (x y a b : I) : A.Box H x y a b := by
  have hv (z c d : I) : ∀ᶠ w in 𝓝 z, A.Box H z w c d := by
    apply PreconnectedSpace.induction₂' (fun c d => ∀ᶠ w in 𝓝 z, A.Box H z w c d)
    · intro t
      filter_upwards [A.small_box H z t] with u hu
      exact ⟨hu, hu.mono (fun _ h => A.box_vsymm H h)⟩
    · exact ⟨fun _ _ _ h k => (h.and k).mono fun _ h => A.box_vadd H h.1 h.2⟩
  apply PreconnectedSpace.induction₂' (fun z w => A.Box H z w a b)
  · intro z
    filter_upwards [hv z a b] with w hw
    exact ⟨hw, A.box_hsymm H hw⟩
  exact ⟨fun _ _ _ h k => A.box_hadd H h k⟩

/-- 把 (s,t) 折到 (min(s,t),t)，方形一边变为常值，另三边正是奇异三角形。 -/
theorem triangle (f : C(Triangle, X)) :
    A.integral (f.comp front) + A.integral (f.comp back) = A.integral (f.comp diag) := by
  let Q : C(I × I, X) :=
    ⟨fun z => f ⟨(min z.1 z.2, z.2), min_le_right _ _⟩, by fun_prop⟩
  have hv : vertical Q 0 = f.comp front := by
    ext t
    change f _ = f _
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_left (show (0 : I) ≤ t from bot_le)) rfl)
  have hh : horizontal Q 1 = f.comp back := by
    ext t
    change f _ = f _
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_left (show t ≤ (1 : I) from le_top)) rfl)
  have hc : horizontal Q 0 = ContinuousMap.const I (f (front 0)) := by
    ext t
    change f _ = f _
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_right (show (0 : I) ≤ t from bot_le)) rfl)
  have hd : vertical Q 1 = f.comp diag := by
    ext t
    change f _ = f _
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_right (show t ≤ (1 : I) from le_top)) rfl)
  have he := A.box Q 0 1 0 1
  change A.integral (vertical Q 0) + A.integral (horizontal Q 1) =
    A.integral (horizontal Q 0) + A.integral (vertical Q 1) at he
  rwa [hv, hh, hc, hd, integral_const, zero_add] at he

/-- 对奇异一链逐边求和，三角形边界映为零，故映射下降到商。 -/
def onChains : ChainsMod R X →ₗ[R] R := by
  let L := Finsupp.linearCombination R A.integral
  have he (f : C(I, X)) : L (generator R f) = A.integral f := by
    unfold L
    rw [generator, Finsupp.linearCombination_single, one_smul]
  have hl : boundaries R X ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    change L (face R f) = 0
    rw [face, map_sub, map_add, he, he, he, A.triangle, sub_self]
  exact (boundaries R X).liftQ L hl

def functional : H1 R X →ₗ[R] R := A.onChains.comp (cyclesMod R X).subtype

theorem eval_loop {x : X} (q : Path x x) :
    A.functional (loopClass R q) = A.integral q.toContinuousMap := by
  change Finsupp.linearCombination R A.integral (generator R q.toContinuousMap) = _
  rw [generator, Finsupp.linearCombination_single, one_smul]

end Potential

/-! ## 曲线的局部两侧

假设每个曲线上点有任意小的邻域，其去曲线部分由两个非空连通片组成，
并且局部标签在曲线外局部常值。下面从这些事实推出换标在重叠处局部
一致。无需预先给出片与片之间的换标表。
-/

/-- 可识别的局部两侧条件。每个图中的侧标记只在曲线外有意义。
可以用任意个这样的图覆盖，包含完全不碰曲线的图。 -/
structure Sides (C : Set X) (ι : Type*) where
  U : ι → Set X
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  side : ι → X → F₂
  off : ∀ i x, x ∈ U i → x ∉ C → ∀ᶠ y in 𝓝 x, y ∉ C ∧ side i y = side i x
  split : ∀ i x, x ∈ U i → x ∈ C → ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧
    ∀ a : F₂, IsConnected {y | y ∈ V ∧ y ∉ C ∧ side i y = a}

namespace Sides

variable {C : Set X} (S : Sides C ι)

include S in
theorem dense_off : Dense Cᶜ := by
  intro x
  by_cases hx : x ∈ C
  · obtain ⟨i, hi⟩ := S.cover x
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨V, _, hs, hV⟩ := S.split i x hi hx W hw
    obtain ⟨y, hy, hy', _⟩ := (hV 0).nonempty
    exact ⟨y, hs hy, hy'⟩
  exact subset_closure hx

/-- 两个图的侧标记之差在曲线外、靠近指定交叠点处为常数。
因为任一片连通，另一标记在其上只能取一个值。两种值都出现，故换标是置换。 -/
theorem overlap (i j : ι) (x : X) (hi : x ∈ S.U i) (hj : x ∈ S.U j) :
    ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ C → S.side i y - S.side j y = a := by
  by_cases hx : x ∈ C
  · obtain ⟨V, hv, hV, hs⟩ := S.split i x hi hx (S.U j) ((S.isOpen j).mem_nhds hj)
    choose z hz using fun a => (hs a).nonempty
    let v := fun a => S.side j (z a)
    have he (y : X) (hy : y ∈ V) (hy' : y ∉ C) : S.side j y = v (S.side i y) := by
      apply constant_on (hs (S.side i y)).isPreconnected (S.side j) _
        (show y ∈ _ from ⟨hy, hy', rfl⟩) (hz _)
      intro w hw
      exact ((S.off j w (hV hw.1) hw.2.1).mono (fun _ h => h.2)).filter_mono nhdsWithin_le_nhds
    have hon : Function.Surjective v := by
      intro a
      obtain ⟨W, _, hW, hW'⟩ := S.split j x hj hx V hv
      obtain ⟨y, hy, hy', hya⟩ := (hW' a).nonempty
      exact ⟨S.side i y, (he y (hW hy) hy').symm.trans hya⟩
    have hin := Finite.injective_iff_surjective.mpr hon
    have hperm : ∀ a b : F₂, a ≠ b → 1 - b = 0 - a := by decide
    have hdiff (a : F₂) : a - v a = 0 - v 0 := by
      rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) a with rfl | rfl
      · rfl
      exact hperm _ _ (hin.ne zero_ne_one)
    refine ⟨0 - v 0, ?_⟩
    filter_upwards [hv] with y hy
    intro hy'
    rw [he y hy hy', hdiff]
  · refine ⟨S.side i x - S.side j x, ?_⟩
    filter_upwards [S.off i x hi hx, S.off j x hj hx] with y h₁ h₂
    exact fun _ => by rw [h₁.2, h₂.2]

open Classical in
def gauge (x y : X) : F₂ :=
  if x ∈ C then S.side (Classical.choose (S.cover x)) y else 0

theorem germ (i : ι) (x : X) (hi : x ∈ S.U i) :
    ∃ a : F₂, ∀ᶠ y in 𝓝 x, y ∉ C → S.side i y - S.gauge x y = a := by
  classical
  by_cases hx : x ∈ C
  · simp only [gauge, ite_eq_left hx]
    exact S.overlap _ _ _ hi (Classical.choose_spec (S.cover x))
  refine ⟨S.side i x, ?_⟩
  filter_upwards [S.off i x hi hx] with y hy
  exact fun _ => by simp [gauge, hx, hy.2]

open Classical in
/-- 在曲线上任取一个参照图，记录本图相对参照图是否换边。 -/
def potentialValue (i : ι) (x : X) : F₂ :=
  if h : x ∈ S.U i then Classical.choose (S.germ i x h) else 0

private theorem value_germ (i : ι) (x : X) (hi : x ∈ S.U i) :
    ∀ᶠ y in 𝓝 x, y ∉ C → S.side i y - S.gauge x y = S.potentialValue i x := by
  rw [potentialValue, dite_eq_left hi]
  exact Classical.choose_spec (S.germ i x hi)

theorem value_off (i : ι) (x : X) (hi : x ∈ S.U i) (hc : x ∉ C) :
    S.potentialValue i x = S.side i x := by
  have h := mem_of_mem_nhds (S.value_germ i x hi) hc
  simpa [gauge, hc] using h.symm

private theorem value_overlap (i j : ι) (x : X) (hi : x ∈ S.U i) (hj : x ∈ S.U j) :
    ∀ᶠ y in 𝓝 x, y ∉ C →
      S.side i y - S.side j y = S.potentialValue i x - S.potentialValue j x := by
  filter_upwards [S.value_germ i x hi, S.value_germ j x hj] with y hy hz
  intro ho
  rw [← hy ho, ← hz ho, sub_sub_sub_cancel_right]

/-- 延拓至曲线后的局部势。允许绕曲线一周回到相反的局部侧标记。 -/
def potential : Potential X ι F₂ where
  U := S.U
  isOpen := S.isOpen
  cover := S.cover
  value := S.potentialValue
  shifts i j x hi hj := by
    filter_upwards [eventually_eventually_nhds.mpr (S.value_overlap i j x hi hj),
      (S.isOpen i).mem_nhds hi, (S.isOpen j).mem_nhds hj] with y hy hyi hyj
    have h := hy.and (S.value_overlap i j y hyi hyj)
    obtain ⟨z, hz, hz', hz''⟩ := S.dense_off.inter_nhds_nonempty h
    exact Potential.exchange ((hz'' hz).symm.trans (hz' hz))

def parity : H1 F₂ X →ₗ[F₂] F₂ := S.potential.functional

end Sides

/-! ## 有限个横截点的计数

以 [0,1) 为参数。若起点就在交点上，入射侧取自 1 的左邻域，
出射侧取自 0 的右邻域，既不漏计也不重复计。
-/

def cyclic (t : I) : I := if t = 1 then 0 else t

def incoming (t : I) : I := if t = 0 then 1 else t

theorem cyclic_lt (t : I) : cyclic t < 1 := by
  unfold cyclic
  split_ifs with h
  · exact zero_lt_one
  exact lt_of_le_of_ne le_top h

theorem eval_cyclic {x : X} (p : Path x x) (t : I) : p (cyclic t) = p t := by
  unfold cyclic
  split_ifs with h
  · subst t
    rw [p.source, p.target]
  rfl

namespace Potential

variable [CommRing R] (A : Potential X ι R) {x : X} (p : Path x x)

/-- 在 j 处，小图中的势从 a 变为 a+w。曲线上的值允许任意。 -/
def Jumps (j : I) (w : R) : Prop :=
  ∃ i, p j ∈ A.U i ∧ ∃ a : R,
    (∀ᶠ u in 𝓝 (incoming j), u < incoming j → A.value i (p u) = a) ∧
    (∀ᶠ u in 𝓝 j, j < u → A.value i (p u) = a + w)

def Quiet (t : I) : Prop :=
  ∃ i, p t ∈ A.U i ∧ ∀ᶠ u in 𝓝 t, A.value i (p u) = A.value i (p t)

private def step (j : I) (k w : R) (u : I) : R :=
  if u = j then k else if u < j then 0 else if j = 0 ∧ u = 1 then k + w else w

private theorem step_ends {j : I} (hj : j < 1) (k w : R) :
    step j k w 1 - step j k w 0 = w := by
  by_cases h : j = 0
  · subst j
    simp [step]
  have hpos : (0 : I) < j := lt_of_le_of_ne bot_le (Ne.symm h)
  simp [step, hj.ne', hj.not_gt, h, hpos, hpos.ne]

private theorem step_stable {t j : I} (hj : j < 1) (hne : cyclic t ≠ j) (k w : R) :
    ∀ᶠ u in 𝓝 t, step j k w u = step j k w t := by
  have hnj : t ≠ j := by
    intro h
    subst t
    exact hne (by simp [cyclic, hj.ne])
  rcases lt_or_gt_of_ne hnj with ht | ht
  · filter_upwards [Iio_mem_nhds ht] with u hu
    have hu' : u < j := hu
    simp [step, ht.ne, ht, hu'.ne, hu']
  by_cases h : j = 0
  · have ht1 : t ≠ 1 := fun he => hne (by rw [cyclic, ite_eq_left he, h])
    have hlt : t < 1 := lt_of_le_of_ne le_top ht1
    filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds hlt] with u hu huv
    have hu' : j < u := hu
    have hu1 : u ≠ 1 := (show u < 1 from huv).ne
    simp [step, ht.ne', ht.not_gt, ht1, hu'.ne', hu'.not_gt, hu1]
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have hu' : j < u := hu
  simp [step, ht.ne', ht.not_gt, h, hu'.ne', hu'.not_gt]

private theorem inc_near (i : ι) (t : I) (ht : p t ∈ A.U i) :
    ∀ᶠ u in 𝓝 t, A.inc p.toContinuousMap t u = A.value i (p u) - A.value i (p t) :=
  A.primitive_fits p.toContinuousMap t i ht

private theorem follow_jump {j : I} (hj : j < 1) (w : R) (h : A.Jumps p j w) :
    ∃ k : R, ∀ t, cyclic t = j →
      ∀ᶠ u in 𝓝 t, A.inc p.toContinuousMap t u = step j k w u - step j k w t := by
  obtain ⟨i, hi, a, hleft, hright⟩ := h
  let k := A.value i (p j) - a
  refine ⟨k, ?_⟩
  intro t ht
  by_cases ht1 : t = 1
  · subst t
    have hj0 : j = 0 := by simpa [cyclic] using ht.symm
    clear ht
    subst j
    have hp : p 1 = p 0 := p.target.trans p.source.symm
    have hi' : p 1 ∈ A.U i := hp.symm ▸ hi
    rw [show incoming 0 = 1 by simp [incoming]] at hleft
    filter_upwards [A.inc_near p i 1 hi', hleft, Ioi_mem_nhds (show (0:I) < 1 by simp)]
      with u hu hl hu0
    rw [hu, hp]
    rcases eq_or_lt_of_le (show u ≤ (1 : I) from le_top) with rfl | hu1
    · rw [hp, sub_self, sub_self]
    have u0 : (0 : I) < u := hu0
    rw [hl hu1]
    simp [step, u0.ne', hu1.ne, k]
  have htj : t = j := by simpa [cyclic, ht1] using ht
  subst t
  have hleft' : ∀ᶠ u in 𝓝 j, u < j → A.value i (p u) = a := by
    by_cases hj0 : j = 0
    · subst j
      exact Eventually.of_forall fun u hu => False.elim (not_lt_of_ge bot_le hu)
    simpa [incoming, hj0] using hleft
  filter_upwards [A.inc_near p i j hi, hleft', hright, Iio_mem_nhds hj]
    with u hu hl hr hu1
  rw [hu]
  have u1 : u ≠ 1 := (show u < 1 from hu1).ne
  rcases lt_trichotomy u j with hlt | rfl | hgt
  · rw [hl hlt]
    simp [step, hlt.ne, hlt, k]
  · rw [sub_self, sub_self]
  rw [hr hgt]
  simp [step, hgt.ne', hgt.not_gt, u1, k]
  abel

/-- 闭路在每个指定点的势增量为 w，其他位置局部不变。
减去相应的有限个阶跃项，原函数沿参数区间成为常数。 -/
theorem count_jumps (T : Finset I) (w : I → R) (hT : ∀ j ∈ T, j < 1)
    (hj : ∀ j ∈ T, A.Jumps p j (w j))
    (hq : ∀ t, cyclic t ∉ T → A.Quiet p t) :
    A.functional (loopClass R p) = ∑ j ∈ T, w j := by
  have choose_k (j : I) : ∃ k : R, j ∈ T → ∀ t, cyclic t = j →
      ∀ᶠ u in 𝓝 t, A.inc p.toContinuousMap t u = step j k (w j) u - step j k (w j) t := by
    by_cases hm : j ∈ T
    · obtain ⟨k, hk⟩ := A.follow_jump p (hT _ hm) (w j) (hj _ hm)
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, fun h => (hm h).elim⟩
  choose k hk using choose_k
  let g := fun (j u : I) => step j (k j) (w j) u
  let f := fun u => ∑ j ∈ T, g j u
  have hnear (t : I) :
      ∀ᶠ u in 𝓝 t, A.inc p.toContinuousMap t u = f u - f t := by
    have ho : ∀ᶠ u in 𝓝 t, ∀ j ∈ T, cyclic t ≠ j → g j u = g j t := by
      apply (eventually_all_finset T).mpr
      intro j hj'
      by_cases hne : cyclic t ≠ j
      · exact (step_stable (hT _ hj') hne (k j) (w j)).mono (fun _ h _ => h)
      exact Eventually.of_forall (fun _ hn => (hne hn).elim)
    by_cases hm : cyclic t ∈ T
    · filter_upwards [ho, hk _ hm t rfl] with u hu ht
      unfold f
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem _ hm]
      · exact ht
      intro j hj' hne
      exact sub_eq_zero.mpr (hu j hj' (Ne.symm hne))
    obtain ⟨i, hi, hconst⟩ := hq _ hm
    filter_upwards [ho, A.inc_near p i t hi, hconst] with u hu ht hc
    have he : f u = f t := Finset.sum_congr rfl fun j hj' =>
      hu j hj' (fun h => hm (h.symm ▸ hj'))
    rw [ht, hc, he, sub_self, sub_self]
  have h := constant_of_local (fun t => A.primitive p.toContinuousMap t - f t)
    (fun t => (hnear t).mono (fun _ hu => exchange hu)) 1 0
  rw [A.eval_loop, integral, inc, exchange h]
  unfold f
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j hj' => step_ends (hT _ hj') _ _)

end Potential

namespace Sides

variable {C : Set X} (S : Sides C ι) {x : X} (p : Path x x)

/-- 单个参数处的横截条件。两侧分别落在局部图中两个不同的连通片。
在参数 0 处，入射侧使用参数 1 的左邻域。 -/
def Crosses (j : I) : Prop :=
  ∃ i, p j ∈ S.U i ∧ ∃ a : F₂,
    (∀ᶠ u in 𝓝 (incoming j), u < incoming j → p u ∉ C ∧ S.side i (p u) = a) ∧
    (∀ᶠ u in 𝓝 j, j < u → p u ∉ C ∧ S.side i (p u) = a + 1)

theorem crossing_jump (j : I) (h : S.Crosses p j) : S.potential.Jumps p j 1 := by
  obtain ⟨i, hi, a, hl, hr⟩ := h
  have he : p (incoming j) = p j := by
    by_cases hj : j = 0
    · subst j
      simp [incoming]
    simp [incoming, hj]
  have hn : ∀ᶠ u in 𝓝 (incoming j), p u ∈ S.U i :=
    p.continuous.continuousAt.eventually ((S.isOpen i).mem_nhds (he.symm ▸ hi))
  have hn' : ∀ᶠ u in 𝓝 j, p u ∈ S.U i :=
    p.continuous.continuousAt.eventually ((S.isOpen i).mem_nhds hi)
  refine ⟨i, hi, a, ?_, ?_⟩
  · filter_upwards [hn, hl] with u hu hy
    intro h
    exact (S.value_off i _ hu (hy h).1).trans (hy h).2
  filter_upwards [hn', hr] with u hu hy
  intro h
  exact (S.value_off i _ hu (hy h).1).trans (hy h).2

theorem quiet_off (t : I) (ht : p t ∉ C) : S.potential.Quiet p t := by
  obtain ⟨i, hi⟩ := S.cover (p t)
  have hn : ∀ᶠ u in 𝓝 t, p u ∈ S.U i :=
    p.continuous.continuousAt.eventually ((S.isOpen i).mem_nhds hi)
  refine ⟨i, hi, ?_⟩
  filter_upwards [hn, p.continuous.continuousAt.eventually (S.off i _ hi ht)] with u hu hy
  exact (S.value_off i _ hu hy.1).trans (hy.2.trans (S.value_off i _ hi ht).symm)

/-- 横截闭路的奇异同调配对即其交点参数的奇偶，半开区间只计起点一次。 -/
theorem parity_count (T : Finset I) (hT : ∀ j, j ∈ T ↔ j < 1 ∧ p j ∈ C)
    (hc : ∀ j ∈ T, S.Crosses p j) : S.parity (loopClass F₂ p) = T.card := by
  have hq (t : I) (ht : cyclic t ∉ T) : S.potential.Quiet p t :=
    S.quiet_off p t (fun h => ht ((hT _).mpr ⟨cyclic_lt t, (eval_cyclic p t).symm ▸ h⟩))
  exact (S.potential.count_jumps p T (fun _ => 1)
    (fun j hj => ((hT j).mp hj).1) (fun j hj => S.crossing_jump p j (hc j hj)) hq).trans
    (by simp)

theorem null_even (T : Finset I) (hT : ∀ j, j ∈ T ↔ j < 1 ∧ p j ∈ C)
    (hc : ∀ j ∈ T, S.Crosses p j) (hn : loopClass F₂ p = 0) : Even T.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← S.parity_count p T hT hc, hn, map_zero]

theorem disjoint_zero (h : ∀ t, p t ∉ C) : S.parity (loopClass F₂ p) = 0 := by
  have he := S.parity_count p ∅ (by simp [h]) (by simp)
  simpa using he

end Sides

namespace Sides

variable {a b : X} {q : Path a a} (S : Sides (Set.range q) ι) (p : Path b b)

/-- 从沿 q 记录的交点改为沿 p 记录。两个半开参数区间上的单射性保证
这一改标既不重复计数也不遗漏。 -/
theorem parity_hits (hq : Set.InjOn q (Ico 0 1)) (hp : Set.InjOn p (Ico 0 1))
    (hc : ∀ t, t < 1 → p t ∈ Set.range q → S.Crosses p t)
    (T : Finset I) (hT : ∀ v, v ∈ T ↔ v < 1 ∧ q v ∈ Set.range p) :
    S.parity (loopClass F₂ p) = T.card := by
  have each (v : I) : ∃ t : I, v ∈ T → t < 1 ∧ p t = q v := by
    by_cases hv : v ∈ T
    · obtain ⟨t, ht⟩ := ((hT _).mp hv).2
      exact ⟨cyclic t, fun _ => ⟨cyclic_lt _, (eval_cyclic _ _).trans ht⟩⟩
    exact ⟨0, fun h => (hv h).elim⟩
  choose u hu using each
  have hi : Set.InjOn u (↑T : Set I) := by
    intro s hs t ht h
    apply hq ⟨bot_le, ((hT _).mp hs).1⟩ ⟨bot_le, ((hT _).mp ht).1⟩
    rw [← (hu s hs).2, ← (hu t ht).2, h]
  have hm (t : I) : t ∈ T.image u ↔ t < 1 ∧ p t ∈ Set.range q := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hu _ hv).1, v, (hu _ hv).2.symm⟩
    rintro ⟨ht, v, hv⟩
    have he := (eval_cyclic q v).trans hv
    have hv' := (hT _).mpr ⟨cyclic_lt v, t, he.symm⟩
    exact ⟨cyclic v, hv', hp ⟨bot_le, (hu _ hv').1⟩ ⟨bot_le, ht⟩ ((hu _ hv').2.trans he)⟩
  rw [S.parity_count p _ hm (fun t h => hc t ((hm t).mp h).1 ((hm t).mp h).2),
    Finset.card_image_of_injOn hi]

/-- 供正则水平集入口直接使用。先给出水平圈 p 的零同调类，再给出基圈 q 上
所有交点的有限参数集。结论不依赖分半圈所用的起点 c。 -/
theorem even_hits (hq : Set.InjOn q (Ico 0 1)) (hp : Set.InjOn p (Ico 0 1))
    (hc : ∀ t, t < 1 → p t ∈ Set.range q → S.Crosses p t)
    (hn : loopClass F₂ p = 0) (T : Finset I)
    (hT : ∀ v, v ∈ T ↔ v < 1 ∧ q v ∈ Set.range p) : Even T.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← S.parity_hits p hq hp hc T hT, hn, map_zero]

end Sides

/-- 对任意两点，若沿圈的短弧都实现距离，则半开周期上的参数化是单射。 -/
theorem simple_of_halves {Y : Type*} [MetricSpace Y] (γ : ClosedGeodesic Y)
    (hh : ∀ s t, dist (γ.path s) (γ.path t) = γ.len * circleGap s t) :
    Set.InjOn γ.path (Set.Iio 1) := by
  intro s hs t ht he
  have ds : (s : ℝ) < 1 := hs
  have dt : (t : ℝ) < 1 := ht
  have hz := hh s t
  rw [he, dist_self] at hz
  have hz' := (mul_eq_zero.mp hz.symm).resolve_left γ.len_pos.ne'
  unfold circleGap at hz'
  have hu : |(s : ℝ) - t| < 1 :=
    abs_lt.mpr ⟨by linarith [s.property.1], by linarith [t.property.1]⟩
  have ha : |(s : ℝ) - t| = 0 := by
    rw [min_def] at hz'
    split at hz' <;> linarith
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp ha))

namespace Sides

theorem even_on_level {a b : X} {q : Path a a} (S : Sides (Set.range q) ι) (p : Path b b)
    (hq : Set.InjOn q (Iio 1)) (hp : Set.InjOn p (Iio 1))
    (hc : ∀ t, t < 1 → p t ∈ Set.range q → S.Crosses p t)
    (hn : loopClass F₂ p = 0) (T : Finset I)
    (hT : ∀ v, v ∈ T ↔ v < 1 ∧ q v ∈ Set.range p) : Even T.card :=
  S.even_hits p (hq.mono (fun _ h => h.2)) (hp.mono (fun _ h => h.2)) hc hn T hT

variable {C : Set X} (S : Sides C ι)

/-- 在任意给定的小邻域内，两种侧标记都由曲线外的点实现。 -/
theorem nearby {i : ι} {x : X} (hi : x ∈ S.U i) (hx : x ∈ C) (a : F₂)
    {W : Set X} (hw : W ∈ 𝓝 x) :
    ∃ y ∈ W, y ∉ C ∧ S.side i y = a := by
  obtain ⟨V, _, hs, hV⟩ := S.split i x hi hx W hw
  obtain ⟨y, hy, hy'⟩ := (hV a).nonempty
  exact ⟨y, hs hy, hy'⟩

/-- 基曲线在 x 附近穿过水平值。此条件只涉及基曲线上的函数值，
不涉及水平集的参数化和可微性。 -/
def Straddles (C : Set X) (f : X → ℝ) (t : ℝ) (x : X) : Prop :=
  ∀ W ∈ 𝓝 x, (∃ u ∈ W, u ∈ C ∧ f u < t) ∧ (∃ v ∈ W, v ∈ C ∧ t < f v)

/-- 若水平值在基曲线上变号，则每侧都能在任意小邻域中找到水平点。
先沿基曲线找到高低各一点，再向指定侧稍作移动，在该侧的连通集上用介值定理。 -/
theorem level_nearby {i : ι} {x : X} (hi : x ∈ S.U i) (hx : x ∈ C)
    {f : X → ℝ} {t : ℝ} (hf : Continuous f) (hs : Straddles C f t x)
    (a : F₂) {W : Set X} (hw : W ∈ 𝓝 x) :
    ∃ y ∈ W, f y = t ∧ y ∉ C ∧ S.side i y = a := by
  obtain ⟨V, hv, hsub, hV⟩ := S.split i x hi hx (W ∩ S.U i)
    (inter_mem hw ((S.isOpen i).mem_nhds hi))
  obtain ⟨⟨u, hu, huC, hlu⟩, v, hv', hvC, hgv⟩ :=
    hs (interior V) (interior_mem_nhds.mpr hv)
  have hl : V ∩ f ⁻¹' Iio t ∈ 𝓝 u :=
    inter_mem (mem_interior_iff_mem_nhds.mp hu) (hf.continuousAt (Iio_mem_nhds hlu))
  have hg : V ∩ f ⁻¹' Ioi t ∈ 𝓝 v :=
    inter_mem (mem_interior_iff_mem_nhds.mp hv') (hf.continuousAt (Ioi_mem_nhds hgv))
  obtain ⟨u', ⟨huV, huT⟩, hu'⟩ := S.nearby (hsub (interior_subset hu)).2 huC a hl
  obtain ⟨v', ⟨hvV, hvT⟩, hv''⟩ := S.nearby (hsub (interior_subset hv')).2 hvC a hg
  obtain ⟨y, ⟨hy, hy'⟩, he⟩ := (hV a).isPreconnected.intermediate_value
    (a := u') (b := v') ⟨huV, hu'⟩ ⟨hvV, hv''⟩ hf.continuousOn
    (show t ∈ Icc (f u') (f v') from
      ⟨le_of_lt (show f u' < t from huT), le_of_lt (show t < f v' from hvT)⟩)
  exact ⟨y, (hsub hy).1, he, hy'⟩

variable {b : X} (p : Path b b)

private theorem one_side {i : ι} {J : Set I} (hJ : IsPreconnected J)
    (hs : ∀ u ∈ J, p u ∈ S.U i ∧ p u ∉ C) :
    ∃ a : F₂, ∀ u ∈ J, S.side i (p u) = a := by
  rcases J.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exact ⟨0, by simp [h]⟩
  refine ⟨S.side i (p v), fun u hu => constant_on hJ (fun w => S.side i (p w)) ?_ hu hv⟩
  intro w hw
  have h := S.off i (p w) (hs w hw).1 (hs w hw).2
  exact ((p.continuous.continuousAt.tendsto.eventually h).mono
    (fun _ hy => hy.2)).filter_mono nhdsWithin_le_nhds

/-- 参数区间中孤立的交点，两边各有一个确定的侧标记。端点处允许一边为空。 -/
theorem side_germs {i : ι} {u : I} (hi : p u ∈ S.U i)
    (hfin : (p ⁻¹' C).Finite) :
    ∃ a d : F₂, (∀ᶠ v in 𝓝 u, v < u → p v ∉ C ∧ S.side i (p v) = a) ∧
      (∀ᶠ v in 𝓝 u, u < v → p v ∉ C ∧ S.side i (p v) = d) := by
  have hz : (p ⁻¹' S.U i) ∩ ((p ⁻¹' C) \ {u})ᶜ ∈ 𝓝 u :=
    inter_mem (((S.isOpen i).preimage p.continuous).mem_nhds hi)
      ((show IsClosed ((p ⁻¹' C) \ {u}) from hfin.sdiff.isClosed).isOpen_compl.mem_nhds (by simp))
  obtain ⟨l, r, hu, hJ, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hz
  have good (v : I) (hv : v ∈ Icc l r) (hn : v ≠ u) :
      p v ∈ S.U i ∧ p v ∉ C :=
    ⟨(hsub hv).1, fun hc => (hsub hv).2 ⟨hc, hn⟩⟩
  obtain ⟨a, ha⟩ := S.one_side p (i := i) (J := Ico l u) isPreconnected_Ico
    (fun v hv => good v ⟨hv.1, hv.2.le.trans hu.2⟩ hv.2.ne)
  obtain ⟨d, hd⟩ := S.one_side p (i := i) (J := Ioc u r) isPreconnected_Ioc
    (fun v hv => good v ⟨hu.1.trans hv.1.le, hv.2⟩ hv.1.ne')
  refine ⟨a, d, ?_, ?_⟩
  · filter_upwards [hJ] with v hv h
    exact ⟨(good v hv h.ne).2, ha v ⟨hv.1,h⟩⟩
  · filter_upwards [hJ] with v hv h
    exact ⟨(good v hv h.ne').2, hd v ⟨h,hv.2⟩⟩

/-- 紧参数区间给出如下局部传递。只要每个原像附近都有一个性质，
就能在像的一整个相对邻域内得到这个性质。 -/
private theorem transfer [T2Space X] (p : Path b b) (x : X) (P : X → Prop)
    (h : ∀ u, p u = x → ∀ᶠ v in 𝓝 u, P (p v)) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.range p → P y := by
  let K := closure {v : I | ¬ P (p v)}
  have hk : IsClosed (p '' K) :=
    (isClosed_closure.isCompact.image p.continuous).isClosed
  have hnx : x ∈ (p '' K)ᶜ := by
    rintro ⟨u, hu, he⟩
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.mp hu {v | P (p v)} (h u he)
    exact hv' hv
  filter_upwards [hk.isOpen_compl.mem_nhds hnx] with y hy hr
  obtain ⟨v, rfl⟩ := hr
  exact by_contra (fun hn => hy ⟨v, subset_closure hn, rfl⟩)

/-- 一个局部水平分支在交点附近不可能从同一侧进出。否则，由简单闭路的
单射性和紧性，这一侧会包含该分支的所有邻近非交点，与另一侧的介值定理矛盾。
此处显式处理了 0 和 1 是同一交点的情形。 -/
theorem crosses_of_straddles [T2Space X] {f : X → ℝ} {t : ℝ}
    (hf : Continuous f) (hp : Set.InjOn p (Iio 1)) (hfin : (p ⁻¹' C).Finite)
    {j : I} (hj : j < 1) (hc : p j ∈ C) (hs : Straddles C f t (p j))
    (hl : ∀ᶠ y in 𝓝 (p j), f y = t → y ∈ Set.range p) : S.Crosses p j := by
  obtain ⟨i, hi⟩ := S.cover (p j)
  have he : p (incoming j) = p j := by
    unfold incoming
    split
    · subst j
      rw [p.source, p.target]
    · rfl
  obtain ⟨a, _, ha, _⟩ := S.side_germs p (u := incoming j) (he.symm ▸ hi) hfin
  obtain ⟨_, d, _, hd⟩ := S.side_germs p hi hfin
  refine ⟨i, hi, a, ha, ?_⟩
  suffices h : a ≠ d by
    rwa [← (show ∀ r s : F₂, r ≠ s → s = r + 1 by decide) a d h]
  intro had
  subst d
  have hnear : ∀ᶠ y in 𝓝 (p j), y ∈ Set.range p → y ∉ C → S.side i y = a := by
    apply transfer p _ (fun y => y ∉ C → S.side i y = a)
    intro u hu
    have hcy : cyclic u = j :=
      hp (cyclic_lt _) hj ((eval_cyclic p u).trans hu)
    have hleft : ∀ᶠ v in 𝓝 u, v < u → S.side i (p v) = a := by
      by_cases h0 : u = 0
      · exact Eventually.of_forall fun v hv => (hv.not_ge (h0 ▸ bot_le)).elim
      have heu : incoming j = u := by
        rw [← hcy]
        by_cases h1 : u = 1
        · simp [cyclic, incoming, h1]
        · simp [cyclic, incoming, h1, h0]
      rw [heu] at ha
      exact ha.mono fun _ h hlt => (h hlt).2
    have hright : ∀ᶠ v in 𝓝 u, u < v → S.side i (p v) = a := by
      by_cases h1 : u = 1
      · exact Eventually.of_forall fun v hv => (hv.not_ge (h1 ▸ le_top)).elim
      have heu : j = u := by simpa [cyclic, h1] using hcy.symm
      rw [heu] at hd
      exact hd.mono fun _ h hlt => (h hlt).2
    filter_upwards [hleft, hright] with v hv hv' hvc
    rcases lt_trichotomy v u with hvu | rfl | huv
    · exact hv hvu
    · exact (hvc (hu.symm ▸ hc)).elim
    · exact hv' huv
  obtain ⟨y, ⟨hy, hy'⟩, hyt, hyc, hya⟩ := S.level_nearby hi hc hf hs (a+1)
    (inter_mem hl hnear)
  exact one_ne_zero (add_left_cancel (show a + 1 = a + 0 from
    hya.symm.trans ((hy' (hy hyt) hyc).trans (add_zero a).symm)))

/-- 简单参数化在有限个交点上的全原像有限。终点可以与起点重合。 -/
theorem finite_preimage (hp : Set.InjOn p (Iio 1)) (h : (C ∩ Set.range p).Finite) :
    (p ⁻¹' C).Finite := by
  have h' : (p ⁻¹' C ∩ Iio 1).Finite :=
    Set.Finite.of_finite_image (h.subset (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hu.1, u, rfl⟩)) (hp.mono inter_subset_right)
  apply (h'.insert 1).subset
  intro u hu
  rcases (show u ≤ 1 from le_top).eq_or_lt with he | ht
  · exact Or.inl he
  exact Or.inr ⟨hu,ht⟩

end Sides


section Level

open Ball

variable {Y : Type*} [MetricSpace Y] {γ : ClosedGeodesic Y} {f : Y → ℝ} {t : ℝ}

/-- 沿闭测地线的周期展开在交点处有非零导数，则该点附近同时出现
高于和低于水平的值。若缺少一类，就会产生局部极值。 -/
theorem straddles_of_regular (hr : RegularOn (trace γ f) t (Icc 0 2)) {y : Y}
    (hc : y ∈ Set.range γ.path) (hy : f y = t) :
    Sides.Straddles (Set.range γ.path) f t y := by
  obtain ⟨v,rfl⟩ := hc
  have hv : trace γ f v = t := (trace_coe _ _ _).trans hy
  obtain ⟨d,hd,hne⟩ := hr v ⟨v.property.1,v.property.2.trans (by norm_num)⟩ hv
  intro W hw
  have hw' : ∀ᶠ u : ℝ in 𝓝 (v:ℝ), Pair.circle γ (u : AddCircle (1:ℝ)) ∈ W := by
    apply ((Pair.circle_continuous γ).comp (AddCircle.continuous_mk' 1)).continuousAt
    rw [← Pair.circle_eq] at hw
    exact hw
  constructor
  · by_contra hn
    apply hne
    apply IsLocalMin.hasDerivAt_eq_zero _ hd
    filter_upwards [hw'] with u hu
    rw [hv]
    exact le_of_not_gt fun h => hn ⟨_, hu, Pair.circle_mem _ _, h⟩
  · by_contra hn
    apply hne
    apply IsLocalMax.hasDerivAt_eq_zero _ hd
    filter_upwards [hw'] with u hu
    rw [hv]
    exact le_of_not_gt fun h => hn ⟨_, hu, Pair.circle_mem _ _, h⟩

variable (S : Sides (Set.range γ.path) ι) (D : LevelCurves f t)

/-- 有限个不交闭分支中，经过 y 的分支包含 y 附近的整个水平集。 -/
theorem local_level {i : Fin D.n} {y : Y} (hy : y ∈ Set.range (D.p i)) :
    ∀ᶠ z in 𝓝 y, f z = t → z ∈ Set.range (D.p i) := by
  have h : ∀ᶠ z in 𝓝 y, ∀ j, z ∈ Set.range (D.p j) → j = i := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ _ => hj
    have ho := (isCompact_range (D.p j).continuous).isClosed.isOpen_compl
    have hn : y ∈ (Set.range (D.p j))ᶜ := fun h => Set.disjoint_left.mp (D.separate hj) h hy
    filter_upwards [ho.mem_nhds hn] with z hz h'
    exact (hz h').elim
  filter_upwards [h] with z hz hzt
  obtain ⟨j,hj⟩ := D.covers z hzt
  exact hz j hj ▸ hj

/-- 正则值条件同时保证交点孤立和穿越。这里只要求水平分支是简单
连续闭路。不需要指定它在交点的速度、切线或法向量。 -/
theorem Sides.crosses_level (hf : Continuous f) (hr : RegularOn (trace γ f) t (Icc 0 2))
    (i : Fin D.n) (j : I) (hj : j < 1) (hc : D.p i j ∈ Set.range γ.path) :
    S.Crosses (D.p i) j := by
  have hfin : (Set.range γ.path ∩ Set.range (D.p i)).Finite := by
    apply ((Ball.finite_trace hf hr).image γ.path).subset
    rintro _ ⟨⟨u,rfl⟩, hu⟩
    exact ⟨u, D.level hu, rfl⟩
  exact S.crosses_of_straddles _ hf (D.simple i)
    (Sides.finite_preimage _ (D.simple i) hfin) hj hc
    (straddles_of_regular hr hc (D.onLevel i j)) (local_level D ⟨j,rfl⟩)

include S in
/-- 接入球面积证明的整圈偶性。由正则水平数据直接推出，不需要再作任何
横截计数假设。该泛函不区分单侧和双侧闭测地线。 -/
theorem Sides.evenHits (hq : Set.InjOn γ.path (Iio 1))
    (hf : Continuous f) (hr : RegularOn (trace γ f) t (Icc 0 2)) : D.EvenHits γ :=
  fun i => S.even_on_level (D.p i) hq (D.simple i) (S.crosses_level D hf hr i)

include S in
theorem Sides.evenHits_of_halves
    (hh : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (hf : Continuous f) (hr : RegularOn (trace γ f) t (Icc 0 2)) : D.EvenHits γ :=
  S.evenHits D (simple_of_halves γ hh) hf hr

end Level

end BKP.Intersection
