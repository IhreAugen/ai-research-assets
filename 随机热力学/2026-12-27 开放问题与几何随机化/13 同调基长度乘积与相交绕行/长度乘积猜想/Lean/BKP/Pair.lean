module

public import BKP.Net
public import BKP.Local
public import BKP.Represent
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# 第七节：模二长度乘积极小基中的相交对

对应原稿第三至四节所用的极小基捷径论证，以及第七节从交矩阵中
抽取单交点曲线对的步骤。所有同调类和交形式都取在任意的模二向量空间上。
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped ENNReal Topology
open unitInterval Filter BKP.Singular

namespace BKP.Pair

abbrev F := ZMod 2


section Linear
variable {H C ι : Type*} [AddCommGroup H] [Module F H]

/-- H 是模二同调。C 是可供选择的所有曲线，允许常值曲线。
    后文将 C 实现为任意有限长拓扑闭路。 -/
structure System (H C : Type*) [AddCommGroup H] [Module F H] where
  cls : C → H
  len : C → ℝ
  positive : ∀ c, cls c ≠ 0 → 0 < len c

/-- 每个基向量附带一条曲线。 -/
structure Family (S : System H C) (ι : Type*) where
  curve : ι → C
  basis : Module.Basis ι F H
  cls_eq : ∀ i, S.cls (curve i) = basis i

namespace Family
variable {S : System H C} (A : Family S ι)

theorem cls_ne (i : ι) : S.cls (A.curve i) ≠ 0 := by
  rw [A.cls_eq]
  exact A.basis.ne_zero i

theorem positive (i : ι) : 0 < S.len (A.curve i) :=
  S.positive _ (A.cls_ne i)

variable [Fintype ι]

def cost : ℝ := ∏ i, S.len (A.curve i)

def Best : Prop := ∀ B : Family S ι, A.cost ≤ B.cost

theorem cost_pos : 0 < A.cost := Finset.prod_pos fun i _ => A.positive i

variable [Nonempty ι]

/-- 每个非零可实现同调类有最短代表时，只用比较有限多个有序基。
    这里没有预设给定同调类都能由单条闭路实现。 -/
theorem exists_best (short : ∀ c, S.cls c ≠ 0 →
    ∃ d, S.cls d = S.cls c ∧ ∀ e, S.cls e = S.cls c → S.len d ≤ S.len e)
    (start : Family S ι) : ∃ B : Family S ι, B.Best := by
  classical
  let _ : Finite H := Finite.of_injective start.basis.equivFun start.basis.equivFun.injective
  have existsRep (h : H) : ∃ d : C, ∀ c, S.cls c = h → h ≠ 0 →
      S.cls d = h ∧ S.len d ≤ S.len c := by
    by_cases h₀ : ∃ c, S.cls c = h ∧ h ≠ 0
    · obtain ⟨c,rfl,hc⟩ := h₀
      obtain ⟨d,hd,hmin⟩ := short c hc
      exact ⟨d,fun e he _ => ⟨hd,hmin e he⟩⟩
    · exact ⟨start.curve (Classical.arbitrary ι),fun c hc hn => (h₀ ⟨c,hc,hn⟩).elim⟩
  choose rep hrep using existsRep
  let T := Set.range (fun B : Family S ι => (B.basis : ι → H))
  obtain ⟨_,⟨B,rfl⟩,hmin⟩ := Set.exists_min_image T
    (fun f => ∏ i, S.len (rep (f i))) (Set.toFinite _) ⟨_,start,rfl⟩
  have info (D : Family S ι) (i : ι) :=
    hrep (D.basis i) (D.curve i) (D.cls_eq i) (D.basis.ne_zero i)
  refine ⟨⟨fun i => rep (B.basis i),B.basis,fun i => (info B i).1⟩,?_⟩
  intro D
  apply (hmin _ ⟨D,rfl⟩).trans
  exact Finset.prod_le_prod₀ (fun i _ => (S.positive _ (by
    rw [(info D i).1]; exact D.basis.ne_zero i)).le) fun i _ => (info D i).2

/-- 用某一基坐标非零的任意曲线替换该成员，仍是基。 -/
theorem replace (i : ι) (c : C) (h : A.basis.repr (S.cls c) i ≠ 0) :
    ∃ B : Family S ι, B.curve i = c ∧ ∀ j, j ≠ i → B.curve j = A.curve j := by
  classical
  have hind := A.basis.linearIndependent.update i (S.cls c)
    ⟨1,mem_nonZeroDivisors_iff_ne_zero.mpr one_ne_zero,A.basis.repr (S.cls c),
      mem_nonZeroDivisors_iff_ne_zero.mpr h,by rw [one_smul,A.basis.linearCombination_repr]⟩
  let P := basisOfLinearIndependentOfCardEqFinrank hind
    (Module.finrank_eq_card_basis A.basis).symm
  have hP : ∀ j, S.cls (Function.update A.curve i c j) = P j := by
    intro j
    unfold P
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    by_cases hj : j = i
    · simp [hj]
    · simp [hj,A.cls_eq]
  exact ⟨⟨_,P,hP⟩,Function.update_self _ _ _,fun j hj => Function.update_of_ne hj _ _⟩

theorem no_shorter (hA : A.Best) (i : ι) (c : C)
    (hc : S.len c < S.len (A.curve i)) : A.basis.repr (S.cls c) i = 0 := by
  by_contra hn
  obtain ⟨B,hi,hrest⟩ := A.replace i c hn
  apply (hA B).not_gt
  refine Finset.prod_lt_prod₀ (fun j _ => B.positive j) ?_ ⟨i,mem_univ i,?_⟩
  · intro j _
    by_cases hj : j = i
    · rw [hj,hi]; exact hc.le
    · rw [hrest j hj]
  · rwa [hi]

/-- 捷径切开后得到的两个闭路之和等于原向量，故两者不能同时更短。 -/
theorem no_split (hA : A.Best) (i : ι) (c d : C)
    (hc : S.len c < S.len (A.curve i)) (hd : S.len d < S.len (A.curve i))
    (hs : S.cls c + S.cls d = S.cls (A.curve i)) : False := by
  have h := congrArg (fun v => A.basis.repr v i) hs
  simp only [map_add, add_apply, A.no_shorter hA i c hc, A.no_shorter hA i d hd,
    A.cls_eq] at h
  simp at h

omit [Nonempty ι] in
/-- 非退化交形式的行列式展开给出一个置换。
    交形式的交替性排除不动点，无需选辛基。 -/
theorem permutation (ω : LinearMap.BilinForm F H) (hω : ω.Nondegenerate)
    (ha : ∀ x, ω x x = 0) :
    ∃ perm : Equiv.Perm ι, ∀ i, perm i ≠ i ∧ ω (S.cls (A.curve (perm i))) (S.cls (A.curve i)) = 1 := by
  classical
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero A.basis).mp hω
  rw [Matrix.det_apply'] at h
  obtain ⟨perm,_,hperm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨perm,fun i => ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hperm) i (mem_univ i)
  rw [LinearMap.BilinForm.toMatrix_apply] at hi
  rw [A.cls_eq,A.cls_eq]
  have one : ∀ a : F, a ≠ 0 → a = 1 := by decide
  exact ⟨fun he => hi (by rw [he,ha]), one _ hi⟩

/-- 置换配对后的乘积恰是原乘积的平方，故可取一对满足平方界。 -/
theorem small_pair (ω : LinearMap.BilinForm F H) (hω : ω.Nondegenerate)
    (ha : ∀ x, ω x x = 0) {B : ℝ} (hB : 0 < B)
    (hbound : A.cost ≤ B ^ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ ω (S.cls (A.curve i)) (S.cls (A.curve j)) = 1 ∧
      S.len (A.curve i) * S.len (A.curve j) ≤ B ^ 2 := by
  obtain ⟨perm,hperm⟩ := A.permutation ω hω ha
  by_contra! hn
  have hlt : ∏ _i : ι, B ^ 2 <
      ∏ i, S.len (A.curve (perm i)) * S.len (A.curve i) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos hB _)
      (fun i _ => hn _ _ (hperm i).1 (hperm i).2) univ_nonempty
  rw [prod_const,card_univ,← pow_mul,Nat.mul_comm,pow_mul,prod_mul_distrib,
    Equiv.prod_comp perm (fun i => S.len (A.curve i)), ← sq] at hlt
  exact hlt.not_ge (pow_le_pow_left₀ A.cost_pos.le hbound 2)

end Family
end Linear


section Metric
variable {X : Type*} [MetricSpace X] {x y z : X}
abbrev Chain (X : Type*) [TopologicalSpace X] := ChainsMod F X

lemma twice_zero {U : Type*} [AddCommGroup U] [Module F U] (u : U) :
    u + u = 0 := by
  have h : (2 : F) = 0 := by decide
  rw [← two_smul F,h,zero_smul]

lemma neg_eq {U : Type*} [AddCommGroup U] [Module F U] (u : U) :
    -u = u := (eq_neg_of_add_eq_zero_left (twice_zero u)).symm

lemma chain_reverse (p : Path x y) :
    edge F p.symm.toContinuousMap = edge F p.toContinuousMap := by
  rw [reverse, neg_eq]

/-- 所有有限长闭路，基点不固定。 -/
structure Loop (X : Type*) [MetricSpace X] where
  base : X
  p : Path base base
  finite : p.length ≠ ⊤

def Loop.len (a : Loop X) : ℝ := a.p.length.toReal
def Loop.cls (a : Loop X) : H1 F X := loopClass F a.p
def Loop.trace (a : Loop X) : Set X := Set.range a.p

lemma Loop.len_pos (a : Loop X) (h : a.cls ≠ 0) : 0 < a.len := by
  apply ENNReal.toReal_pos _ a.finite
  intro he
  have hconst : a.p.toContinuousMap = ContinuousMap.const I a.base := by
    ext t
    change a.p t = a.base
    have hle := on_path_edist a.p t 0
    rw [Path.source,he] at hle
    exact edist_eq_zero.mp (le_antisymm hle bot_le)
  apply h
  apply Subtype.ext
  change edge F a.p.toContinuousMap = 0
  rw [hconst,constant_edge]

def loops (X : Type*) [MetricSpace X] : System (H1 F X) (Loop X) :=
  ⟨Loop.cls,Loop.len,Loop.len_pos⟩

/-- 正同调收缩腰长的局部版本。δ 没有归一成 1，适用于原曲面。 -/
def Gap (X : Type*) [MetricSpace X] (δ : ℝ) : Prop :=
  ∀ (a : X) (p : Path a a), p.length < ENNReal.ofReal δ → loopClass F p = 0

lemma Gap.replace {δ : ℝ} (hg : Gap X δ) (p q : Path x y)
    (h : p.length + q.length < ENNReal.ofReal δ) :
    edge F p.toContinuousMap = edge F q.toContinuousMap := by
  have e := congrArg Subtype.val (hg x (p.trans q.symm) (by
    simpa only [Path.length_trans, Path.length_symm] using h))
  change edge F (p.trans q.symm).toContinuousMap = 0 at e
  rw [Singular.join,Singular.reverse,← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

lemma elapsed_zero (p : Path x y) : elapsed p 0 = 0 :=
  variationOnFromTo.self _ _ _

lemma elapsed_one {p : Path x y} (hp : p.length ≠ ⊤) :
    elapsed p 1 = p.length.toReal := by
  have he := elapsed_sub hp (show (0 : I) ≤ 1 by exact zero_le_one)
  rw [elapsed_zero,sub_zero,Path.subpath_zero_one] at he
  exact he

lemma elapsed_bounds {p : Path x y} (hp : p.length ≠ ⊤) (t : I) :
    0 ≤ elapsed p t ∧ elapsed p t ≤ p.length.toReal := by
  have h₀ := elapsed_sub hp (show (0 : I) ≤ t from t.property.1)
  have h₁ := elapsed_sub hp (show t ≤ 1 from t.property.2)
  rw [elapsed_zero,sub_zero] at h₀
  rw [elapsed_one hp] at h₁
  exact ⟨h₀.symm ▸ ENNReal.toReal_nonneg,sub_nonneg.mp (h₁.symm ▸ ENNReal.toReal_nonneg)⟩

lemma elapsed_value {p : Path x y} (hp : p.length ≠ ⊤)
    (r : ℝ) (h : 0 ≤ r) (hr : r ≤ p.length.toReal) : ∃ t, elapsed p t = r := by
  have he : r ∈ Set.Icc (elapsed p 0) (elapsed p 1) := by
    rw [elapsed_zero,elapsed_one hp]; exact ⟨h,hr⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
    (elapsed_continuous hp).continuousOn he
  exact ⟨t,ht⟩

/-- 一条从 x 到 y 的真实路径，在集合 T 内，长度至多为 l，奇异链类等于 a。
    这里只记录上界，因而允许非最短弧，甚至零长度弧。 -/
def Leg (T : Set X) (x y : X) (l : ℝ) (a : Chain X) : Prop :=
  0 ≤ l ∧ ∃ p : Path x y, p.length ≤ ENNReal.ofReal l ∧ Set.range p ⊆ T ∧
    edge F p.toContinuousMap = a

namespace Leg
variable {T : Set X} {l m : ℝ} {a b : Chain X}

lemma lower (h : Leg T x y l a) : dist x y ≤ l := by
  obtain ⟨hl,p,hp,-⟩ := h
  exact (ENNReal.ofReal_le_ofReal_iff hl).mp ((edist_dist _ _).symm.le.trans
    (p.edist_le_length.trans hp))

lemma reverse (h : Leg T x y l a) : Leg T y x l a := by
  obtain ⟨hl,p,hp,hT,he⟩ := h
  exact ⟨hl,p.symm,by rwa [Path.length_symm],by rwa [Path.symm_range],(chain_reverse p).trans he⟩

lemma join (h : Leg T x y l a) (h' : Leg T y z m b) :
    Leg T x z (l+m) (a+b) := by
  obtain ⟨hl,p,hp,hT,he⟩ := h
  obtain ⟨hm,q,hq,hT',he'⟩ := h'
  refine ⟨add_nonneg hl hm,p.trans q,?_,?_,?_⟩
  · rw [Path.length_trans, ENNReal.ofReal_add hl hm]
    exact add_le_add hp hq
  · rw [Path.trans_range]
    exact Set.union_subset hT hT'
  · rw [Singular.join,he,he']

lemma enlarge (h : Leg T x y l a) : Leg Set.univ x y l a := by
  obtain ⟨hl,p,hp,_,he⟩ := h
  exact ⟨hl,p,hp,Set.subset_univ _,he⟩

lemma close (h : Leg T x x l a) :
    ∃ c : Loop X, c.len ≤ l ∧ (c.cls : Chain X) = a := by
  obtain ⟨hl,p,hp,_,he⟩ := h
  exact ⟨⟨x,p,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp⟩,
    ENNReal.toReal_le_of_le_ofReal hl hp,he⟩

lemma split (h : Leg T x y l a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ l) :
    ∃ z ∈ T, ∃ b c : Chain X, Leg T x z (l-t) b ∧ Leg T z y t c ∧ a = b + c := by
  obtain ⟨hl,p,hp,hT,he⟩ := h
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp
  obtain ⟨s,hs⟩ := elapsed_value hf (min (l-t) p.length.toReal)
    (le_min (sub_nonneg.mpr ht') ENNReal.toReal_nonneg) (min_le_right _ _)
  refine ⟨p s,hT ⟨s,rfl⟩,edge F (p.subpath 0 s).toContinuousMap,
    edge F (p.subpath s 1).toContinuousMap,
    ⟨sub_nonneg.mpr ht',(p.subpath 0 s).cast p.source.symm rfl,?_,?_,rfl⟩,
    ⟨ht,(p.subpath s 1).cast rfl p.target.symm,?_,?_,rfl⟩,?_⟩
  · change (p.subpath 0 s).length ≤ _
    rw [ENNReal.le_ofReal_iff_toReal_le (subpath_finite hf _ _) (sub_nonneg.mpr ht'),
      ← elapsed_sub hf (show (0 : I) ≤ s from s.property.1), elapsed_zero, sub_zero,hs]
    exact min_le_left _ _
  · rw [Path.cast_coe,Path.range_subpath]
    exact (Set.image_subset_range _ _).trans hT
  · change (p.subpath s 1).length ≤ _
    rw [ENNReal.le_ofReal_iff_toReal_le (subpath_finite hf _ _) ht,
      ← elapsed_sub hf (show s ≤ 1 from s.property.2), elapsed_one hf,hs]
    have hle := ENNReal.toReal_le_of_le_ofReal hl hp
    rcases le_total (l-t) p.length.toReal with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rw [Path.cast_coe,Path.range_subpath]
    exact (Set.image_subset_range _ _).trans hT
  · rw [split_whole,he]

end Leg
end Metric


section Optimal
variable {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]

/-- 极小基给出的单个成员的捷径约束。 -/
def Protected (u : Loop X) : Prop :=
  ∀ p q : Loop X, p.len < u.len → q.len < u.len →
    (p.cls : Chain X) + q.cls = u.cls → False

theorem Family.protected_of_best (A : Family (loops X) ι) (hA : A.Best) (i : ι) :
    Protected (A.curve i) := by
  intro p q hp hq hsum
  exact A.no_split hA i p q hp hq (Subtype.ext hsum)

variable {x y : X} {a b : Chain X} {l m : ℝ} {u : Loop X}

/-- 任何两个总长度受控、链之和给出 u 的互补弧，短的那段必实现距离。
    为了保留过接缝的弧，证明只用奇异链和长度，不取参数顺序。 -/
theorem Protected.distance (hu : Protected u) (hi : Intrinsic X)
    {T : Set X} (p : Leg T x y l a) (q : Leg T x y m b)
    (hs : a+b = (u.cls : Chain X)) (hl : l+m ≤ u.len) (hle : l ≤ m) :
    dist x y = l := by
  apply p.lower.antisymm
  by_contra! hlt
  obtain ⟨r,hr⟩ := hi.path_lt hlt
  have hfin := ne_top_of_lt (hr.trans_le le_top)
  have hlen : r.length.toReal < l := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hlt), ENNReal.ofReal_toReal hfin]
    exact hr
  have hc : Leg Set.univ y x r.length.toReal (edge F r.toContinuousMap) :=
    Leg.reverse ⟨ENNReal.toReal_nonneg,r,by rw [ENNReal.ofReal_toReal hfin],
      Set.subset_univ _,rfl⟩
  obtain ⟨c,hc',hec⟩ := (p.enlarge.join hc).close
  obtain ⟨d,hd',hed⟩ := (q.enlarge.join hc).close
  apply hu c d (by linarith) (by linarith)
  rw [hec,hed,add_add_add_comm,twice_zero,add_zero,hs]

/-- 一条实现距离的弧在倒数 t 处剖开，两段仍然实现距离。 -/
theorem Leg.split_min {T : Set X} (h : Leg T x y l a)
    (hd : dist x y = l) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ l) :
    ∃ z ∈ T, ∃ b c : Chain X, Leg T x z (l-t) b ∧ Leg T z y t c ∧
      a = b + c ∧ dist x z = l-t ∧ dist z y = t := by
  obtain ⟨z,hz,b,c,hb,hc,he⟩ := h.split ht ht'
  have hl := dist_triangle x z y
  refine ⟨z,hz,b,c,hb,hc,he,hb.lower.antisymm ?_,hc.lower.antisymm ?_⟩
  · linarith [hc.lower]
  · linarith [hb.lower]

/-- 过 y 再延长 t。把另一个互补弧的末端 t 接上来，仍未过半周时，
    整段距离恰好增加 t。这一步不要求圆的参数原点避开交点。 -/
theorem Protected.extend (hu : Protected u) (hi : Intrinsic X)
    (p : Leg u.trace x y l a) (q : Leg u.trace x y m b)
    (hs : a+b = (u.cls : Chain X)) (hl : l+m ≤ u.len)
    {t : ℝ} (ht : 0 ≤ t) (ht' : l+t ≤ m-t) :
    ∃ z ∈ u.trace, dist z y = t ∧ dist x z = l+t := by
  obtain ⟨z,hz,b₁,b₂,h₁,h₂,he⟩ := q.split ht (by linarith [p.1])
  have hd := hu.distance hi (p.join h₂.reverse) h₁
    (by rw [add_assoc,add_comm b₂ b₁,← he,hs]) (by linarith) ht'
  refine ⟨z,hz,h₂.lower.antisymm ?_,hd⟩
  linarith [p.lower,dist_triangle_right x z y]

/-- 以等半径端点的距离定义两条曲线在 y 处的非共线性。
    对单位切向量 v,w，界常数可取为严格介于 max(‖v+w‖,‖v-w‖) 和 2 的数。
    下文也给出从这个切空间描述推出度量条件的证明。 -/
def Transverse (T U : Set X) (y : X) : Prop :=
  ∃ κ : ℝ, κ < 2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    ∀ z ∈ T, ∀ w ∈ U, dist z y = t → dist w y = t → dist z w ≤ κ*t

lemma Transverse.short {T U : Set X} (h : Transverse T U y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    ∀ z ∈ T, ∀ w ∈ U, dist z y = t → dist w y = t → dist z w < t+t := by
  obtain ⟨κ,hκ,ε,hε,h⟩ := h
  refine ⟨ε,hε,fun t ht ht' z hz w hw hzy hwy =>
    (h t ht ht' z hz w hw hzy hwy).trans_lt ?_⟩
  simpa only [two_mul] using mul_lt_mul_of_pos_right hκ ht

lemma Transverse.symm {T U : Set X} (h : Transverse T U y) : Transverse U T y := by
  obtain ⟨κ,hκ,ε,hε,h⟩ := h
  exact ⟨κ,hκ,ε,hε,fun t ht ht' z hz w hw hzy hwy => by
    rw [dist_comm]; exact h t ht ht' w hw z hz hwy hzy⟩

/-- 如果两条测地线从 x 向 y 同长最短且在 y 横截，第一条必为半周。
    否则延长其最短弧，用第二条弧替到 y，末端出现严格三角不等式。 -/
theorem Protected.antipodal (hu : Protected u) (hi : Intrinsic X)
    {U : Set X} {c : Chain X} (hxy : x ≠ y) (hcross : Transverse u.trace U y)
    (p : Leg u.trace x y l a) (q : Leg u.trace x y m b)
    (hs : a+b = (u.cls : Chain X)) (hl : l+m ≤ u.len) (hle : l ≤ m)
    (r : Leg U x y l c) : l = m := by
  apply hle.antisymm
  by_contra! hlt
  obtain ⟨ε,hε,h⟩ := hcross.short
  have hd := hu.distance hi p q hs hl hle
  have hpos : 0 < l := hd ▸ dist_pos.mpr hxy
  obtain ⟨t,ht,hsmall⟩ := exists_between
    (lt_min (lt_min hε hpos) (show 0 < (m-l)/2 by linarith))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨htε,htl⟩ := lt_min_iff.mp ht₁
  obtain ⟨z,hz,hzy,hxz⟩ := hu.extend hi p q hs hl ht.le (by linarith)
  obtain ⟨w,hw,_,_,_,_,_,hxw,hwy⟩ := r.split_min hd ht.le htl.le
  have hzw := h t ht htε z hz w hw hzy hwy
  linarith [dist_triangle_right x z w]

/-- 在横截角处挖掉同长短弧，用一条更短的路径替代。
    由 Gap 保证局部替换不改模二奇异链类。 -/
theorem shorter_corner {T U : Set X} (hi : Intrinsic X)
    {δ : ℝ} (hδ : 0 < δ) (hg : Gap X δ)
    (hxy : x ≠ y) (hcross : Transverse T U y)
    (p : Leg T x y l a) (q : Leg U x y l b) (hd : dist x y = l) :
    ∃ v : Loop X, v.len < l+l ∧ (v.cls : Chain X) = a+b := by
  obtain ⟨ε,hε,h⟩ := hcross.short
  have hpos : 0 < l := hd ▸ dist_pos.mpr hxy
  obtain ⟨t,ht,hsmall⟩ := exists_between
    (lt_min (lt_min hε hpos) (show 0 < δ/4 by linarith))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨htε,htl⟩ := lt_min_iff.mp ht₁
  obtain ⟨z,hz,a₁,a₂,h₁,h₂,rfl,_,hzy⟩ := p.split_min hd ht.le htl.le
  obtain ⟨w,hw,b₁,b₂,k₁,k₂,rfl,_,hwy⟩ := q.split_min hd ht.le htl.le
  obtain ⟨d,hd'⟩ := hi.path_lt (h t ht htε z hz w hw hzy hwy)
  have hf := ne_top_of_lt (hd'.trans_le le_top)
  have hlen : d.length.toReal < t+t := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < t+t), ENNReal.ofReal_toReal hf]
    exact hd'
  obtain ⟨_,f,hf',_,hchain⟩ := h₂.enlarge.join k₂.reverse.enlarge
  have he : edge F d.toContinuousMap = a₂+b₂ := by
    refine (hg.replace d f ?_).trans hchain
    have hle := add_le_add hd'.le hf'
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)] at hle
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
  have hc : Leg Set.univ z w d.length.toReal (a₂+b₂) :=
    ⟨ENNReal.toReal_nonneg,d,by rw [ENNReal.ofReal_toReal hf],Set.subset_univ _,he⟩
  obtain ⟨v,hv,hev⟩ := ((h₁.enlarge.join hc).join k₁.reverse.enlarge).close
  exact ⟨v,by linarith,hev.trans (by abel)⟩

end Optimal


section Speed
variable {X : Type*} [MetricSpace X] {x y : X} {L : ℝ}

/-- 速度上界。用实数参数，便于和原稿闭测地线的 circleGap 对接。 -/
def Speed (L : ℝ) (f : I → X) : Prop :=
  ∀ s t : I, dist (f s) (f t) ≤ L * |(s : ℝ) - t|

lemma Speed.continuous {f : I → X} (h : Speed L f) (hL : 0 ≤ L) : Continuous f := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) _).continuous
  intro s t
  change dist (f s) (f t) ≤ L * dist (s : ℝ) (t : ℝ)
  rw [Real.dist_eq]
  exact h s t

lemma Speed.length_sub {p : Path x y} (h : Speed L p) (hL : 0 ≤ L)
    {s t : I} (hst : s ≤ t) :
    (p.subpath s t).length ≤ ENNReal.ofReal (L * ((t : ℝ)-s)) := by
  rw [length_subpath p hst,arcLength]
  apply iSup_le
  rintro ⟨n,u,hu,hm⟩
  have hstep (i : ℕ) : (u i : ℝ) ≤ u (i+1) := hu (Nat.le_succ i)
  have hbd (i : ℕ) : edist (p (u (i+1))) (p (u i)) ≤
      ENNReal.ofReal (L * ((u (i+1) : ℝ) - u i)) := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hstep i))] using h (u (i+1)) (u i))
  apply le_trans (Finset.sum_le_sum (s := Finset.range n) fun i _ => hbd i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg hL (sub_nonneg.mpr (hstep i))), ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => (u i : ℝ))]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (sub_le_sub (hm n).2 (hm 0).1) hL)

lemma Speed.length {p : Path x y} (h : Speed L p) (hL : 0 ≤ L) :
    p.length ≤ ENNReal.ofReal L := by
  have he := h.length_sub hL (show (0 : I) ≤ 1 from zero_le_one)
  rw [Path.subpath_zero_one] at he
  change p.length ≤ ENNReal.ofReal (L * (1 - 0)) at he
  rw [sub_zero,mul_one] at he
  exact he

lemma dist_le_elapsed {p : Path x y} (hf : p.length ≠ ⊤) (s t : I) :
    dist (p s) (p t) ≤ |elapsed p s - elapsed p t| := by
  have h := (p.subpath t s).edist_le_length
  rw [edist_comm, edist_dist,subpath_length_eq hf,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h
  exact h

/-- 弧长重参数化。借助中间值定理逐点选择时间，停顿处的选择不必连续。
    路径本身在这些纤维上常值，所以得到 Lipschitz 闭路，且原路与它自由同伦。 -/
theorem Loop.normalize (u : Loop X) (hu : u.cls ≠ 0) :
    ∃ v : Loop X, v.cls = u.cls ∧ Speed u.len v.p ∧ v.len ≤ u.len := by
  let L := u.len
  have hL : 0 < L := u.len_pos hu
  have pick (s : I) : ∃ t, elapsed u.p t = L * s :=
    elapsed_value u.finite _ (mul_nonneg hL.le s.property.1)
      (mul_le_of_le_one_right hL.le s.property.2)
  choose time htime using pick
  let f : I → X := fun s => u.p (time s)
  have hspeed : Speed L f := by
    intro s t
    apply (dist_le_elapsed u.finite (time s) (time t)).trans
    rw [htime,htime,← mul_sub,abs_mul,abs_of_pos hL]
  let g : I → I := fun t => ⟨elapsed u.p t / L,
    div_nonneg (elapsed_bounds u.finite t).1 hL.le,
    (div_le_one hL).mpr (elapsed_bounds u.finite t).2⟩
  have hg : Continuous g :=
    ((elapsed_continuous u.finite).div_const L).subtype_mk _
  have hg₀ : g 0 = 0 := Subtype.ext (by simp [g,elapsed_zero])
  have hg₁ : g 1 = 1 := Subtype.ext (by
    change elapsed u.p 1 / L = 1
    rw [elapsed_one u.finite]
    exact div_self hL.ne')
  have factor (s : I) : f (g s) = u.p s := by
    apply dist_eq_zero.mp
    refine le_antisymm ((dist_le_elapsed u.finite (time (g s)) s).trans ?_) dist_nonneg
    rw [htime]
    change |L * (elapsed u.p s / L) - elapsed u.p s| ≤ 0
    rw [mul_div_cancel₀ _ hL.ne',sub_self,abs_zero]
  let q : Path u.base u.base :=
    ⟨⟨f,hspeed.continuous hL.le⟩,by change f 0 = _; rw [← hg₀,factor,u.p.source],
      by change f 1 = _; rw [← hg₁,factor,u.p.target]⟩
  have hq : q.length ≤ ENNReal.ofReal L := Speed.length (p := q) hspeed hL.le
  refine ⟨⟨_,q,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq⟩,?_,hspeed,
    ENNReal.toReal_le_of_le_ofReal hL.le hq⟩
  let H : C(I × I,X) := ⟨fun z => f (Set.Icc.convexComb z.2 (g z.2) z.1),by
    apply (hspeed.continuous hL.le).comp
    fun_prop⟩
  apply free_homotopy F H
  · intro t
    change f (Set.Icc.convexComb t (g t) 0) = f t
    simp
  · intro t
    change f (Set.Icc.convexComb t (g t) 1) = u.p t
    simp [factor]
  · intro t
    change f (Set.Icc.convexComb 0 (g 0) t) = f (Set.Icc.convexComb 1 (g 1) t)
    rw [hg₀,hg₁]
    simp
    exact q.source.trans q.target.symm

end Speed


section Stability
variable {X : Type*} [MetricSpace X] {δ : ℝ}

/-- δ/5 一致邻域中，同调类不变。连接两条闭路任意对应点的短路径，
    用区间连通归纳拼接小四边形。首尾连接弧无需事先选成同一条路径。 -/
theorem Gap.stable (hi : Intrinsic X) (hδ : 0 < δ) (hg : Gap X δ)
    (p q : Loop X) (hclose : ∀ s : I, dist (p.p s) (q.p s) < δ/5) :
    p.cls = q.cls := by
  have hpos : 0 < δ/5 := by linarith
  choose r hr using fun s => hi.path_lt (hclose s)
  let d (s : I) := edge F (r s).toContinuousMap
  let P : I → I → Prop := fun s t =>
    edge F (p.p.subpath s t).toContinuousMap =
      -d s + edge F (q.p.subpath s t).toContinuousMap + d t
  have tr : IsTrans I P := by
    constructor
    intro s t u h h'
    unfold P at *
    rw [← split_path F p.p s t u,← split_path F q.p s t u,h,h']
    abel
  have step (s t : I)
      (hp : (p.p.subpath s t).length < ENNReal.ofReal (δ/5))
      (hq : (q.p.subpath s t).length < ENNReal.ofReal (δ/5)) : P s t := by
    have he := hg.replace (p.p.subpath s t)
      (((r s).trans (q.p.subpath s t)).trans (r t).symm) (by
      rw [Path.length_trans,Path.length_trans,Path.length_symm]
      apply lt_of_le_of_lt (add_le_add hp.le
        (add_le_add (add_le_add (hr s).le hq.le) (hr t).le))
      rw [← ENNReal.ofReal_add hpos.le hpos.le,
        ← ENNReal.ofReal_add (by linarith) hpos.le,
        ← ENNReal.ofReal_add hpos.le (by linarith),ENNReal.ofReal_lt_ofReal_iff hδ]
      linarith)
    rw [Singular.join,Singular.join,chain_reverse] at he
    unfold P
    rw [neg_eq]
    exact he
  have loc : ∀ s : I, ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    intro s
    filter_upwards [short_subpaths p.finite s hpos,short_subpaths q.finite s hpos]
      with t hp hq
    exact ⟨step s t hp hq,step t s
      (by rwa [← Path.symm_subpath p.p s t,Path.length_symm])
      (by rwa [← Path.symm_subpath q.p s t,Path.length_symm])⟩
  have h := PreconnectedSpace.induction₂' P loc tr 0 1
  have hends : d 0 = d 1 := by
    let r₀ := (r 0).cast p.p.source.symm q.p.source.symm
    let r₁ := (r 1).cast p.p.target.symm q.p.target.symm
    change edge F r₀.toContinuousMap = edge F r₁.toContinuousMap
    apply hg.replace
    apply lt_of_le_of_lt (add_le_add (hr 0).le (hr 1).le)
    rw [← ENNReal.ofReal_add hpos.le hpos.le, ENNReal.ofReal_lt_ofReal_iff hδ]
    linarith
  unfold P at h
  rw [Path.subpath_zero_one,Path.subpath_zero_one,hends,add_comm (-_),add_assoc,
    neg_add_cancel,add_zero] at h
  exact Subtype.ext h

end Stability


section Compactness
variable {X ι : Type*} [MetricSpace X] {L δ : ℝ}

/-- 共同速度界把逐点闭包中的近似自动升级为一致近似。
    这是 Ascoli 定理在此处需要的有限网步骤。 -/
lemma uniform_approx {T : Set (ℝ × (I → X))} {y : ℝ × (I → X)}
    (hL : 0 < L) (hT : ∀ z ∈ T, Speed L z.2) (hy : y ∈ closure T)
    (h : Speed L y.2) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ T, ∀ s, dist (y.2 s) (z.2 s) < r := by
  obtain ⟨A,hA,cover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := I)).totallyBounded (r/3/L) (by positivity)
  have near : ∀ᶠ z : ℝ × (I → X) in 𝓝 y,
      ∀ t ∈ A, dist (y.2 t) (z.2 t) < r/3 := by
    rw [hA.eventually_all]
    intro t _
    exact (isOpen_lt (f := fun z : ℝ × (I → X) => dist (y.2 t) (z.2 t))
      (g := fun _ => r/3) (by fun_prop) continuous_const).mem_nhds (by
        change dist (y.2 t) (y.2 t) < r/3
        rw [dist_self]; positivity)
  obtain ⟨z,hz,hzT⟩ := mem_closure_iff_nhds.mp hy _ near
  refine ⟨z,hzT,fun s => ?_⟩
  obtain ⟨t,ht,hs⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ s))
  rw [Metric.mem_ball,Subtype.dist_eq, Real.dist_eq, lt_div_iff₀ hL,mul_comm] at hs
  apply (dist_triangle4_right (y.2 s) (z.2 s) (y.2 t) (z.2 t)).trans_lt
  linarith [h s t,hT z hzT s t,hz t ht]

/-- 对每个已实现的非零同调类，从逐点紧性直接取最短代表。
    在乘积空间中同时保存候选长度 L 和速度不超过 L 的映射。
    这样取极限时无需交换弧长的上确界和下极限。 -/
theorem Loop.shortest [CompactSpace X] (hi : Intrinsic X)
    (hδ : 0 < δ) (hg : Gap X δ) (u : Loop X) (hu : u.cls ≠ 0) :
    ∃ v : Loop X, v.cls = u.cls ∧ ∀ w : Loop X, w.cls = u.cls → v.len ≤ w.len := by
  let T : Set (ℝ × (I → X)) := {z | z.1 ∈ Set.Icc 0 u.len ∧ Speed z.1 z.2 ∧
    ∃ v : Loop X, v.cls = u.cls ∧ z.2 = v.p}
  have candidate (w : Loop X) (hw : w.cls = u.cls) (hl : w.len ≤ u.len) :
      ∃ z ∈ T, z.1 = w.len := by
    have hn : w.cls ≠ 0 := hw ▸ hu
    obtain ⟨v,hv,hs,_⟩ := w.normalize hn
    exact ⟨(w.len,v.p),⟨⟨(w.len_pos hn).le,hl⟩,hs,v,hv.trans hw,rfl⟩,rfl⟩
  let K := Set.Icc 0 u.len ×ˢ (Set.univ : Set (I → X))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have sub : closure T ⊆ K := closure_minimal (fun z hz => ⟨hz.1,Set.mem_univ _⟩) hK.isClosed
  have hc := hK.of_isClosed_subset isClosed_closure sub
  obtain ⟨z,hz,_⟩ := candidate u rfl le_rfl
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn ⟨z,subset_closure hz⟩ continuous_fst.continuousOn
  have hL : y.1 ∈ Set.Icc 0 u.len := (sub hy).1
  have hspeed : Speed y.1 y.2 := by
    intro s t
    let A := {w : ℝ × (I → X) | dist (w.2 s) (w.2 t) ≤ w.1 * |(s : ℝ)-t|}
    have hA : IsClosed A := isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun w (hw : w ∈ T) => hw.2.1 s t) hA hy
  have hloop : y.2 0 = y.2 1 := by
    let A := {w : ℝ × (I → X) | w.2 0 = w.2 1}
    have hA : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hA hy
    intro w hw
    obtain ⟨v,_,hv⟩ := hw.2.2
    change w.2 0 = w.2 1
    rw [hv,Path.source,Path.target]
  let p : Path (y.2 0) (y.2 0) := ⟨⟨y.2,hspeed.continuous hL.1⟩,rfl,hloop.symm⟩
  have hp := Speed.length (p := p) hspeed hL.1
  let v : Loop X := ⟨_,p,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp⟩
  have hlen : v.len ≤ y.1 := ENNReal.toReal_le_of_le_ofReal hL.1 hp
  have mono (w : ℝ × (I → X)) (h : Speed w.1 w.2) (hle : w.1 ≤ u.len) : Speed u.len w.2 :=
    fun s t => (h s t).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  obtain ⟨w,hw,hw'⟩ := uniform_approx (u.len_pos hu)
    (T := T) (fun w hw => mono w hw.2.1 hw.1.2) hy (mono y hspeed hL.2)
    (show 0 < δ/5 by positivity)
  obtain ⟨a,ha,ha'⟩ := hw.2.2
  rw [ha'] at hw'
  refine ⟨v,(hg.stable hi hδ v a hw').trans ha,?_⟩
  intro b hb
  rcases le_total b.len u.len with h | h
  · obtain ⟨w,hw,he⟩ := candidate b hb h
    exact hlen.trans ((hmin (subset_closure hw)).trans_eq he)
  · exact hlen.trans (hL.2.trans h)

variable [Fintype ι] [Nonempty ι]

/-- 同时取极小基、把每个成员重新参数化，并检验其真实总长未改变。 -/
theorem Family.best_regular [CompactSpace X] (hi : Intrinsic X)
    (hδ : 0 < δ) (hg : Gap X δ) (start : Family (loops X) ι) :
    ∃ A : Family (loops X) ι, A.Best ∧ ∀ i, Speed (A.curve i).len (A.curve i).p := by
  obtain ⟨B,hB⟩ := Family.exists_best (S := loops X) (Loop.shortest hi hδ hg) start
  choose v hv hv' hvlen using fun i => (B.curve i).normalize (B.cls_ne i)
  have he (i : ι) : (v i).len = (B.curve i).len := by
    apply (hvlen i).antisymm
    by_contra! h
    have hc := B.no_shorter hB i (v i) h
    have hl : (loops X).cls (v i) = B.basis i := (hv i).trans (B.cls_eq i)
    simp [hl] at hc
  let A : Family (loops X) ι := ⟨v,B.basis,fun i => (hv i).trans (B.cls_eq i)⟩
  refine ⟨A,?_,fun i => ?_⟩
  · have hcost : A.cost = B.cost :=
      Finset.prod_congr rfl fun i _ => he i
    intro D
    rw [hcost]
    exact hB D
  · change Speed (v i).len (v i).p
    rw [he]; exact hv' i

end Compactness


section Arcs
variable {X : Type*} [MetricSpace X] {x y : X} {u v : Loop X} {l m δ : ℝ}

/-- 两条弧有相同的端点。模二下方向相反不影响求和。 -/
def Pieces (u : Loop X) (x y : X) (l m : ℝ) : Prop :=
  ∃ a b : Chain X, Leg u.trace x y l a ∧ Leg u.trace x y m b ∧
    a+b = (u.cls : Chain X) ∧ l+m = u.len

lemma Pieces.swap (h : Pieces u x y l m) : Pieces u x y m l := by
  obtain ⟨a,b,p,q,he,hl⟩ := h
  exact ⟨b,a,q,p,by rwa [add_comm],by rwa [add_comm]⟩

lemma Pieces.reverse (h : Pieces u x y l m) : Pieces u y x l m := by
  obtain ⟨a,b,p,q,he,hl⟩ := h
  exact ⟨a,b,p.reverse,q.reverse,he,hl⟩

lemma Loop.leg (u : Loop X) (h : Speed u.len u.p) {s t : I} (hst : s ≤ t) :
    Leg u.trace (u.p s) (u.p t) (u.len * ((t : ℝ)-s))
      (edge F (u.p.subpath s t).toContinuousMap) := by
  have hu : 0 ≤ u.len := ENNReal.toReal_nonneg
  exact ⟨mul_nonneg hu (sub_nonneg.mpr hst),u.p.subpath s t,h.length_sub hu hst,
    by rw [Path.range_subpath]; exact Set.image_subset_range _ _,rfl⟩

lemma Loop.ordered_witness (u : Loop X) (h : Speed u.len u.p) {s t : I} (hst : s ≤ t) :
    ∃ b : Chain X, Leg u.trace (u.p s) (u.p t) (u.len * ((t : ℝ)-s))
      (edge F (u.p.subpath s t).toContinuousMap) ∧
      Leg u.trace (u.p s) (u.p t) (u.len * (1-((t : ℝ)-s))) b ∧
      edge F (u.p.subpath s t).toContinuousMap + b = (u.cls : Chain X) := by
  have hp := u.leg h hst
  have hs := u.leg h (show (0 : I) ≤ s from s.property.1)
  have ht := u.leg h (show t ≤ 1 from t.property.2)
  have hs' : Leg u.trace u.base (u.p s) (u.len * ((s : ℝ)-0))
      (edge F (u.p.subpath 0 s).toContinuousMap) := by
    change Leg u.trace u.base (u.p s) (u.len * ((s : ℝ)-(↑(0 : I) : ℝ))) _
    conv at hs => arg 2; rw [Path.source]
    exact hs
  have ht' : Leg u.trace (u.p t) u.base (u.len * (1-(t : ℝ)))
      (edge F (u.p.subpath t 1).toContinuousMap) := by
    change Leg u.trace (u.p t) u.base (u.len * ((↑(1 : I) : ℝ)-t)) _
    conv at ht => arg 3; rw [Path.target]
    exact ht
  have wrap := hs'.reverse.join ht'.reverse
  rw [show u.len*((s : ℝ)-0)+u.len*(1-(t : ℝ)) =
    u.len*(1-((t : ℝ)-s)) by ring] at wrap
  refine ⟨_,hp,wrap,?_⟩
  rw [← add_assoc,add_comm (edge F (u.p.subpath s t).toContinuousMap),
    split_path,split_whole]
  rfl

lemma Loop.ordered (u : Loop X) (h : Speed u.len u.p) {s t : I} (hst : s ≤ t) :
    Pieces u (u.p s) (u.p t) (u.len * ((t : ℝ)-s))
      (u.len * (1-((t : ℝ)-s))) := by
  obtain ⟨b,hp,hq,he⟩ := u.ordered_witness h hst
  exact ⟨_,b,hp,hq,he,by ring⟩

/-- 切开任意参数对，包括绕过参数接缝及相同参数。 -/
lemma Loop.pieces (u : Loop X) (h : Speed u.len u.p) (s t : I) :
    Pieces u (u.p s) (u.p t) (u.len * |(s : ℝ)-t|)
      (u.len * (1-|(s : ℝ)-t|)) := by
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
    exact u.ordered h hst
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hts))]
    exact (u.ordered h hts).reverse

lemma Protected.ordered (hu : Protected u) (hi : Intrinsic X)
    (h : Pieces u x y l m) (hle : l ≤ m) : dist x y = l := by
  obtain ⟨a,b,p,q,he,hl⟩ := h
  exact hu.distance hi p q he hl.le hle

/-- 原文的半周性质，写成对所有参数的精确距离公式。 -/
theorem Protected.halves (hu : Protected u) (hi : Intrinsic X) (h : Speed u.len u.p)
    (s t : I) : dist (u.p s) (u.p t) = u.len * circleGap s t := by
  have hp := u.pieces h s t
  have hn : 0 ≤ u.len := ENNReal.toReal_nonneg
  unfold circleGap
  rcases le_total |(s : ℝ)-t| (1-|(s : ℝ)-t|) with hst | hts
  · rw [min_eq_left hst]
    exact hu.ordered hi hp (mul_le_mul_of_nonneg_left hst hn)
  · rw [min_eq_right hts]
    exact hu.ordered hi hp.swap (mul_le_mul_of_nonneg_left hts hn)

lemma Protected.cut (hu : Protected u) (hi : Intrinsic X) (h : Speed u.len u.p)
    (hx : x ∈ u.trace) (hy : y ∈ u.trace) :
    ∃ m : ℝ, Pieces u x y (dist x y) m ∧ dist x y ≤ m := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  have hp := u.pieces h s t
  rcases le_total (u.len * |(s : ℝ)-t|) (u.len * (1-|(s : ℝ)-t|)) with h₁ | h₂
  · rw [hu.ordered hi hp h₁]; exact ⟨_,hp,h₁⟩
  · rw [hu.ordered hi hp.swap h₂]; exact ⟨_,hp.swap,h₂⟩

/-- 非零成员在半开参数区间单射。0 和 1 仍是同一点。 -/
lemma Protected.simple (hu : Protected u) (hi : Intrinsic X) (h : Speed u.len u.p)
    (hn : u.cls ≠ 0) : Set.InjOn u.p (Set.Ico 0 1) := by
  intro s hs t ht he
  have hd := hu.halves hi h s t
  rw [he,dist_self] at hd
  have hgap : circleGap s t = 0 := (mul_eq_zero.mp hd.symm).resolve_left (u.len_pos hn).ne'
  have h₀ : 0 ≤ (s : ℝ) := s.property.1
  have h₁ : 0 ≤ (t : ℝ) := t.property.1
  have h₂ : (s : ℝ) < 1 := hs.2
  have h₃ : (t : ℝ) < 1 := ht.2
  have hlt : |(s : ℝ)-t| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  unfold circleGap at hgap
  rcases le_total |(s : ℝ)-t| (1-|(s : ℝ)-t|) with hst | hts
  · rw [min_eq_left hst,abs_eq_zero,sub_eq_zero] at hgap
    exact Subtype.ext hgap
  · rw [min_eq_right hts] at hgap
    linarith

/-- 沿用主定理文件中以距离局部极小定义的闭测地线。 -/
def Protected.geodesic (hu : Protected u) (hi : Intrinsic X) (h : Speed u.len u.p)
    (hn : u.cls ≠ 0) : ClosedGeodesic X where
  base := u.base
  path := u.p
  rectifiable := u.finite
  positive := (ENNReal.toReal_pos_iff.mp (u.len_pos hn)).1
  localMin := ⟨1,one_pos,fun s t _ => hu.halves hi h s t⟩

/-- 两个极小基成员只要在第二个交点横截，就不可能另有第一个交点。
    半周推论先迫使两个圆都在交点对处对径，随后固定第二个圆的一半，
    两次代入第一个圆的两半，再分别缩角。 -/
theorem Protected.at_most_one (hu : Protected u) (hv : Protected v)
    (hi : Intrinsic X) (hδ : 0 < δ) (hg : Gap X δ)
    (su : Speed u.len u.p) (sv : Speed v.len v.p)
    (hx : x ∈ u.trace ∩ v.trace) (hy : y ∈ u.trace ∩ v.trace)
    (hcross : Transverse u.trace v.trace y) : x = y := by
  by_contra hxy
  obtain ⟨m,⟨a,b,p,q,he,hl⟩,hm⟩ := hu.cut hi su hx.1 hy.1
  obtain ⟨n,⟨c,d,r,s,he',hl'⟩,hn⟩ := hv.cut hi sv hx.2 hy.2
  have h₁ := hu.antipodal hi hxy hcross p q he hl.le hm r
  have h₂ := hv.antipodal hi hxy hcross.symm r s he' hl'.le hn p
  subst m n
  obtain ⟨w,hw,hw'⟩ := shorter_corner hi hδ hg hxy hcross p r rfl
  obtain ⟨z,hz,hz'⟩ := shorter_corner hi hδ hg hxy hcross q r rfl
  apply hu w z (hw.trans_eq hl) (hz.trans_eq hl)
  rw [hw',hz',add_add_add_comm,twice_zero,add_zero,he]

end Arcs


section ChartGap
variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 落在同一个凸坐标片内的任意闭路都在本文件的奇异同调模型中为零。
    同伦直接用坐标片里的仿射收缩构造，无需光滑性。 -/
theorem chart_zero (e : OpenPartialHomeomorph M E)
    {U : Set E} (hu : U ⊆ e.target) (hconv : Convex ℝ U)
    {x : M} (p : Path x x) (hp : ∀ t, p t ∈ e.source ∩ e ⁻¹' U) :
    loopClass F p = 0 := by
  have hx : e x ∈ U := by
    have h := (hp 0).2
    rwa [Set.mem_preimage,p.source] at h
  have hc : Continuous (fun t => e (p t)) :=
    e.continuousOn.comp_continuous p.continuous (fun t => (hp t).1)
  let g : I × I → E := fun z => (1-(z.1 : ℝ)) • e (p z.2) + (z.1 : ℝ) • e x
  have hg : Continuous g := by
    have hc' : Continuous (fun z : I × I => e (p z.2)) := hc.comp continuous_snd
    have hc₁ : Continuous (fun z : I × I => (z.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub hc₁).smul hc').add (hc₁.smul continuous_const)
  let H : C(I × I,M) := ⟨e.symm ∘ g,e.continuousOn_symm.comp_continuous hg fun z =>
    hu (hconv (hp z.2).2 hx (sub_nonneg.mpr z.1.property.2) z.1.property.1
      (sub_add_cancel _ _))⟩
  have he : loopClass F p = loopClass F (Path.refl x) := by
    apply free_homotopy F H
    · intro t
      change e.symm (g (0,t)) = p t
      simpa [g] using e.left_inv (hp t).1
    · intro t
      change e.symm (g (1,t)) = x
      have hxs : x ∈ e.source := by simpa using (hp 0).1
      simpa [g] using e.left_inv hxs
    · intro t
      change e.symm (g (t,0)) = e.symm (g (t,1))
      simp [g]
  exact he.trans (Subtype.ext (constant_edge F x))

/-- 紧致有图册的度量空间自动具有正的模二同调收缩腰长。
    Lebesgue 数仅用于证明正性，不进入主定理常数。 -/
theorem gap_of_charts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompactSpace M] [ChartedSpace E M] :
    ∃ δ : ℝ, 0 < δ ∧ Gap M δ := by
  have local_chart (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ y : M, ∀ p : Path y y, (∀ t, p t ∈ V) → loopClass F p = 0 := by
    let e := chartAt E x
    have hx : x ∈ e.source := mem_chart_source E x
    obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
    exact ⟨_,e.isOpen_inter_preimage (Metric.isOpen_ball (x := e x) (ε := r)),
      ⟨hx,Metric.mem_ball_self hr⟩,fun _ p => chart_zero e hU (convex_ball _ _) p⟩
  choose V hV hmem hzero using local_chart
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hmem x⟩)
  refine ⟨δ,hδ,?_⟩
  intro x p hp
  obtain ⟨y,hy⟩ := hcover x (Set.mem_univ _)
  apply hzero y x p
  intro t
  apply hy
  have h := (on_path_edist p t 0).trans_lt hp
  rwa [Path.source,edist_dist,ENNReal.ofReal_lt_ofReal_iff hδ] at h

end ChartGap


section Trace
variable {X : Type*} [MetricSpace X] {u v : Loop X} {δ : ℝ}

/-- 同一圆上两点的最短弧，与其不越接缝的弧只可能相差整圆。 -/
lemma Protected.short_arc_ordered (hv : Protected v) (hi : Intrinsic X)
    (sv : Speed v.len v.p) {s t : I} (hst : s ≤ t) :
    ∃ c : Chain X, Leg v.trace (v.p s) (v.p t) (dist (v.p s) (v.p t)) c ∧
      (edge F (v.p.subpath s t).toContinuousMap + c = 0 ∨
       edge F (v.p.subpath s t).toContinuousMap + c = (v.cls : Chain X)) := by
  obtain ⟨b,p,q,he⟩ := v.ordered_witness sv hst
  have he' : v.len*((t : ℝ)-s)+v.len*(1-((t : ℝ)-s)) ≤ v.len := by
    exact le_of_eq (by ring)
  rcases le_total (v.len*((t : ℝ)-s)) (v.len*(1-((t : ℝ)-s))) with h | h
  · rw [hv.distance hi p q he he' h]
    exact ⟨_,p,.inl (twice_zero _)⟩
  · rw [hv.distance hi q p ((add_comm _ _).trans he) ((add_comm _ _).le.trans he') h]
    exact ⟨_,q,.inr he⟩

lemma Protected.short_arc (hv : Protected v) (hi : Intrinsic X)
    (sv : Speed v.len v.p) (s t : I) :
    ∃ c : Chain X, Leg v.trace (v.p s) (v.p t) (dist (v.p s) (v.p t)) c ∧
      (edge F (v.p.subpath s t).toContinuousMap + c = 0 ∨
       edge F (v.p.subpath s t).toContinuousMap + c = (v.cls : Chain X)) := by
  rcases le_total s t with h | h
  · exact hv.short_arc_ordered hi sv h
  obtain ⟨c,hc,he⟩ := hv.short_arc_ordered hi sv h
  rw [dist_comm,← Path.symm_subpath v.p t s,chain_reverse]
  exact ⟨c,hc.reverse,he⟩

/-- 若另一条任意有限长闭路的像包含在极小基的一个圆中，其模二类只能是
    零或该圆的类。证明对参考圆上的坐标逐点任意选取，坐标跳变跨过接缝
    时产生整圆，完整绕行后再模二相消。不要求同一基点或同一参数化。 -/
theorem Protected.trace_class (hv : Protected v) (hi : Intrinsic X)
    (hδ : 0 < δ) (hg : Gap X δ) (sv : Speed v.len v.p)
    (hs : u.trace ⊆ v.trace) (hu : u.cls ≠ 0) : u.cls = v.cls := by
  classical
  have preimage (x : X) : ∃ t, x ∈ v.trace → v.p t = x := by
    by_cases h : x ∈ v.trace
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose rep hrep using preimage
  let f (s : I) := rep (u.p s)
  have hrep' (s : I) : v.p (f s) = u.p s := hrep _ (hs ⟨s,rfl⟩)
  let D (s t : I) := edge F (v.p.subpath (f s) (f t)).toContinuousMap +
    edge F (u.p.subpath s t).toContinuousMap
  let P : I → I → Prop := fun s t => D s t = 0 ∨ D s t = (v.cls : Chain X)
  have tr : IsTrans I P := by
    constructor
    intro s t z h₁ h₂
    have he : D s t + D t z = D s z := by
      unfold D
      rw [add_add_add_comm,split_path,split_path]
    unfold P at *
    rw [← he]
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁,h₂,twice_zero]
  have hpos : 0 < δ/3 := by linarith
  have step (s t : I) (h : (u.p.subpath s t).length < ENNReal.ofReal (δ/3)) : P s t := by
    obtain ⟨c,hc,he⟩ := hv.short_arc hi sv (f s) (f t)
    rw [hrep',hrep'] at hc
    obtain ⟨_,q,hq,_,heq⟩ := hc
    have hq' := hq.trans ((edist_dist _ _).symm.le.trans (u.p.subpath s t).edist_le_length)
    have he' : edge F (u.p.subpath s t).toContinuousMap = c := by
      apply Eq.trans _ heq
      apply hg.replace
      apply lt_of_le_of_lt (add_le_add h.le (hq'.trans h.le))
      rw [← ENNReal.ofReal_add hpos.le hpos.le,ENNReal.ofReal_lt_ofReal_iff hδ]
      linarith
    unfold P D
    rwa [he']
  have loc : ∀ s : I, ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
    intro s
    filter_upwards [short_subpaths u.finite s hpos] with t ht
    exact ⟨step s t ht,step t s (by rwa [← Path.symm_subpath u.p s t,Path.length_symm])⟩
  have h := PreconnectedSpace.induction₂' P loc tr 0 1
  have hf : f 0 = f 1 := by simp [f]
  have he : D 0 1 = (u.cls : Chain X) := by
    unfold D
    rw [hf,Path.subpath_self,Path.subpath_zero_one]
    change edge F (ContinuousMap.const I (v.p (f 1))) + _ = _
    rw [constant_edge,zero_add]
    rfl
  unfold P at h
  rw [he] at h
  exact Subtype.ext (h.resolve_left (fun h₀ => hu (Subtype.ext h₀)))

end Trace


section Germ
variable {X : Type*} [MetricSpace X] {δ : ℝ}

def Simple (c : ClosedGeodesic X) : Prop := Set.InjOn c.path (Set.Ico 0 1)
def Trace (c : ClosedGeodesic X) : Set X := Set.range c.path
def Cls (c : ClosedGeodesic X) : H1 F X := loopClass F c.path

/-- 两条曲线在 y 附近的局部选择。若它们不沿同一弧延伸，
    则交点孤立，并满足前文等半径刻画的角度分离。 -/
def Germ (T U : Set X) (y : X) : Prop :=
  (∀ᶠ z in 𝓝 y, z ∈ T → z ∈ U) ∨
  ((∀ᶠ z in 𝓝 y, z ∈ T ∩ U → z = y) ∧ Transverse T U y)

def GermLaw (X : Type*) [MetricSpace X] : Prop :=
  ∀ c d : ClosedGeodesic X, Simple c → Simple d →
    ∀ y ∈ Trace c ∩ Trace d, Germ (Trace c) (Trace d) y

/-- 利用连通性把局部延伸推至整个参数圆。
    同一条局部弧的重合可以延伸到整圆，不需假定初值问题有全局解。 -/
theorem germ_propagation (u v : Loop X)
    (h : ∀ x ∈ u.trace ∩ v.trace, Germ u.trace v.trace x)
    (hs : ¬ u.trace ⊆ v.trace) {y : X} (hy : y ∈ u.trace ∩ v.trace) :
    Transverse u.trace v.trace y := by
  let P (x : X) := ∀ᶠ z in 𝓝 x, z ∈ u.trace → z ∈ v.trace
  let A := {s : I | P (u.p s)}
  have hopen : IsOpen A := isOpen_setOfPred_eventually_nhds.preimage u.p.continuous
  have h₀ (s : I) : u.p s ∈ u.trace := ⟨s,rfl⟩
  have h₁ (s : I) (hs : s ∈ A) : u.p s ∈ v.trace :=
    (show P (u.p s) from hs).self_of_nhds (h₀ s)
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro s hs
    change ¬P (u.p s) at hs
    change ∀ᶠ t in 𝓝 s, t ∉ A
    by_cases hv : u.p s ∈ v.trace
    · have hi := ((h _ ⟨h₀ s,hv⟩).resolve_left hs).1
      filter_upwards [u.p.continuous.continuousAt.eventually hi] with t ht
      intro hat
      have e := ht ⟨h₀ t,h₁ t hat⟩
      apply hs
      rw [← e]
      exact hat
    · have hc : IsClosed v.trace := (isCompact_range v.p.continuous).isClosed
      filter_upwards [u.p.continuous.continuousAt.preimage_mem_nhds
        (hc.isOpen_compl.mem_nhds hv)] with t ht
      exact fun hat => ht (h₁ t hat)
  rcases h _ hy with incl | cross
  · obtain ⟨s,rfl⟩ := hy.1
    have he := IsClopen.eq_univ (s := A) ⟨hclosed,hopen⟩ ⟨s,incl⟩
    exact (hs (by rintro _ ⟨t,rfl⟩; exact h₁ t (by rw [he]; trivial))).elim
  · exact cross.2

theorem Protected.transverse {u v : Loop X} (hu : Protected u) (hv : Protected v)
    (hi : Intrinsic X) (hδ : 0 < δ) (hg : Gap X δ) (geo : GermLaw X)
    (su : Speed u.len u.p) (sv : Speed v.len v.p)
    (nu : u.cls ≠ 0) (nv : v.cls ≠ 0) (hne : u.cls ≠ v.cls)
    {y : X} (hy : y ∈ u.trace ∩ v.trace) : Transverse u.trace v.trace y := by
  have hgerm := geo (hu.geodesic hi su nu) (hv.geodesic hi sv nv)
    (hu.simple hi su nu) (hv.simple hi sv nv)
  exact germ_propagation u v hgerm (fun hs => hne (hv.trace_class hi hδ hg sv hs nu)) hy

/-- 模二形式只要求非退化、交替，以及不相交的曲线相交数为零。
    不预设如何为相交点计数，也不预设曲线只相交一次。 -/
structure Intersection (X : Type*) [MetricSpace X] where
  form : LinearMap.BilinForm F (H1 F X)
  nonsingular : form.Nondegenerate
  alternating : ∀ x, form x x = 0
  disjoint_zero : ∀ c d : ClosedGeodesic X, Simple c → Simple d →
    Disjoint (Trace c) (Trace d) → form (Cls c) (Cls d) = 0

/-- 原稿第七节相交对的结论，同时给出奇异同调类的模二配对值。 -/
def HasPair (J : Intersection X) (B : ℝ) : Prop :=
  ∃ c d : ClosedGeodesic X, Simple c ∧ Simple d ∧
    J.form (Cls c) (Cls d) = 1 ∧
    (∃ y, Trace c ∩ Trace d = {y} ∧ Transverse (Trace c) (Trace d) y) ∧
    c.len * d.len ≤ B

/-- 从任何一组闭路的乘积上界得到单交点对，无需预先给出极小基。 -/
theorem intersecting_pair [CompactSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (hi : Intrinsic X) (hδ : 0 < δ) (hg : Gap X δ) (geo : GermLaw X)
    (J : Intersection X) (start : Family (loops X) ι)
    {B : ℝ} (hB : 0 < B) (hbound : start.cost ≤ B ^ Fintype.card ι) :
    HasPair J (B ^ 2) := by
  obtain ⟨A,hA,hreg⟩ := Family.best_regular hi hδ hg start
  obtain ⟨i,j,hij,hform,hlen⟩ := A.small_pair J.form J.nonsingular J.alternating
    hB ((hA start).trans hbound)
  have hneq : (A.curve i).cls ≠ (A.curve j).cls := by
    intro h
    apply hij
    exact A.basis.injective (((A.cls_eq i).symm.trans h).trans (A.cls_eq j))
  have prot := A.protected_of_best hA
  let γ (k : ι) := (prot k).geodesic hi (hreg k) (A.cls_ne k)
  have simple (k : ι) : Simple (γ k) := (prot k).simple hi (hreg k) (A.cls_ne k)
  refine ⟨γ i,γ j,simple i,simple j,hform,?_,hlen⟩
  have hnot : ¬Disjoint (Trace (γ i)) (Trace (γ j)) := by
    intro hd
    have he := J.disjoint_zero _ _ (simple i) (simple j) hd
    exact zero_ne_one (he.symm.trans hform)
  obtain ⟨y,hy,hy'⟩ := Set.not_disjoint_iff.mp hnot
  have hy₀ : y ∈ (A.curve i).trace ∩ (A.curve j).trace := ⟨hy,hy'⟩
  have hcross := (prot i).transverse (prot j) hi hδ hg geo (hreg i) (hreg j)
    (A.cls_ne i) (A.cls_ne j) hneq hy₀
  refine ⟨y,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hy,hy'⟩),hcross⟩
  intro x hx
  exact (prot i).at_most_one (prot j) hi hδ hg (hreg i) (hreg j) hx hy₀ hcross

/-- 直接代入主文件 HasShortBasis 中的几何平均界。b=2g 时即原稿推论。 -/
theorem pair_of_short_basis [CompactSpace X] [ChartedSpace Plane X]
    (hi : Intrinsic X) (geo : GermLaw X) (J : Intersection X)
    {b : ℕ} (hb : 0 < b) (h : HasShortBasis F X b (64 * L b)) :
    HasPair J (64^2 * L b ^ 2 * (surfaceArea X / b)) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨γ,⟨P,hP⟩,hprod⟩ := h
  let start : Family (loops X) (Fin b) :=
    ⟨fun i => ⟨_,(γ i).path,(γ i).rectifiable⟩,P,fun i => (hP i).symm⟩
  let D := surfaceArea X / (b : ℝ)
  let C := 64 * L b * Real.sqrt D
  change start.cost ^ ((b : ℝ)⁻¹) ≤ C at hprod
  have hr := Real.rpow_pos_of_pos start.cost_pos ((b : ℝ)⁻¹)
  have hC := hr.trans_le hprod
  have hd : 0 ≤ D := by
    by_contra! hd
    unfold C at hC
    rw [Real.sqrt_eq_zero_of_nonpos hd.le,mul_zero] at hC
    exact lt_irrefl _ hC
  have hc : start.cost ≤ C ^ Fintype.card (Fin b) := by
    rw [Fintype.card_fin]
    have hpow := pow_le_pow_left₀ hr.le hprod b
    rwa [Real.rpow_inv_natCast_pow start.cost_pos.le hb.ne'] at hpow
  obtain ⟨δ,hδ,hg⟩ := gap_of_charts (M := X) Plane
  have hp := intersecting_pair hi hδ hg geo J start hC hc
  unfold C at hp
  rw [mul_pow,mul_pow,Real.sq_sqrt hd] at hp
  exact hp

end Germ


section Directions
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : ClosedGeodesic X} {y : X} {D : X → E} {v w : E}

/-- 在 y 处用同一套线性化坐标比较附近两点的距离，只需上界。 -/
def LocalUpper (D : X → E) (y : X) : Prop :=
  ∀ K : ℝ, 1 < K → ∃ ρ : ℝ, 0 < ρ ∧ ∀ z w : X, dist z y < ρ → dist w y < ρ →
    dist z w ≤ K * dist (D z) (D w)

/-- 有向单位切向量。参数圆两端只要求单侧导数，两端切向量取同一个值。 -/
def Direction (D : X → E) (y : X) (c : ClosedGeodesic X) (v : E) : Prop :=
  ‖v‖ = 1 ∧ ∀ s : I, c.path s = y →
    HasDerivWithinAt (D ∘ c.path.extend) (c.len • v) (Set.Icc 0 1) (s : ℝ)

/-- 闭映射的初等邻域论证。用闭集的像把原像中所有局部估计同时推到像上。 -/
lemma on_trace_eventually {P : X → Prop}
    (h : ∀ s : I, c.path s = y → ∀ᶠ t in 𝓝 s, P (c.path t)) :
    ∀ᶠ z in 𝓝 y, z ∈ Trace c → P z := by
  let U := {s : I | ∀ᶠ t in 𝓝 s, P (c.path t)}
  have hoop : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hc := c.path.continuous.isClosedMap _ hoop.isClosed_compl
  have hy : y ∉ c.path '' Uᶜ := by
    rintro ⟨s,hs,e⟩
    exact hs (h s e)
  filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz
  rintro ⟨t,rfl⟩
  have ht : t ∈ U := by
    by_contra ht
    exact hz ⟨t,ht,rfl⟩
  exact (show ∀ᶠ a in 𝓝 t, P (c.path a) from ht).self_of_nhds

/-- 切向量定义的导数估计在等半径球面上的形式。 -/
lemma Direction.radial (h : Direction D y c v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, z ∈ Trace c →
    ∃ a : E, (a = v ∨ a = -v) ∧
      dist (D z - D y) (dist z y • a) ≤ ε * dist z y := by
  apply on_trace_eventually
  intro s hs
  obtain ⟨δ,hδ,hmin⟩ := c.localMin
  have ht : Tendsto ((↑) : I → ℝ) (𝓝 s) (𝓝[Set.Icc 0 1] (s : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtypeVal.continuousAt,Eventually.of_forall fun t => t.property⟩
  have he := ht.eventually ((h.2 s hs).isLittleO.def (mul_pos hε c.len_pos))
  have hn : ∀ᶠ t : I in 𝓝 s, |(t : ℝ)-s| < min δ (1/2) := by
    refine Metric.eventually_nhds_iff.mpr ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
    intro t ht
    simpa only [Subtype.dist_eq,Real.dist_eq] using ht
  filter_upwards [he,hn] with t he' hn'
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hn'
  have heq : dist (c.path t) y = c.len * |(t : ℝ)-s| := by
    have hgap : circleGap t s = |(t : ℝ)-s| := min_eq_left (by linarith)
    have hd := hmin t s (hgap ▸ h₀)
    rwa [hs,hgap] at hd
  simp only [Function.comp_apply,c.path.extend_apply t.property,
    c.path.extend_apply s.property,hs,Real.norm_eq_abs] at he'
  rw [heq]
  rcases le_total 0 ((t : ℝ)-s) with ht | ht
  · refine ⟨v,.inl rfl,?_⟩
    rw [dist_eq_norm,abs_of_nonneg ht,mul_comm c.len,← smul_smul]
    rw [abs_of_nonneg ht,mul_assoc,mul_comm c.len] at he'
    exact he'
  · refine ⟨-v,.inr rfl,?_⟩
    rw [dist_eq_norm,smul_neg,← neg_smul,abs_of_nonpos ht,mul_neg,neg_neg,
      mul_comm c.len,← smul_smul]
    rw [abs_of_nonpos ht,mul_assoc] at he'
    rw [mul_neg, mul_comm c.len] at he'
    exact he'

variable [StrictConvexSpace ℝ E]

lemma unit_distance_lt_two (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : v ≠ -w) : dist v w < 2 := by
  have hray : ¬ SameRay ℝ v (-w) :=
    fun he => hne (he.eq_of_norm_eq (by rw [norm_neg,hv,hw]))
  rw [dist_eq_norm,sub_eq_add_neg]
  simpa [hv,hw,one_add_one_eq_two] using norm_add_lt_of_not_sameRay hray

lemma angle_range (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : ¬ (v = w ∨ v = -w)) :
    ∃ m M : ℝ, 0 < m ∧ M < 2 ∧ ∀ a b : E, (a = v ∨ a = -v) → (b = w ∨ b = -w) →
      m ≤ dist a b ∧ dist a b ≤ M := by
  obtain ⟨h₀,h₁⟩ := not_or.mp hne
  have h₂ := unit_distance_lt_two hv hw h₁
  have h₃ := unit_distance_lt_two hv (show ‖-w‖ = 1 by rwa [norm_neg]) (by rwa [neg_neg])
  refine ⟨min (dist v w) (dist v (-w)),max (dist v w) (dist v (-w)),
    lt_min (dist_pos.mpr h₀) (dist_pos.mpr h₁),max_lt h₂ h₃,?_⟩
  rintro a b (ha | ha) (hb | hb) <;> subst a b
  · exact ⟨min_le_left _ _,le_max_left _ _⟩
  · exact ⟨min_le_right _ _,le_max_right _ _⟩
  · rw [show dist (-v) w = dist v (-w) by simpa using dist_neg_neg v (-w)]
    exact ⟨min_le_right _ _,le_max_right _ _⟩
  · rw [dist_neg_neg]
    exact ⟨min_le_left _ _,le_max_left _ _⟩

end Directions


section Angle
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : ClosedGeodesic X} {y : X} {D : X → E} {v w : E}

/-- 两条割线距离的双边估计仅在同一线性空间中使用。 -/
lemma compare_secants {a b z u : E} {t ε m M : ℝ} (ht : 0 ≤ t)
    (hz : dist z (t • a) ≤ ε*t) (hu : dist u (t • b) ≤ ε*t)
    (h : m ≤ dist a b ∧ dist a b ≤ M) :
    (m - 2*ε)*t ≤ dist z u ∧ dist z u ≤ (M + 2*ε)*t := by
  have h₁ := dist_triangle4_right z u (t • a) (t • b)
  have h₂ := dist_triangle4_right (t • a) (t • b) z u
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht] at h₁
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht,dist_comm _ z,dist_comm _ u] at h₂
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 ht]
  · linarith [mul_le_mul_of_nonneg_left h.2 ht]

/-- 两个不共线的单位切向量给出孤立横截交点。
    任意小尺度的常数损失都来自导数近似和度量上界，两者均可趋近于零。 -/
theorem transverse_of_directions [StrictConvexSpace ℝ E] (hD : LocalUpper D y)
    (hv : Direction D y c v) (hw : Direction D y d w) (hne : ¬ (v = w ∨ v = -w)) :
    (∀ᶠ z in 𝓝 y, z ∈ Trace c ∩ Trace d → z = y) ∧
    Transverse (Trace c) (Trace d) y := by
  obtain ⟨m,M,hm,hM,hbounds⟩ := angle_range hv.1 hw.1 hne
  have hmm := (hbounds v w (.inl rfl) (.inl rfl)).1.trans
    (hbounds v w (.inl rfl) (.inl rfl)).2
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min (show 0 < m/2 by linarith)
    (show 0 < (2-M)/2 by linarith))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  have hpos : 0 < M + 2*ε := by linarith
  have hl : 1 < 2/(M + 2*ε) := (lt_div_iff₀ hpos).mpr (by linarith)
  obtain ⟨K,hK,hK'⟩ := exists_between hl
  obtain ⟨ρ,hρ,hup⟩ := hD K hK
  obtain ⟨r₁,hr₁,hc⟩ := Metric.eventually_nhds_iff.mp (hv.radial hε)
  obtain ⟨r₂,hr₂,hd⟩ := Metric.eventually_nhds_iff.mp (hw.radial hε)
  let R := min (min r₁ r₂) ρ
  have hp : 0 < R := lt_min (lt_min hr₁ hr₂) hρ
  have est (t : ℝ) (ht : 0 ≤ t) (ht' : t < R) (z : X) (hz : z ∈ Trace c)
      (u : X) (hu : u ∈ Trace d) (hzy : dist z y = t) (huy : dist u y = t) :
      (m - 2*ε)*t ≤ dist (D z) (D u) ∧ dist z u ≤ (K * (M + 2*ε))*t := by
    obtain ⟨hs,hρ'⟩ := lt_min_iff.mp ht'
    obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hs
    obtain ⟨a,ha,ha'⟩ := hc (hzy.trans_lt ht₁) hz
    obtain ⟨b,hb,hb'⟩ := hd (huy.trans_lt ht₂) hu
    rw [hzy] at ha'
    rw [huy] at hb'
    have he' := compare_secants ht ha' hb' (hbounds a b ha hb)
    rw [dist_sub_right] at he'
    refine ⟨he'.1,(hup z u (hzy.trans_lt hρ') (huy.trans_lt hρ')).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he'.2 (by linarith)
  constructor
  · apply Metric.eventually_nhds_iff.mpr
    refine ⟨R,hp,?_⟩
    intro z hz hz'
    have h := (est _ dist_nonneg hz z hz'.1 z hz'.2 rfl rfl).1
    rw [dist_self] at h
    by_contra hn
    exact (mul_pos (by linarith : 0 < m - 2*ε) (dist_pos.mpr hn)).not_ge h
  · exact ⟨_,(lt_div_iff₀ hpos).mp hK',R,hp,fun t ht ht' z hz u hu hzy huy =>
      (est t ht.le ht' z hz u hu hzy huy).2⟩

/-- 留给微分几何的局部接口，只涉及测地线的正则性和初值唯一性。
    两者都在一个点的坐标中陈述。类的独立性、基、交点个数都不出现在条件里。 -/
structure InitialData (D : X → E) (y : X) : Prop where
  regular : ∀ c : ClosedGeodesic X, Simple c → y ∈ Trace c → ∃ v, Direction D y c v
  unique : ∀ c d : ClosedGeodesic X, Simple c → Simple d → y ∈ Trace c ∩ Trace d →
    ∀ v w : E, Direction D y c v → Direction D y d w → (v = w ∨ v = -w) →
      ∀ᶠ z in 𝓝 y, z ∈ Trace c → z ∈ Trace d

theorem InitialData.germ [StrictConvexSpace ℝ E] (h : InitialData D y) (hD : LocalUpper D y)
    (hc : Simple c) (hd : Simple d) (hy : y ∈ Trace c ∩ Trace d) :
    Germ (Trace c) (Trace d) y := by
  obtain ⟨v,hv⟩ := h.regular c hc hy.1
  obtain ⟨w,hw⟩ := h.regular d hd hy.2
  by_cases he : v = w ∨ v = -w
  · exact .inl (h.unique c d hc hd hy v w hv hw he)
  · exact .inr (transverse_of_directions hD hv hw he)

end Angle


section BallInterface
variable {X ι : Type*} [MetricSpace X]

def asLoop (c : ClosedGeodesic X) : Loop X := ⟨_,c.path,c.rectifiable⟩

/-- 从闭测地线定义的局部距离公式推出全参数区间上的速度界。
    若区间长于局部尺度，取中点归纳，每次把参数长度减半。 -/
lemma geodesic_speed (c : ClosedGeodesic X) : Speed c.len c.path := by
  obtain ⟨δ,hδ,hloc⟩ := c.localMin
  have bound (n : ℕ) : ∀ s t : I, |(s : ℝ)-t| < n*δ →
      dist (c.path s) (c.path t) ≤ c.len * |(s : ℝ)-t| := by
    induction n with
    | zero =>
      intro s t h
      simp at h
      exact ((abs_nonneg _).not_gt h).elim
    | succ n ih =>
      intro s t h
      rw [Nat.cast_succ,add_mul,one_mul] at h
      by_cases hn : n = 0
      · subst n
        simp only [Nat.cast_zero,zero_mul,zero_add] at h
        have hgap : circleGap s t ≤ |(s : ℝ)-t| := min_le_left _ _
        rw [hloc s t (hgap.trans_lt h)]
        exact mul_le_mul_of_nonneg_left hgap c.len_pos.le
      have hδ' : δ ≤ n * δ :=
        le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      let m : I := ⟨((s : ℝ)+t)/2,by
        constructor <;> linarith [s.property.1,s.property.2,t.property.1,t.property.2]⟩
      have hs : |(s : ℝ)-m| = |(s : ℝ)-t|/2 := by
        rw [show (s : ℝ)-m = ((s : ℝ)-t)/2 by dsimp [m]; ring, abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have ht : |(m : ℝ)-t| = |(s : ℝ)-t|/2 := by
        rw [show (m : ℝ)-t = ((s : ℝ)-t)/2 by dsimp [m]; ring, abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (dist_triangle _ (c.path m) _).trans
      apply (add_le_add (ih s m (by linarith)) (ih m t (by linarith))).trans
      rw [hs,ht,← mul_add,add_halves]
  intro s t
  obtain ⟨n,hn⟩ := exists_nat_gt (|(s : ℝ)-t|/δ)
  exact bound n s t ((div_lt_iff₀ hδ).mp hn)

lemma speed_iff {L : ℝ} {f : I → X} :
    Speed L f ↔ BKP.Geodesic.Speed L f := by
  simp only [Speed,BKP.Geodesic.Speed,Subtype.dist_eq,Real.dist_eq]

lemma protected_of_strict [Fintype ι] (A : Family (loops X) ι)
    (cost : (ι → ℝ) → ℝ)
    (strict : ∀ a b, (∀ i, 0 < a i) → (∀ i, a i ≤ b i) → (∃ i, a i < b i) →
      cost a < cost b)
    (opt : ∀ B : Family (loops X) ι, cost (fun i => (A.curve i).len) ≤
      cost (fun i => (B.curve i).len)) (i : ι) :
    Protected (A.curve i) := by
  let _ : Nonempty ι := ⟨i⟩
  have no (u : Loop X) (hu : u.len < (A.curve i).len) :
      A.basis.repr u.cls i = 0 := by
    by_contra hn
    obtain ⟨B,he,hother⟩ := A.replace i u hn
    apply (opt B).not_gt
    apply strict _ _ (B.positive) _ ⟨i,by rwa [he]⟩
    intro j
    by_cases hj : j = i
    · rw [hj,he]; exact hu.le
    · rw [hother j hj]; exact le_rfl
  intro p q hp hq hsum
  have he : p.cls + q.cls = A.basis i := (Subtype.ext hsum).trans (A.cls_eq i)
  have h := congrArg (fun v => A.basis.repr v i) he
  simp [no p hp,no q hq] at h

variable [Fintype ι]

/-- 对接 Represent.lean 给出的最优性量词。只需目标函数严格逐坐标单调。 -/
theorem basis_halves (hi : Intrinsic X) (B : Module.Basis ι F₂ (H1 F₂ X))
    (γ : ι → ClosedGeodesic X) (hγ : ∀ i, loopClass F₂ (γ i).path = B i)
    (cost : (ι → ℝ) → ℝ)
    (strict : ∀ a b, (∀ i, 0 < a i) → (∀ i, a i ≤ b i) → (∃ i, a i < b i) →
      cost a < cost b)
    (opt : ∀ (D : Module.Basis ι F₂ (H1 F₂ X))
      (base : ι → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      cost (fun i => (γ i).len) ≤ cost (fun i => (p i).length.toReal)) :
    ∀ i, ∀ s t : I, dist ((γ i).path s) ((γ i).path t) = (γ i).len * circleGap s t := by
  let A : Family (loops X) ι := ⟨fun i => asLoop (γ i),B,hγ⟩
  have hp := protected_of_strict A cost strict (fun D => opt D.basis _
    (fun i => (D.curve i).p) (fun i => (D.curve i).finite) D.cls_eq)
  exact fun i => (hp i).halves hi (geodesic_speed (γ i))

/-- 直接调用：从 shortest_product_basis 拆得 B、γ、hγ、_、opt 后，
    使用 product_basis_halves hi B γ hγ opt i s t。 -/
theorem product_basis_halves (hi : Intrinsic X) (B : Module.Basis ι F₂ (H1 F₂ X))
    (γ : ι → ClosedGeodesic X) (hγ : ∀ i, loopClass F₂ (γ i).path = B i)
    (opt : ∀ (D : Module.Basis ι F₂ (H1 F₂ X))
      (base : ι → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      (∏ i, (γ i).len) ≤ ∏ i, (p i).length.toReal) :
    ∀ i, ∀ s t : I, dist ((γ i).path s) ((γ i).path t) = (γ i).len * circleGap s t := by
  refine basis_halves hi B γ hγ (fun a => ∏ i, a i) ?_ opt
  rintro a b ha hab ⟨i,hi⟩
  exact Finset.prod_lt_prod₀ (fun j _ => ha j) (fun j _ => hab j) ⟨i,mem_univ _,hi⟩

/-- 与上条完全同型，适用于 shortest_sum_basis。 -/
theorem sum_basis_halves (hi : Intrinsic X) (B : Module.Basis ι F₂ (H1 F₂ X))
    (γ : ι → ClosedGeodesic X) (hγ : ∀ i, loopClass F₂ (γ i).path = B i)
    (opt : ∀ (D : Module.Basis ι F₂ (H1 F₂ X))
      (base : ι → X) (p : ∀ i, Path (base i) (base i)),
      (∀ i, (p i).length ≠ ⊤) → (∀ i, loopClass F₂ (p i) = D i) →
      (∑ i, (γ i).len) ≤ ∑ i, (p i).length.toReal) :
    ∀ i, ∀ s t : I, dist ((γ i).path s) ((γ i).path t) = (γ i).len * circleGap s t := by
  refine basis_halves hi B γ hγ (fun a => ∑ i, a i) ?_ opt
  rintro a b _ hab ⟨i,hi⟩
  exact Finset.sum_lt_sum (fun j _ => hab j) ⟨i,mem_univ _,hi⟩

end BallInterface

end BKP.Pair
