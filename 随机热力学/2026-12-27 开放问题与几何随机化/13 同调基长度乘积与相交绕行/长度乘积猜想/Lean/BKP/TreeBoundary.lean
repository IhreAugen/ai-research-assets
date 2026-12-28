module

public import BKP.TreeRelative

/-!
# 投影整条边界的类：穿孔面、三角片和极点圈

给定穿孔曲面在避极区域中的有限三角片、内边匹配和边界细分，
逐片投影到原曲面。模二时内边逐对相消，不要求面可定向。
边界分量可以有任意多个，也不要求开域本身连通。再用小圈沿帽
投影到缝的自由同伦，得到 `shell` 的实际几何来源。
-/

@[expose] public noncomputable section

open unitInterval BKP.Singular
open scoped Classical ENNReal

namespace BKP.Tree.Paired.Boundary

abbrev 𝔽 := ZMod 2

theorem neg_self {M : Type*} [AddCommGroup M] [Module 𝔽 M] (v : M) : -v = v := by
  rw [← neg_one_smul 𝔽 v, ZMod.neg_eq_self_mod_two, one_smul]

theorem twice_zero {M : Type*} [AddCommGroup M] [Module 𝔽 M] (v : M) : v + v = 0 := by
  simpa only [neg_self v] using neg_add_cancel v

section Pieces

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S]

/-- 一条连续边所对应的路径，端点由参数 0 和 1 给出。 -/
def asPath (f : C(I, S)) : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩

/-- 同一条边的两个参数化，可以互为反向。 -/
def Matches (f g : C(I, S)) : Prop := f = g ∨ f = (asPath g).symm.toContinuousMap

theorem Matches.edge_eq {f g : C(I, S)} (h : Matches f g) : edge 𝔽 f = edge 𝔽 g := by
  rcases h with rfl | rfl
  · rfl
  · rw [BKP.Singular.reverse, neg_self]
    rfl

/-- 指定三角片的三个边。 -/
def corner (i : Fin 3) : C(I, Triangle) :=
  if i = 0 then front else if i = 1 then back else diag

theorem triangle_zero (g : C(Triangle, S)) :
    ∑ i : Fin 3, edge 𝔽 (g.comp (corner i)) = 0 := by
  rw [Fin.sum_univ_three]
  have h₀ : corner 0 = front := by simp [corner]
  have h₁ : corner 1 = back := by simp [corner]
  have h₂ : corner 2 = diag := by simp [corner]
  rw [h₀, h₁, h₂, triangle, twice_zero]

/-- 先将三角片投影，再限制到边。 -/
def piece {N : ℕ} (π : C(Y, S)) (f : Fin N → C(Triangle, Y)) (i : Fin N × Fin 3) :
    C(I, S) := (π.comp (f i.1)).comp (corner i.2)

theorem pieces_zero {N : ℕ} (π : C(Y, S)) (f : Fin N → C(Triangle, Y)) :
    ∑ i, edge 𝔽 (piece π f i) = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero (fun i _ ↦ triangle_zero (π.comp (f i)))

/-- 一条闭路在给定两个标点之间的参数段。 -/
def interval (q : RingLoop S) (t : ℕ → I) (i : ℕ) : C(I, S) :=
  (q.2.subpath (t i) (t (i + 1))).toContinuousMap

theorem intervals_sum (q : RingLoop S) (t : ℕ → I) (n : ℕ) :
    ∑ i ∈ Finset.range n, edge 𝔽 (interval q t i) =
      edge 𝔽 (q.2.subpath (t 0) (t n)).toContinuousMap := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Path.subpath_self]
    exact (constant_edge 𝔽 _).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact split_path 𝔽 q.2 (t 0) (t n) (t (n + 1))

theorem full_loop (q : RingLoop S) (t : ℕ → I) (n : ℕ) (h₀ : t 0 = 0) (h₁ : t n = 1) :
    (∑ i : Fin n, edge 𝔽 (interval q t i.val)) = edge 𝔽 q.2.toContinuousMap := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ edge 𝔽 (interval q t i)),
    intervals_sum, h₀, h₁, Path.subpath_zero_one]
  rfl

end Pieces


section Triangulation

variable {Y S ι : Type*} [TopologicalSpace Y] [TopologicalSpace S]
  (π : C(Y, S)) (rim : ι → RingLoop S)

/-- 每片有三个边槽。每个内边占两个槽，边界分量的每小段占一个槽。
双射排除了重复计数和漏边。这里只输入边的参数化匹配，不输入任何同调关系。 -/
def Filled : Prop :=
  ∃ (N M : ℕ) (f : Fin N → C(Triangle, Y)) (n : ι → ℕ) (t : ι → ℕ → I)
      (idx : ((Fin M × Bool) ⊕ ((i : ι) × Fin (n i))) ≃ (Fin N × Fin 3)),
    (∀ i, t i 0 = 0) ∧ (∀ i, t i (n i) = 1) ∧
    (∀ j, Matches (piece π f (idx (.inl (j, true)))) (piece π f (idx (.inl (j, false))))) ∧
    ∀ i r, Matches (piece π f (idx (.inr ⟨i, r⟩))) (interval (rim i) (t i) r.val)

variable [Fintype ι]

/-- 将三角片三边之和按双射重排，消去内边并合并边界细分。
同调结论是全部边界分量的和，不对任何单个分量作零类假设。 -/
theorem Filled.boundary_zero (h : Filled π rim) :
    ∑ i, loopClass 𝔽 (rim i).2 = 0 := by
  obtain ⟨N, M, f, n, t, idx, h₀, h₁, hin, hout⟩ := h
  have hall := (Equiv.sum_comp idx (fun a ↦ edge 𝔽 (piece π f a))).trans (pieces_zero π f)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma] at hall
  have hinner : (∑ j : Fin M, ∑ b : Bool,
      edge 𝔽 (piece π f (idx (.inl (j, b))))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fintype.sum_bool, (hin j).edge_eq, twice_zero]
  rw [hinner, zero_add] at hall
  have hb : ∀ i, (∑ r : Fin (n i), edge 𝔽 (piece π f (idx (.inr ⟨i, r⟩)))) =
      edge 𝔽 (rim i).2.toContinuousMap := by
    intro i
    refine Eq.trans ?_ (full_loop (rim i) (t i) (n i) (h₀ i) (h₁ i))
    exact Finset.sum_congr rfl (fun r _ ↦ (hout i r).edge_eq)
  simp only [hb] at hall
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact hall

end Triangulation


section Winding

open BKP.Lattice
variable {S X : Type*} [TopologicalSpace S] {k l : ℕ}

/-- 帽上小圈的参数与对应缝参数可能有相位差，故允许基点移动。 -/
def freely (a b : RingLoop S) : Prop :=
  ∃ H : C(I × I, S), (∀ t, H (0, t) = a.2 t) ∧ (∀ t, H (1, t) = b.2 t) ∧
    ∀ t, H (t, 0) = H (t, 1)

def opposite (a : RingLoop S) : RingLoop S := ⟨a.1, a.2.symm⟩

def double (a : RingLoop S) : RingLoop S := ⟨a.1, a.2.trans a.2⟩

def winds (a b : RingLoop S) : Prop := freely a b ∨ freely a (opposite b)

def cls (a : RingLoop S) : H1 𝔽 S := loopClass 𝔽 a.2

theorem freely.eq {a b : RingLoop S} (h : freely a b) : cls a = cls b := by
  obtain ⟨H, h₀, h₁, he⟩ := h
  exact free_homotopy 𝔽 H h₀ h₁ he

theorem opposite_eq (a : RingLoop S) : cls (opposite a) = cls a := by
  apply Subtype.ext
  exact (BKP.Singular.reverse 𝔽 a.2).trans (neg_self _)

theorem double_eq (a : RingLoop S) : cls (double a) = 0 := by
  apply Subtype.ext
  exact (BKP.Singular.join 𝔽 a.2 a.2).trans (twice_zero _)

theorem winds.eq {a b : RingLoop S} (h : winds a b) : cls a = cls b :=
  h.elim freely.eq (fun h ↦ h.eq.trans (opposite_eq _))

/-- 两侧缝的两个极点圈均投影为单次绕缝。单侧缝投影为双绕。
这三类局部几何条件均只涉及一个小圈。 -/
structure PoleImages (α : Fin k → RingLoop S) (ζ : Fin l → RingLoop S) where
  plus : Fin k → RingLoop S
  minus : Fin k → RingLoop S
  one : Fin l → RingLoop S
  hplus : ∀ j, winds (plus j) (α j)
  hminus : ∀ j, winds (minus j) (α j)
  hone : ∀ j, winds (one j) (double (ζ j))

abbrev Hit (U : Set X) (f : Fin k → X) := {j : Fin k // f j ∈ U}

theorem sum_hit (U : Set X) (f : Fin k → X) (a α : Fin k → RingLoop S)
    (ha : ∀ j, winds (a j) (α j)) :
    (∑ j : Hit U f, cls (a j)) =
      ∑ j, ((bit U (f j) : ℤ) : 𝔽) • cls (α j) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ f j ∈ U)
    (fun j ↦ ((bit U (f j) : ℤ) : 𝔽) • cls (α j))]
  have hn : (∑ j : {j : Fin k // f j ∉ U}, ((bit U (f j) : ℤ) : 𝔽) • cls (α j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [bit, j.property]
  rw [hn, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [bit, j.property, (ha j).eq]

end Winding


section Punctures

open BKP.Lattice

variable {S X Y ι : Type*} [TopologicalSpace S] [TopologicalSpace Y] {k l : ℕ}
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  (D : PoleImages α ζ) (U : Set X) (u v : Fin k → X) (w : Fin l → X)
  (outer : ι → RingLoop S)

/-- 穿孔后的全部边界，依次列投影域边界、正极孔、负极孔、单侧帽孔。 -/
def PoleImages.rims :
    ι ⊕ Hit U u ⊕ Hit U v ⊕ Hit U w → RingLoop S :=
  Sum.elim outer (Sum.elim (fun j ↦ D.plus j)
    (Sum.elim (fun j ↦ D.minus j) (fun j ↦ D.one j)))

variable [Fintype ι]

/-- 穿孔曲面的有限三角片给出整圈关系。成对极点恰好贡献一次异或。
单侧帽的孔圈在每个开域中都单独消失。 -/
theorem projected_domain {π : C(Y, S)} (hf : Filled π (D.rims U u v w outer)) :
    (∑ i, cls (outer i)) = ∑ j, seamCode U u v j • cls (α j) := by
  have h := Filled.boundary_zero π _ hf
  change (∑ i, cls (D.rims U u v w outer i)) = 0 at h
  simp only [Fintype.sum_sum_type, PoleImages.rims, Sum.elim_inl, Sum.elim_inr] at h
  have hz : (∑ j : Hit U w, cls (D.one j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ (D.hone j).eq.trans (double_eq _)
  rw [hz, add_zero, sum_hit U u D.plus α D.hplus, sum_hit U v D.minus α D.hminus,
    ← Finset.sum_add_distrib] at h
  have hs := (eq_neg_of_add_eq_zero_left h).trans (neg_self _)
  refine hs.trans <| Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seamCode, Int.cast_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_smul]

end Punctures

section Domains

open MeasureTheory

variable {S X Y : Type*} [MetricSpace S] [TopologicalSpace Y]
  [MeasurableSpace X] [MetricSpace X]
  {m k l : ℕ} {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) (p n : Fin k → Fin m)
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  (D : PoleImages α ζ) (w : Fin l → X)

/-- 每条树边可有不同数目的边界分量。`π` 可取避极点区域上的投影。
所给的剖分无须统一于不同树边，也无须开域或穿孔曲面连通。 -/
structure Projected (π : C(Y, S)) where
  count : Branch Z.a T.J → ℕ
  loops : ∀ e, Fin (count e) → RingLoop S
  filling : ∀ e, Filled π
    (D.rims (Z.domain (depth e) (below e)) (T.p ∘ p) (T.p ∘ n) w (loops e))

variable {Z p n D w} {π : C(Y, S)} (A : Projected Z p n D w π)

/-- 真实投影边界的总类。弦按定义取原始缝。 -/
def Projected.whole : Edge Z.a T.J k → H1 𝔽 S
  | .inl e => ∑ i, cls (A.loops e i)
  | .inr j => cls (α j)

theorem Projected.eq_shell (e : Edge Z.a T.J k) :
    A.whole e = shell Z p n (cls ∘ α) e := by
  cases e with
  | inl e => exact projected_domain D _ _ _ _ _ (A.filling e)
  | inr j => rfl

theorem Projected.eq_row (e : Edge Z.a T.J k) :
    A.whole e = ∑ j, dualRow p n e j • cls (α j) :=
  (A.eq_shell e).trans (shell_eq Z p n (cls ∘ α) e)

end Domains


section Pairing

open MeasureTheory

variable {S X Y C V : Type*} [MetricSpace S] [TopologicalSpace Y] [MetricSpace V]
    [MeasurableSpace X] [MetricSpace X]
  {k l b : ℕ} {ν : Measure X} {T : Terminals X (2 * k)} {W : ℝ} {F : Finset X}
  {Z : Construction T ν W F} {p n : Fin k → Fin (2 * k)}
  {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  {D : PoleImages α ζ} {w : Fin l → X} {π : C(Y, S)} {safe : Set S}
  {L : Fin k → ℝ} (A : Projected Z p n D w π) (B : Caps T C V) (P : Output Z p n L)

/-- 同一棵树、穿孔三角片和消元图的实际配对结论。每个边界分量
分别投影。只取其同调和作交数，不要求连接弧与每个分量横截。 -/
theorem Projected.pairing (ω : H1 𝔽 S →ₗ[𝔽] H1 𝔽 S →ₗ[𝔽] 𝔽)
    (hi : Intrinsic X) (hd : B.DenseContacts) (hY : Intrinsic V)
    (hzero : ∀ u : S, ∀ q : Path u u, Set.range q ⊆ safe →
      ∀ j, ω (loopClass 𝔽 q) (cls (α j)) = 0)
    (hpush : ∀ η : ℝ, 0 < η → ∃ N : B.Nudge p n safe η,
      Caps.LocalReads N (readSeams ω (cls ∘ α)) (fun _ ↦ 1))
    (hp : ∀ j, B.circ (B.code (p j)) = L j)
    (hn : ∀ j, B.circ (B.code (n j)) = L j)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < L i) (hs : ∀ i, L i ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Γ : Fin k → RingLoop S,
      (∀ i, (Γ i).2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z L) (P.cycle i) + ε)) ∧
      (∀ i e, ω (cls (Γ i)) (A.whole e) = if P.cycle i e = 0 then 0 else 1) ∧
      ∀ d : Fin k → ℝ, (∀ i, d i ≤ edgeCost Z L (P.mark i)) →
        ∑ i, d i * (Γ i).2.length.toReal ≤ 128 * (b : ℝ) * BKP.L b ^ 2 := by
  obtain ⟨Γ, hlen, hinc, hcost⟩ := pairing_from_caps B P ω (cls ∘ α) hi hd hY hzero
    hpush hp hn hb hr hw hw' hl hs he
  exact ⟨Γ, hlen, fun i e ↦ by rw [A.eq_shell]; exact hinc i e, hcost⟩

end Pairing

end BKP.Tree.Paired.Boundary
