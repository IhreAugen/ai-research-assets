module

public import BKP.TreeCaps

/-!
# 避缝区域的闭路与局部交数

相对链忘掉所有避缝路径。证明此映射在绝对一维同调上的核正是
避缝闭路的张成。每个道路分支分别选基点即可，避缝集无须连通。
因此局部交数只需在普通闭路上验证。再把局部事实直接用于前面的
穿缝短弧和配对矩阵。
-/

@[expose] public noncomputable section

open BKP.Singular BKP.Graph
open scoped Classical ENNReal

namespace BKP.Tree.Paired

section Kernel

variable {S : Type*} [TopologicalSpace S] (U : Set S)

/-- 同一条避缝路径的两端取相同基点。 -/
def center (x : S) : S :=
  if h : (pathComponentIn U x).Nonempty then Classical.choose h else x

theorem center_eq {x y : S} (q : Path x y) (hq : Set.range q ⊆ U) :
    center U x = center U y := by
  have hx := pathComponentIn_nonempty_iff.mpr (hq q.source_mem_range)
  have hy := pathComponentIn_nonempty_iff.mpr (hq q.target_mem_range)
  have h : pathComponentIn U x = pathComponentIn U y :=
    (pathComponentIn_congr (x := y) (y := x) (F := U)
      ⟨q, fun t ↦ hq (Set.mem_range_self t)⟩).symm
  rw [center, center, dite_eq_left hx, dite_eq_left hy]
  congr 1
  rw [h]

theorem center_join {x : S} (hx : x ∈ U) : JoinedIn U (center U x) x := by
  have h := pathComponentIn_nonempty_iff.mpr hx
  rw [center, dite_eq_left h]
  exact JoinedIn.symm (show JoinedIn U x (Classical.choose h) from Classical.choose_spec h)

variable (R : Type*) [CommRing R]

/-- 避缝闭路在绝对一维同调中的张成。 -/
def safeLoops : Submodule R (H1 R S) :=
  Submodule.span R {v | ∃ (x : S) (q : Path x x),
    Set.range q ⊆ U ∧ v = loopClass R q}

/-- 取一链的边界，定义在三角形边界的商模上。 -/
def ends : ChainsMod R S →ₗ[R] (S →₀ R) :=
  (boundaries R S).liftQ (boundary R S) (cycles_contain_boundaries R S)

theorem ends_edge {x y : S} (q : Path x y) :
    ends R (edge R q.toContinuousMap) = Finsupp.single y 1 - Finsupp.single x 1 := by
  change boundary R S (generator R q.toContinuousMap) = _
  simp

theorem ends_cycle (u : H1 R S) : ends R (u : ChainsMod R S) = 0 := by
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp u.property
  rw [← he]
  exact LinearMap.mem_ker.mp hz

/-- 连接基点到边界点。区域外点的取值任意。 -/
def spoke (x : S) : ChainsMod R S :=
  if h : x ∈ U then edge R (center_join U h).somePath.toContinuousMap else 0

/-- 从链中减去边界的连接链。对于闭链没有改动。 -/
def closeEdges : ChainsMod R S →ₗ[R] ChainsMod R S :=
  LinearMap.id - (Finsupp.linearCombination R (spoke U R)).comp (ends R)

theorem close_cycle (u : H1 R S) : closeEdges U R u = (u : ChainsMod R S) := by
  simp [closeEdges, ends_cycle]

theorem close_edge {x y : S} (q : Path x y) :
    closeEdges U R (edge R q.toContinuousMap) =
      edge R q.toContinuousMap - (spoke U R y - spoke U R x) := by
  simp [closeEdges, ends_edge]


theorem close_away :
    away R U ≤ ((safeLoops U R).map (cyclesMod R S).subtype).comap (closeEdges U R) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, y, q, hq, rfl⟩
  have hx := hq q.source_mem_range
  have hy := hq q.target_mem_range
  let a := (center_join U hx).somePath
  let b := (center_join U hy).somePath
  let c : Path y (center U x) := b.symm.cast rfl (center_eq U q hq)
  let p := a.trans (q.trans c)
  have hp : Set.range p ⊆ U := by
    rw [show p = a.trans (q.trans c) from rfl, Path.trans_range, Path.trans_range]
    refine Set.union_subset ?_ (Set.union_subset hq ?_)
    · rintro _ ⟨t, rfl⟩
      exact (center_join U hx).somePath_mem t
    · change Set.range b.symm ⊆ U
      rw [Path.symm_range]
      rintro _ ⟨t, rfl⟩
      exact (center_join U hy).somePath_mem t
  refine Submodule.mem_comap.mpr <| Submodule.mem_map.mpr
    ⟨loopClass R p, Submodule.subset_span ⟨_, p, hp, rfl⟩, ?_⟩
  change edge R p.toContinuousMap = closeEdges U R (edge R q.toContinuousMap)
  have hc : edge R c.toContinuousMap = -edge R b.toContinuousMap := reverse R b
  rw [close_edge, show p = a.trans (q.trans c) from rfl, BKP.Singular.join, BKP.Singular.join,
    hc, spoke, dite_eq_left hy, spoke, dite_eq_left hx]
  change edge R a.toContinuousMap + (edge R q.toContinuousMap + -edge R b.toContinuousMap) =
    edge R q.toContinuousMap - (edge R b.toContinuousMap - edge R a.toContinuousMap)
  abel

/-- 避缝集可以不连通。结论也适用于空集。 -/
theorem kernel_eq_safeLoops :
    LinearMap.ker (forgetAway R U) = safeLoops U R := by
  apply le_antisymm
  · intro u hu
    have h := LinearMap.mem_ker.mp hu
    change (away R U).mkQ (u : ChainsMod R S) = 0 at h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have hc := Submodule.mem_comap.mp (close_away U R h)
    rw [close_cycle] at hc
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hc
    exact (show z = u from Subtype.ext he) ▸ hz
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, q, hq, rfl⟩
    exact LinearMap.mem_ker.mpr (trace_zero R U q hq)

/-- 局部交数只需在完全避缝的闭路上消失。 -/
theorem vanishing {L : Type*} [AddCommGroup L] [Module R L]
    (w : H1 R S →ₗ[R] L)
    (hw : ∀ x : S, ∀ q : Path x x, Set.range q ⊆ U → w (loopClass R q) = 0)
    (u : H1 R S) (hu : forgetAway R U u = 0) : w u = 0 := by
  have hm : safeLoops U R ≤ LinearMap.ker w := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, q, hq, rfl⟩
    exact LinearMap.mem_ker.mpr (hw x q hq)
  exact LinearMap.mem_ker.mp (hm ((kernel_eq_safeLoops U R) ▸
    (LinearMap.mem_ker.mpr hu : u ∈ LinearMap.ker (forgetAway R U))))

end Kernel


section AllEdges

open BKP.Lattice

variable {m k : ℕ} {a : ℕ → Fin m → Fin m} {J : ℕ}
  {p n : Fin k → Fin m} {x : Vec (Edge a J k)}

/-- 守恒律对任一条边给出穿越奇偶性，未限制为最后的标记边。 -/
theorem edge_incidence (hx : Circuit (graph a J p n).space x) (e : Edge a J k) :
    (∑ j, coefficient (ZMod 2) x j * dualRow p n e j) =
      if x e = 0 then 0 else 1 := by
  choose z hz using hx.signs.whole
  have hz₂ : ∀ e, (z e : ZMod 2) = if x e = 0 then 0 else 1 := by
    intro f
    rcases hx.signs f with h | h | h
    · have hh : z f = 0 := Int.cast_injective (α := ℚ) (by rw [hz, h, Int.cast_zero])
      simp [h, hh]
    · have hh : z f = 1 := Int.cast_injective (α := ℚ) (by rw [hz, h, Int.cast_one])
      simp [h, hh]
    · have hh : z f = -1 := Int.cast_injective (α := ℚ) (by rw [hz, h, Int.cast_neg, Int.cast_one])
      simp [h, hh, ZMod.neg_eq_self_mod_two]
  simp only [coefficient_modTwo, ← hz₂]
  rcases mark_code p n e with ⟨j, hj, hcode⟩ | ⟨s, hne, he, hrest, hcode⟩
  · subst e
    simp [hcode, mul_ite]
  · rw [hcode]
    apply tree_cut_incidence _ _ _ chord_injective _ s _ hne he hrest
    apply balance_mod_two
    simp only [hz]
    exact (graph a J p n).balance x hx.mem (fun u ↦ (bit s u : ℚ))

end AllEdges

section Projected

open BKP.Lattice MeasureTheory

variable {m k : ℕ} {X S : Type*} [MeasurableSpace X] [MetricSpace X] [MetricSpace S]
  {ν : Measure X} {T : Terminals X m} {W : ℝ} {F : Finset X}
  (Z : Construction T ν W F) (p n : Fin k → Fin m)
  (α : Fin k → H1 (ZMod 2) S)

/-- 原稿整条投影边界应代表的类，以开集内极点的归属写出。
要把它识别为真实的投影边界，仍需曲面基本链的几何输入。 -/
def shell : Edge Z.a T.J k → H1 (ZMod 2) S
  | .inl e => ∑ j, seamCode (Z.domain (depth e) (below e)) (T.p ∘ p) (T.p ∘ n) j • α j
  | .inr j => α j

theorem shell_eq (e : Edge Z.a T.J k) :
    shell Z p n α e = ∑ j, dualRow p n e j • α j := by
  cases e with
  | inl e => rw [shell, dualRow_domain]
  | inr j => simp [shell, dualRow, ite_smul]

variable {Z p n}
  {l : Fin k → ℝ} {δ : ℝ} {A : Corridors T p n l S δ}
  {x : Vec (Edge Z.a T.J k)}

/-- 在避缝闭路和单缝正常闭路上知道交数，即推出任意一条图边的配对公式。 -/
theorem Realized.incidence (Q : Realized Z A x) (hx : Circuit (graph Z.a T.J p n).space x)
    (w : H1 (ZMod 2) S →ₗ[ZMod 2] H1 (ZMod 2) S →ₗ[ZMod 2] ZMod 2)
    (hzero : ∀ u : S, ∀ q : Path u u, Set.range q ⊆ A.safe →
      ∀ i, w (loopClass (ZMod 2) q) (α i) = 0)
    (hone : ∀ j i, w (loopClass (ZMod 2) (A.single j)) (α i) = if j = i then 1 else 0)
    (e : Edge Z.a T.J k) :
    w (loopClass (ZMod 2) Q.path) (shell Z p n α e) = if x e = 0 then 0 else 1 := by
  let ω : H1 (ZMod 2) S →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearMap.pi (fun i ↦ w.flip (α i))
  have hω := vanishing A.safe (ZMod 2) ω (fun u q h ↦ funext (hzero u q h))
  rw [shell_eq, map_sum, ← edge_incidence hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  exact congrArg (fun z ↦ z * dualRow p n e j)
    ((Q.read (ZMod 2) ω (fun _ ↦ 1) hω hone j).trans (mul_one _))

end Projected


section Pairing

open MeasureTheory

variable {m k b : ℕ} {X Y C S : Type*} [MeasurableSpace X] [MetricSpace X]
  [MetricSpace Y] [MetricSpace S] {ν : Measure X} {T : Terminals X (2 * k)}
  {W : ℝ} {F : Finset X} {Z : Construction T ν W F}
  {p n : Fin k → Fin (2 * k)} {l : Fin k → ℝ} {safe : Set S}
  (B : Caps T C Y) (P : Output Z p n l)

abbrev RingLoop (S : Type*) [TopologicalSpace S] := (x : S) × Path x x

/-- 单弧的局部交数输入。横弧用任意避缝路径闭合后，和原始第 i 条缝的
交数为指定的符号或零。无须在所有图圈或连接后的代表上指定交数。 -/
def Caps.LocalReads {R : Type} [CommRing R] {η : ℝ} {B : Caps T C Y}
    (N : B.Nudge p n safe η) (ω : H1 R S →ₗ[R] (Fin k → R)) (sgn : Fin k → R) : Prop :=
  ∀ j, ∀ q : Path (N.push (B.anchor (n j))) (N.push (B.anchor (p j))),
    Set.range q ⊆ safe → ∀ i,
    ω (loopClass R ((N.cross j).trans q)) i = if j = i then sgn i else 0

/-- 从一份帽数据出发，同时实现有限证书的所有闭路。允许任意指定正误差，
费用上界针对同一组闭路给出。交数是在一维同调上的线性读数。 -/
theorem read_from_caps {R : Type} [CommRing R] (ω : H1 R S →ₗ[R] (Fin k → R))
    (sgn : Fin k → R) (hi : Intrinsic X) (hd : B.DenseContacts) (hY : Intrinsic Y)
    (hzero : ∀ u : S, ∀ q : Path u u, Set.range q ⊆ safe → ω (loopClass R q) = 0)
    (hpush : ∀ η : ℝ, 0 < η → ∃ N : B.Nudge p n safe η, Caps.LocalReads N ω sgn)
    (hp : ∀ j, B.circ (B.code (p j)) = l j)
    (hn : ∀ j, B.circ (B.code (n j)) = l j)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Γ : Fin k → RingLoop S,
      (∀ i, (Γ i).2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z l) (P.cycle i) + ε)) ∧
      (∀ i j, ω (loopClass R (Γ i).2) j = coefficient R (P.cycle i) j * sgn j) ∧
      ∀ D : Fin k → ℝ, (∀ i, D i ≤ edgeCost Z l (P.mark i)) →
        ∑ i, D i * (Γ i).2.length.toReal ≤ 128 * (b : ℝ) * L b ^ 2 := by
  obtain ⟨δ₀, hδ₀, hbudget⟩ := choose_tolerance P hb hl
  let δ := min δ₀ (ε / (2 * (k : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : 2 * (k : ℝ) * δ ≤ ε := by
    have h : δ * (2 * (k : ℝ) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith
  have hpay : 2 * (k : ℝ) * δ * (∑ i, edgeCost Z l (P.mark i)) ≤
      16 * (b : ℝ) * L b ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ edgeCost_nonneg Z hl _)).trans hbudget
  obtain ⟨η, hη, hle, hc⟩ := B.nudge_scale hδ
  obtain ⟨N, hN⟩ := hpush η hη
  let A := B.corridors hi hd hY N hη hle hc hp hn
  obtain ⟨Q, hQ⟩ := realize_paid P A hb hr hw hw' hl hs hpay
  refine ⟨fun i ↦ ⟨(Q i).start, (Q i).path⟩, fun i ↦ ?_, fun i j ↦ ?_, hQ⟩
  · exact (Q i).length.trans (ENNReal.ofReal_le_ofReal (add_le_add_right he' _))
  · refine (Q i).read R ω sgn (vanishing safe R ω hzero) ?_ j
    intro r t
    exact hN r _ (Classical.choose_spec (A.connector (n r) (p r))).1 t


def readSeams {R : Type} [CommRing R] (w : H1 R S →ₗ[R] H1 R S →ₗ[R] R)
    (α : Fin k → H1 R S) : H1 R S →ₗ[R] (Fin k → R) :=
  LinearMap.pi fun j ↦ w.flip (α j)

/-- 模二配对引理。`shell` 是按实际树的开域和原始缝写出的形式类。
使用投影边界的地方还要识别几何面链的边界与这一形式类。 -/
theorem pairing_from_caps
    (w : H1 (ZMod 2) S →ₗ[ZMod 2] H1 (ZMod 2) S →ₗ[ZMod 2] ZMod 2)
    (α : Fin k → H1 (ZMod 2) S)
    (hi : Intrinsic X) (hd : B.DenseContacts) (hY : Intrinsic Y)
    (hzero : ∀ u : S, ∀ q : Path u u, Set.range q ⊆ safe →
      ∀ j, w (loopClass (ZMod 2) q) (α j) = 0)
    (hpush : ∀ η : ℝ, 0 < η →
      ∃ N : B.Nudge p n safe η, Caps.LocalReads N (readSeams w α) (fun _ ↦ 1))
    (hp : ∀ j, B.circ (B.code (p j)) = l j)
    (hn : ∀ j, B.circ (B.code (n j)) = l j)
    (hb : 0 < b) (hr : 2 * k ≤ b) (hw : 0 ≤ W) (hw' : W ≤ 21 / 10 * (b : ℝ))
    (hl : ∀ i, 0 < l i) (hs : ∀ i, l i ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ Γ : Fin k → RingLoop S,
      (∀ i, (Γ i).2.length ≤ ENNReal.ofReal (Graph.length (edgeLen Z l) (P.cycle i) + ε)) ∧
      (∀ i e, w (loopClass (ZMod 2) (Γ i).2) (shell Z p n α e) =
        if P.cycle i e = 0 then 0 else 1) ∧
      ∀ D : Fin k → ℝ, (∀ i, D i ≤ edgeCost Z l (P.mark i)) →
        ∑ i, D i * (Γ i).2.length.toReal ≤ 128 * (b : ℝ) * L b ^ 2 := by
  obtain ⟨Γ, hlen, hread, hcost⟩ :=
    read_from_caps B P (readSeams w α) (fun _ ↦ 1) hi hd hY
      (fun u q h ↦ funext (hzero u q h)) hpush hp hn hb hr hw hw' hl hs he
  refine ⟨Γ, hlen, fun i e ↦ ?_, hcost⟩
  rw [shell_eq, map_sum, ← edge_incidence (P.circuit i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  exact congrArg (fun z ↦ z * dualRow p n e j) ((hread i j).trans (mul_one _))

end Pairing

end BKP.Tree.Paired
