module

public import BKP.Intersection

/-!
# 平面局部坐标、交一次与单侧圈

在曲线的平直化坐标中构造侧标记。各图的纵坐标允许换号，
不要求闭曲线存在全局横向定向。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology

variable {X ι : Type*} [TopologicalSpace X]

/-- 每个曲线上点附近存在一张把曲线化为横轴的平面图。不同图之间
无需选定一贯的“正侧”，可用于 Möbius 带的中心圈。 -/
def LocallyFlat (C : Set X) : Prop :=
  ∀ x ∈ C, ∃ e : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ C ↔ (e y).2 = 0

namespace LocallyFlat

/-- 纵坐标给出的局部侧标记。轴上的取值任意，实际只在轴外使用。 -/
def mark (z : ℝ × ℝ) : F₂ := if 0 < z.2 then 1 else 0

theorem half_ball {z : ℝ × ℝ} (hz : z.2 = 0) {r : ℝ} (hr : 0 < r) (a : F₂) :
    IsConnected {w | w ∈ Metric.ball z r ∧ w.2 ≠ 0 ∧ mark w = a} := by
  have hlin : IsLinearMap ℝ (Prod.snd : ℝ × ℝ → ℝ) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hm (s : ℝ) (hs : |s| < r) : (z.1,s) ∈ Metric.ball z r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa using hr) (by simpa [Real.dist_eq,hz] using hs)
  rcases (show ∀ u : F₂, u = 0 ∨ u = 1 by decide) a with rfl | rfl
  · have he : {w | w ∈ Metric.ball z r ∧ w.2 ≠ 0 ∧ mark w = 0} =
        Metric.ball z r ∩ {w | w.2 < 0} := by
      ext w
      rcases lt_trichotomy w.2 0 with h|h|h
      · simp [mark, h, h.ne, h.le]
      · simp [mark,h]
      · simp [mark,h,h.not_gt]
    rw [he]
    refine ⟨⟨(z.1,-r/2), hm _ (abs_lt.mpr ⟨by linarith, by linarith⟩), ?_⟩,
      ((convex_ball z r).inter (convex_halfSpace_lt hlin 0)).isPreconnected⟩
    exact show -r/2 < 0 by linarith
  · have he : {w | w ∈ Metric.ball z r ∧ w.2 ≠ 0 ∧ mark w = 1} =
        Metric.ball z r ∩ {w | 0 < w.2} := by
      ext w
      by_cases h : 0 < w.2
      · simp [mark,h,h.ne']
      · simp [mark,h]
    rw [he]
    refine ⟨⟨(z.1,r/2), hm _ (abs_lt.mpr ⟨by linarith, by linarith⟩), ?_⟩,
      ((convex_ball z r).inter (convex_halfSpace_gt hlin 0)).isPreconnected⟩
    exact show 0 < r/2 by linarith

variable {C : Set X}

/-- 将平面半球搬回曲面。邻域 V 可以任意缩小。 -/
theorem chart_split (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (haxis : ∀ y ∈ e.source, y ∈ C ↔ (e y).2 = 0) (x : X)
    (hi : x ∈ e.source) (hx : x ∈ C) (W : Set X) (hw : W ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ W ∧
      ∀ a : F₂, IsConnected {y | y ∈ V ∧ y ∉ C ∧ mark (e y) = a} := by
  have ht := e.map_source hi
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds ht) (e.image_mem_nhds hi (inter_mem hw (e.open_source.mem_nhds hi))))
  let B := Metric.ball (e x) r
  refine ⟨e.symm '' B, ?_, ?_, ?_⟩
  · simpa only [e.left_inv hi] using e.symm.image_mem_nhds ht (Metric.ball_mem_nhds _ hr)
  · rintro _ ⟨w, hw', rfl⟩
    obtain ⟨y, ⟨hy,hy'⟩, rfl⟩ := (hsub hw').2
    rwa [e.left_inv hy']
  intro a
  have he : {y | y ∈ e.symm '' B ∧ y ∉ C ∧ mark (e y) = a} =
      e.symm '' {w | w ∈ B ∧ w.2 ≠ 0 ∧ mark w = a} := by
    ext y
    constructor
    · rintro ⟨⟨w,hw',rfl⟩,hn,ha⟩
      have h := (hsub hw').1
      rw [haxis _ (e.map_target h), e.right_inv h] at hn
      rw [e.right_inv h] at ha
      exact ⟨w,⟨hw',hn,ha⟩,rfl⟩
    · rintro ⟨w,⟨hw',hn,ha⟩,rfl⟩
      have h := (hsub hw').1
      refine ⟨⟨w,hw',rfl⟩, ?_, ?_⟩
      · rwa [haxis _ (e.map_target h), e.right_inv h]
      · rwa [e.right_inv h]
  rw [he]
  exact (half_ball ((haxis _ hi).mp hx) hr a).image _
    (e.symm.continuousOn.mono (fun _ h => (hsub h.1).1))

theorem chart_off (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (haxis : ∀ y ∈ e.source, y ∈ C ↔ (e y).2 = 0) (x : X)
    (hi : x ∈ e.source) (hx : x ∉ C) :
    ∀ᶠ y in 𝓝 x, y ∉ C ∧ mark (e y) = mark (e x) := by
  have hn := mt (haxis _ hi).mpr hx
  have h := (e.continuousAt hi).snd.tendsto
  rcases lt_or_gt_of_ne hn with hn | hn
  · filter_upwards [e.open_source.mem_nhds hi, h (Iio_mem_nhds hn)] with y hy hy'
    have hlt : (e y).2 < 0 := hy'
    exact ⟨mt (haxis _ hy).mp hlt.ne, by simp [mark,hlt.not_gt,hn.not_gt]⟩
  · filter_upwards [e.open_source.mem_nhds hi, h (Ioi_mem_nhds hn)] with y hy hy'
    have hlt : 0 < (e y).2 := hy'
    exact ⟨mt (haxis _ hy).mp hlt.ne', by simp [mark,hlt,hn]⟩

/-- 每个轴上点选一张平直图。 -/
def chart (F : LocallyFlat C) (x : C) : OpenPartialHomeomorph X (ℝ × ℝ) :=
  Classical.choose (F x x.property)

theorem chart_mem (F : LocallyFlat C) (x : C) : x.val ∈ (F.chart x).source :=
  (Classical.choose_spec (F x x.property)).1

theorem axis (F : LocallyFlat C) (x : C) :
    ∀ y ∈ (F.chart x).source, y ∈ C ↔ (F.chart x y).2 = 0 :=
  (Classical.choose_spec (F x x.property)).2

/-- 在圈外加一张仅有常标记的图。整个构造未用全局横向定向。 -/
def sides (F : LocallyFlat C) (hC : IsClosed C) : Sides C (Option C) where
  U := fun i => match i with
    | none => Cᶜ
    | some x => (F.chart x).source
  isOpen := by
    rintro (_|x)
    · exact hC.isOpen_compl
    · exact (F.chart x).open_source
  cover := by
    intro x
    by_cases hx : x ∈ C
    · exact ⟨some ⟨x,hx⟩, F.chart_mem ⟨x,hx⟩⟩
    exact ⟨none,hx⟩
  side := fun i y => match i with
    | none => 0
    | some x => mark (F.chart x y)
  off := by
    rintro (_|z) x hi hx
    · filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      exact ⟨hy,rfl⟩
    exact chart_off _ (F.axis z) _ hi hx
  split := by
    rintro (_|z) x hi hx
    · exact (hi hx).elim
    exact chart_split _ (F.axis z) _ hi hx

/-- 在曲面上的应用。所需的唯一局部几何资料是基圈的平直化。 -/
theorem evenHits {Y : Type*} [MetricSpace Y] {γ : ClosedGeodesic Y}
    {f : Y → ℝ} {t : ℝ} (F : LocallyFlat (Set.range γ.path)) (D : Ball.LevelCurves f t)
    (hh : ∀ s u, dist (γ.path s) (γ.path u) = γ.len * circleGap s u)
    (hf : Continuous f) (hr : Ball.RegularOn (Ball.trace γ f) t (Icc 0 2)) : D.EvenHits γ :=
  (F.sides (isCompact_range γ.path.continuous).isClosed).evenHits_of_halves D hh hf hr

end LocallyFlat


/-! ## 方形边界与沿圈推离 -/

namespace Potential

variable {R : Type*} [CommRing R] (A : Potential X ι R)

/-- 将单位方形沿对角线分成两个奇异三角形。此处不需要端点固定同伦。 -/
theorem square (H : C(I × I, X)) :
    A.integral ⟨fun t => H (0,t), by fun_prop⟩ +
      A.integral ⟨fun s => H (s,1), by fun_prop⟩ =
    A.integral ⟨fun s => H (s,0), by fun_prop⟩ +
      A.integral ⟨fun t => H (1,t), by fun_prop⟩ := by
  let a : C(Triangle,X) := ⟨fun z => H z.val, by fun_prop⟩
  let b : C(Triangle,X) := ⟨fun z => H z.val.swap, by fun_prop⟩
  exact (A.triangle a).trans (A.triangle b).symm

end Potential

namespace Sides

variable {C : Set X} (S : Sides C ι)

/-- 在曲线外一段任意开路的交数增量也是零。 -/
theorem integral_off (p : C(I,X)) (h : ∀ s, p s ∉ C) : S.potential.integral p = 0 := by
  have hl (s : I) : ∀ᶠ t in 𝓝 s, S.potential.primitive p t = S.potential.primitive p s := by
    obtain ⟨i,hi⟩ := S.cover (p s)
    filter_upwards [S.potential.primitive_fits p s i hi,
      p.continuous.continuousAt.eventually ((S.isOpen i).mem_nhds hi),
      p.continuous.continuousAt.eventually (S.off i _ hi (h s))] with t ht hti he
    have hh : S.potential.value i (p t) = S.potential.value i (p s) :=
      (S.value_off i _ hti he.1).trans (he.2.trans (S.value_off i _ hi (h s)).symm)
    rw [hh, sub_self, sub_eq_zero] at ht
    exact ht
  exact sub_eq_zero.mpr (constant_of_local _ hl 1 0)

variable {x : X} (p : Path x x)

/-- 沿闭路连续推离一条带子。底边是原闭路，顶边全在曲线外，两端
都在同一个小图中。原闭路的交数恰是两端推离点的侧标记之差。 -/
theorem strip (H : C(I × I,X)) (hbase : ∀ s, H (s,0) = p s)
    (hoff : ∀ s, H (s,1) ∉ C) (i : ι)
    (hl : ∀ t, H (0,t) ∈ S.U i) (hr : ∀ t, H (1,t) ∈ S.U i) :
    S.parity (loopClass F₂ p) = S.side i (H (0,1)) - S.side i (H (1,1)) := by
  let a : C(I,X) := ⟨fun t => H (0,t), by fun_prop⟩
  let b : C(I,X) := ⟨fun t => H (1,t), by fun_prop⟩
  let q : C(I,X) := ⟨fun s => H (s,1), by fun_prop⟩
  let r : C(I,X) := ⟨fun s => H (s,0), by fun_prop⟩
  have hq := S.integral_off q hoff
  have he : r = p.toContinuousMap := ContinuousMap.ext hbase
  have hab := S.potential.square H
  change S.potential.integral a + S.potential.integral q =
    S.potential.integral r + S.potential.integral b at hab
  rw [hq, add_zero, he] at hab
  have ha : S.potential.integral a =
      S.side i (H (0,1)) - S.potential.value i x := by
    rw [Potential.integral, S.potential.inc_chart a isPreconnected_univ
      (i := i) (fun u _ => hl u) (mem_univ _) (mem_univ _)]
    have ha : a 0 = x := (hbase 0).trans p.source
    rw [ha]
    exact congrArg (fun y => y - S.potential.value i x)
      (S.value_off i (a 1) (hl 1) (hoff 0))
  have hb : S.potential.integral b =
      S.side i (H (1,1)) - S.potential.value i x := by
    rw [Potential.integral, S.potential.inc_chart b isPreconnected_univ
      (i := i) (fun u _ => hr u) (mem_univ _) (mem_univ _)]
    have hb : b 0 = x := (hbase 1).trans p.target
    rw [hb]
    exact congrArg (fun y => y - S.potential.value i x)
      (S.value_off i (b 1) (hr 1) (hoff 1))
  rw [ha,hb] at hab
  rw [parity, Potential.eval_loop]
  linear_combination -hab


/-- 连续推离带子任意窄的版本。局部图只需包含底边端点。
结论在所有充分小的正参数上同时成立。 -/
theorem thin_strip (H : C(I × I,X)) (hbase : ∀ s, H (s,0) = p s)
    (hoff : ∀ s t, 0 < t → H (s,t) ∉ C) {i : ι} (hi : x ∈ S.U i) :
    ∀ᶠ t in 𝓝[>] (0:I),
      S.parity (loopClass F₂ p) = S.side i (H (0,t)) - S.side i (H (1,t)) := by
  have hs : {t : I | H (0,t) ∈ S.U i ∧ H (1,t) ∈ S.U i} ∈ 𝓝 (0:I) := by
    have hl : Continuous (fun t => H ((0:I),t)) := by fun_prop
    have hr : Continuous (fun t => H ((1:I),t)) := by fun_prop
    have ha : {t : I | H (0,t) ∈ S.U i} ∈ 𝓝 (0:I) :=
      (hl.continuousAt (x := (0:I))) ((S.isOpen i).mem_nhds (by simpa [hbase] using hi))
    have hb : {t : I | H (1,t) ∈ S.U i} ∈ 𝓝 (0:I) :=
      (hr.continuousAt (x := (0:I))) ((S.isOpen i).mem_nhds (by simpa [hbase] using hi))
    exact inter_mem ha hb
  obtain ⟨l,r,h0,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with t ht ht'
  have he (u : I) : min u t ∈ Icc l r :=
    ⟨h0.1.trans (show (0:I) ≤ min u t from bot_le), (min_le_right _ _).trans ht.2⟩
  let G : C(I × I,X) := ⟨fun z => H (z.1, min z.2 t), by fun_prop⟩
  have hb (s : I) : G (s,0) = p s := by
    change H (s, min 0 t) = p s
    rw [min_eq_left (show (0:I) ≤ t from bot_le), hbase]
  have h1 (s : I) : G (s,1) = H (s,t) := by
    change H (s, min 1 t) = H (s,t)
    rw [min_eq_right (show t ≤ (1:I) from le_top)]
  rw [← h1, ← h1]
  exact S.strip p G hb (fun s => h1 s ▸ hoff s t ht') i
    (fun u => (hsub (he u)).1) (fun u => (hsub (he u)).2)

/-- 单侧带子绕一圈后在同一局部图里换边，故模二自交数为一。 -/
theorem one_sided (H : C(I × I,X)) (hbase : ∀ s, H (s,0) = p s)
    (hoff : ∀ s t, 0 < t → H (s,t) ∉ C) {i : ι} (hi : x ∈ S.U i)
    (hflip : ∀ᶠ t in 𝓝[>] (0:I), S.side i (H (0,t)) ≠ S.side i (H (1,t))) :
    S.parity (loopClass F₂ p) = 1 := by
  have : NeBot (𝓝[>] (0:I)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  obtain ⟨t,he,ht⟩ := ((S.thin_strip p H hbase hoff hi).and hflip).exists
  exact he.trans ((show ∀ a b : F₂, a ≠ b → a - b = 1 by decide) _ _ ht)

/-- 双侧情形只需一次闭路推离。左右两端的路径相同，不需要局部图覆盖整带。 -/
theorem two_sided (H : C(I × I,X)) (hbase : ∀ s, H (s,0) = p s)
    (hoff : ∀ s, H (s,1) ∉ C) (hclose : ∀ t, H (0,t) = H (1,t)) :
    S.parity (loopClass F₂ p) = 0 := by
  let u : C(I,X) := ⟨fun t => H (0,t), by fun_prop⟩
  let v : C(I,X) := ⟨fun t => H (1,t), by fun_prop⟩
  let q : C(I,X) := ⟨fun s => H (s,1), by fun_prop⟩
  let r : C(I,X) := ⟨fun s => H (s,0), by fun_prop⟩
  have he : r = p.toContinuousMap := ContinuousMap.ext hbase
  have huv : u = v := ContinuousMap.ext hclose
  have h := S.potential.square H
  change S.potential.integral u + S.potential.integral q =
    S.potential.integral r + S.potential.integral v at h
  rw [S.integral_off q hoff, he, huv, add_comm] at h
  rw [parity, Potential.eval_loop]
  exact (add_right_cancel h).symm


/-! ## 由局部横截得到几何交点数 -/

/-- 闭集上的每个参数交点均横截，就无须事先假设交点有限。 -/
theorem finite_hits (hC : IsClosed C) (hc : ∀ j, j < 1 → p j ∈ C → S.Crosses p j) :
    (p ⁻¹' C).Finite := by
  apply (hC.preimage p.continuous).isCompact.finite
  rw [isDiscrete_iff_nhdsNE]
  intro u hu
  have hcu : p (cyclic u) ∈ C := by rw [eval_cyclic]; exact hu
  obtain ⟨_, _, _, hl, hr⟩ := hc _ (cyclic_lt u) hcu
  have hleft : ∀ᶠ v in 𝓝 u, v < u → p v ∉ C := by
    by_cases h0 : u = 0
    · exact Eventually.of_forall fun _ hv => (hv.not_ge (h0 ▸ bot_le)).elim
    have he : incoming (cyclic u) = u := by
      by_cases h1 : u = 1
      · simp [cyclic,incoming,h1]
      · simp [cyclic,incoming,h1,h0]
    rw [he] at hl
    exact hl.mono fun _ h hv => (h hv).1
  have hright : ∀ᶠ v in 𝓝 u, u < v → p v ∉ C := by
    by_cases h1 : u = 1
    · exact Eventually.of_forall fun _ hv => (hv.not_ge (h1 ▸ le_top)).elim
    rw [show cyclic u = u by simp [cyclic,h1]] at hr
    exact hr.mono fun _ h hv => (h hv).1
  rw [inf_principal_eq_bot]
  filter_upwards [hleft.filter_mono nhdsWithin_le_nhds,
    hright.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv' hne
  exact (lt_or_gt_of_ne (show v ≠ u from hne)).elim hv hv'

/-- 单射闭路的泛函值等于几何交集的点数模二。 -/
theorem parity_image (hC : IsClosed C) (hp : Set.InjOn p (Iio 1))
    (hc : ∀ j, j < 1 → p j ∈ C → S.Crosses p j) :
    S.parity (loopClass F₂ p) = (C ∩ Set.range p).ncard := by
  let T := ((S.finite_hits p hC hc).inter_of_left (Iio 1)).toFinset
  have hT (j : I) : j ∈ T ↔ j < 1 ∧ p j ∈ C := by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iio, and_comm]
  have hset : C ∩ Set.range p = p '' (↑T : Set I) := by
    ext y
    constructor
    · rintro ⟨hy,j,rfl⟩
      exact ⟨cyclic j,(hT _).mpr ⟨cyclic_lt _, by rwa [eval_cyclic]⟩,eval_cyclic _ _⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨((hT j).mp hj).2, j, rfl⟩
  have hI : Set.InjOn p (↑T : Set I) := hp.mono (fun j hj => ((hT j).mp hj).1)
  rw [S.parity_count p T hT (fun j hj => hc _ ((hT j).mp hj).1 ((hT j).mp hj).2),
    hset,hI.ncard_image,ncard_coe_finset]

/-- 单个横截几何交点给出的非零配对，允许它位于参数接缝。 -/
theorem once (hC : IsClosed C) (hp : Set.InjOn p (Iio 1))
    (hc : ∀ j, j < 1 → p j ∈ C → S.Crosses p j) {y : X}
    (hy : C ∩ Set.range p = {y}) : S.parity (loopClass F₂ p) = 1 := by
  simp [S.parity_image p hC hp hc,hy]

theorem nonzero_of_once (hC : IsClosed C) (hp : Set.InjOn p (Iio 1))
    (hc : ∀ j, j < 1 → p j ∈ C → S.Crosses p j) {y : X}
    (hy : C ∩ Set.range p = {y}) : loopClass F₂ p ≠ 0 := by
  intro hn
  have h := S.once p hC hp hc hy
  rw [hn,map_zero] at h
  exact zero_ne_one h

end Sides

end BKP.Intersection
