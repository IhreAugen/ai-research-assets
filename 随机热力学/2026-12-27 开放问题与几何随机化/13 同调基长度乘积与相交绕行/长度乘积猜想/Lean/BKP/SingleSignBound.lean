module

public import BKP.SignedEdgeJump

/-!
# 单个接触点的有向交数至多为一

只用交点的唯一性，不先假定横截方向。管带内局部势只有零和一个单位值，
带外区段的贡献消失。若交点恰在参数接缝处，首尾两段的公共端点贡献也抵消。
这说明交数只能为零或正负一。
-/

@[expose] public noncomputable section

namespace BKP.SingleSign

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)


variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  (B : Ribbon M) {x : M}

private theorem step_diff (m : ℤ) (a b : M) :
    B.step 0 m a - B.step 0 m b = 0 ∨ B.step 0 m a - B.step 0 m b = m ∨
    B.step 0 m a - B.step 0 m b = -m := by
  unfold Ribbon.step
  split <;> split <;> simp

/-- 只有首尾公共端点碰到中心圈时，取首、尾两个小区间。中间整段都在补集内，
而两小段共同端点的局部势相减后消失。 -/
theorem at_join (p : Path x x) (hx : p 0 ∈ range (B.loop B.center_lt))
    (hoff : ∀ t ∈ Ioo (0:I) 1, p t ∉ range (B.loop B.center_lt)) (m : ℤ) :
    let T := B.potential B.center_lt m
    T.integral p.toContinuousMap = 0 ∨ T.integral p.toContinuousMap = m ∨
      T.integral p.toContinuousMap = -m := by
  let T := B.potential B.center_lt m
  let q := p.toContinuousMap
  have hz : p 0 ∈ B.zone := ((B.loop_range B.center_lt).subset hx).1
  have ho : p 1 ∈ B.zone := by rwa [p.target,← p.source]
  obtain ⟨u,hu,hs⟩ := exists_Ico_subset_of_mem_nhds
    (p.continuous.continuousAt.preimage_mem_nhds (B.opened.mem_nhds hz)) ⟨1,zero_lt_one⟩
  obtain ⟨v,hv,ht⟩ := exists_Ioc_subset_of_mem_nhds
    (p.continuous.continuousAt.preimage_mem_nhds (B.opened.mem_nhds ho)) ⟨0,zero_lt_one⟩
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  obtain ⟨b,hb,hb'⟩ := exists_between hv
  have h₀ : T.inc q 0 a = B.step 0 m (p a) - B.step 0 m (p 0) :=
    T.inc_chart q isPreconnected_Ico (i := true) (s := Ico 0 u) (fun _ h => hs h)
      ⟨le_rfl,hu⟩ ⟨ha.le,ha'⟩
  have h₁ : T.inc q b 1 = B.step 0 m (p 1) - B.step 0 m (p b) :=
    T.inc_chart q isPreconnected_Ioc (i := true) (s := Ioc v 1) (fun _ h => ht h)
      ⟨hb,hb'.le⟩ ⟨hv,le_rfl⟩
  have hm : T.inc q a b = 0 := by
    rw [T.inc_chart q isPreconnected_Ioo (i := false) (s := Ioo 0 1) (fun t h => hoff t h)
      ⟨ha,ha'.trans_le le_top⟩ ⟨lt_of_le_of_lt bot_le hb,hb'⟩]
    exact sub_self (0:ℤ)
  have he : T.integral q = B.step 0 m (p a) - B.step 0 m (p b) := by
    rw [Potential.integral,← T.inc_add q 0 a 1,← T.inc_add q a b 1,h₀,h₁,hm,
      p.target,p.source]
    abel
  dsimp only
  rw [he]
  exact step_diff B _ _ _

/-- 交点位于路径内部时，截出含该交点的带内小区间。两端区段贡献均为零。 -/
theorem inside {y : M} (p : Path x y) {s : I} (hs : s ∈ Ioo (0:I) 1)
    (hx : p s ∈ range (B.loop B.center_lt))
    (h₀ : ∀ t, p t ∈ range (B.loop B.center_lt) → t = s) (m : ℤ) :
    let T := B.potential B.center_lt m
    T.integral p.toContinuousMap = 0 ∨ T.integral p.toContinuousMap = m ∨
      T.integral p.toContinuousMap = -m := by
  let T := B.potential B.center_lt m
  let q := p.toContinuousMap
  have hz : p s ∈ B.zone := ((B.loop_range B.center_lt).subset hx).1
  obtain ⟨u,v,⟨hu,hv⟩,hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,hs.1⟩ ⟨1,hs.2⟩).mp
    (p.continuous.continuousAt.preimage_mem_nhds (B.opened.mem_nhds hz))
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  obtain ⟨b,hb,hb'⟩ := exists_between hv
  have h₀' : T.inc q 0 a = 0 := by
    rw [T.inc_chart q isPreconnected_Iio (i := false) (s := Iio s)
      (fun t ht h => (show t < s from ht).ne (h₀ t h)) hs.1 ha']
    exact sub_self (0:ℤ)
  have h₁ : T.inc q b 1 = 0 := by
    rw [T.inc_chart q isPreconnected_Ioi (i := false) (s := Ioi s)
      (fun t ht h => (show s < t from ht).ne' (h₀ t h)) hb hs.2]
    exact sub_self (0:ℤ)
  have he : T.integral q = B.step 0 m (p b) - B.step 0 m (p a) := by
    rw [Potential.integral,← T.inc_add q 0 a 1,← T.inc_add q a b 1,h₀',h₁,zero_add,add_zero]
    exact T.inc_chart q isPreconnected_Ioo (i := true) (s := Ioo u v)
      (fun _ h => hsub h) ⟨ha,ha'.trans hv⟩ ⟨hu.trans hb,hb'⟩
  dsimp only
  rw [he]
  exact step_diff B _ _ _

/-- 简单闭路与中心圈的公共像为单点时，该点至多贡献一个单位。
唯一性用半开参数区间表示，防止首尾重数。 -/
theorem single (p : Path x x) (hp : InjOn p (Ico (0:I) 1)) {z : M}
    (hx : range (B.loop B.center_lt) ∩ range p = {z}) (m : ℤ) :
    let T := B.potential B.center_lt m
    T.integral p.toContinuousMap = 0 ∨ T.integral p.toContinuousMap = m ∨
      T.integral p.toContinuousMap = -m := by
  have hit (t : I) (ht : p t ∈ range (B.loop B.center_lt)) : p t = z :=
    mem_singleton_iff.mp (hx.subset ⟨ht,mem_range_self t⟩)
  by_cases h : p 0 ∈ range (B.loop B.center_lt)
  · apply at_join B p h
    intro u hu hh
    exact hu.1.ne (hp ⟨le_rfl,zero_lt_one⟩ ⟨hu.1.le,hu.2⟩ ((hit 0 h).trans (hit u hh).symm))
  have hm (t : I) (ht : p t ∈ range (B.loop B.center_lt)) : t ∈ Ioo (0:I) 1 := by
    constructor
    · exact lt_of_le_of_ne bot_le (fun he => h (he.symm ▸ ht))
    · apply lt_of_le_of_ne le_top
      intro he
      apply h
      rw [p.source,← p.target]
      change t = (1:I) at he
      exact he ▸ ht
  obtain ⟨hz,s,hs⟩ := hx.symm.subset (mem_singleton z)
  have hh : p s ∈ range (B.loop B.center_lt) := hs.symm ▸ hz
  apply inside B p (hm s hh) hh
  intro u hu
  exact hp ⟨bot_le,(hm u hu).2⟩ ⟨bot_le,(hm s hh).2⟩ ((hit _ hu).trans hs.symm)

variable [IsManifold J ∞ M]

/-- 把正规单位跳跃的符号代入。 -/
theorem row_bound (V : SignedVolume M) (p : Path x x)
    (hp : InjOn p (Ico (0:I) 1)) {z : M}
    (hx : range (B.loop B.center_lt) ∩ range p = {z}) :
    let m := B.row V (loopClass ℤ p)
    m = 0 ∨ m = 1 ∨ m = -1 := by
  have h := single B p hp hx (B.face V)
  dsimp only [Ribbon.row] at h ⊢
  rw [Potential.eval_loop]
  have hu := B.face_unit V
  omega

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M] [Nonempty M]

/-- 单点接触的整数交数界只用第一圈的光滑嵌入性。第二圈连续简单即可。 -/
theorem intersection_bound (V : SignedVolume M) (c : Seam.Loop M) (p : Path x x)
    (hp : InjOn p (Ico (0:I) 1)) {z : M} (hx : Seam.carrier c ∩ range p = {z}) :
    let m := V.form (loopClass ℤ c.path) (loopClass ℤ p)
    m = 0 ∨ m = 1 ∨ m = -1 := by
  obtain ⟨S,_⟩ := one_system c
  let i : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
  have hi := AreaForm.band_sign (S.band i) V.orientable
  let B := Ribbon.ofSystem S i hi
  have hB : B.cls = loopClass ℤ c.path := Ribbon.ofSystem_cls S i hi
  have he : (B.loop B.center_lt).toContinuousMap = c.path.toContinuousMap :=
    Ribbon.ofSystem_loop S i hi
  have hu : range (B.loop B.center_lt) = Seam.carrier c := by
    change range (B.loop B.center_lt).toContinuousMap = _
    rw [he]
    rfl
  dsimp only
  rw [← hB,V.left]
  exact row_bound B V p hp (by rwa [hu])

/-- 对两条简单闭测地线，唯一交点配上非零同调读数，便将读数完全确定到符号。 -/
theorem unit_of_ne (V : SignedVolume M) {c d : ClosedGeodesic M}
    (hc : Pair.Simple c) (hd : Pair.Simple d) {z : M}
    (hx : Pair.Trace c ∩ Pair.Trace d = {z})
    (hn : V.form (loopClass ℤ c.path) (loopClass ℤ d.path) ≠ 0) :
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) = 1 ∨
    V.form (loopClass ℤ c.path) (loopClass ℤ d.path) = -1 :=
  (intersection_bound V (geodesicLoop c hc) d.path hd hx).resolve_left hn

end BKP.SingleSign
