module

public import BKP.SeamFlat
public import BKP.IntersectionContacts

/-!
# 展开稿引理 12 的相对端点同伦

在一张凸片内用仿射同伦固定原路径端点。有限接触的逼近同时返回相对同伦与
奇异一链类。有限个光滑简单闭路只要求像两两不交，不要求它们的同调类独立。
-/

@[expose] public noncomputable section

namespace BKP.PaperSurface

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped NNReal Real
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open Contact Coarea Metric

section Local
variable {X : Type*} [MetricSpace X] {x y z : X} {F : Set X} {K : ℝ≥0∞}
  {R : Type*} [CommRing R]

/-- 两条边落在同一凸坐标片内，仿射同伦在整个参数边界上固定端点。 -/
theorem chart_homotopic (e : OpenPartialHomeomorph Point X)
    {U : Set Point} (hu : Convex ℝ U) (hs : U ⊆ e.source) (p q : Path x y)
    (hp : Set.range p ⊆ e '' U) (hq : Set.range q ⊆ e '' U) :
    Path.Homotopic p q := by
  have inside {v : X} (h : v ∈ e '' U) : v ∈ e.target ∧ e.symm v ∈ U := by
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨e.map_source (hs hz),by rwa [e.left_inv (hs hz)]⟩
  have hp' (t : I) := inside (hp (mem_range_self t))
  have hq' (t : I) := inside (hq (mem_range_self t))
  let g : I × I → Point := fun s => AffineMap.lineMap (e.symm (p s.2)) (e.symm (q s.2)) (s.1:ℝ)
  have hg : Continuous g := by
    have a : Continuous (fun s : I × I => e.symm (p s.2)) :=
      e.continuousOn_symm.comp_continuous (p.continuous.comp continuous_snd)
        (fun s => (hp' s.2).1)
    have b : Continuous (fun s : I × I => e.symm (q s.2)) :=
      e.continuousOn_symm.comp_continuous (q.continuous.comp continuous_snd)
        (fun s => (hq' s.2).1)
    simp only [g,AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul a).add
      ((continuous_subtypeVal.comp continuous_fst).smul b)
  have he : Continuous (e ∘ g) := e.continuousOn.comp_continuous hg
    (fun s => hs (hu.lineMap_mem (hp' s.2).2 (hq' s.2).2 s.1.property))
  refine ⟨{ toFun := e ∘ g, continuous_toFun := he, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro t
    change e (g (0,t)) = p t
    simpa [g] using e.right_inv (hp' t).1
  · intro t
    change e (g (1,t)) = q t
    simpa [g] using e.right_inv (hq' t).1
  · intro t s hs'
    change e (g (t,s)) = p s
    have heq : q s = p s := by
      rcases hs' with rfl | h
      · exact q.source.trans p.source.symm
      change s = 1 at h
      rw [h,p.target,q.target]
    simpa [g,heq] using e.right_inv (hp' s).1

/-- 允许任意小的加法误差，乘法常数 K 在各段相同。 -/
def RelativePiece (R : Type*) [CommRing R] (F : Set X) (K : ℝ≥0∞) (p : Path x y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Path x y,
    q.Homotopic p ∧ edge R q.toContinuousMap = edge R p.toContinuousMap ∧
    q.length ≤ K * p.length + ENNReal.ofReal ε ∧ FiniteHits F q

theorem RelativePiece.join (p : Path x y) {a b c : I} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h : RelativePiece R F K (p.subpath a b)) (k : RelativePiece R F K (p.subpath b c)) :
    RelativePiece R F K (p.subpath a c) := by
  intro ε hε
  obtain ⟨q,hq,he,hl,hs⟩ := h (ε/2) (by positivity)
  obtain ⟨r,hr,hg,hm,ht⟩ := k (ε/2) (by positivity)
  refine ⟨q.trans r,(hq.hcomp hr).trans (Path.Homotopic.subpath_trans_subpath _ _ _ _),?_,?_,hs.trans ht⟩
  · rw [Singular.join,he,hg,split_path]
  rw [Path.length_trans]
  apply (add_le_add hl hm).trans
  rw [add_add_add_comm,← mul_add,subpath_add p h₁ h₂,
    ← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- 局部替换性质在整个参数区间上成立。即使某些分点重合也直接对零长段使用局部性质。 -/
theorem RelativePiece.of_local (h : ∀ u : X, ∃ V : Set X, IsOpen V ∧ u ∈ V ∧
    ∀ {a b : X} (p : Path a b), (∀ s, p s ∈ V) → RelativePiece R F K p)
    (p : Path x y) : RelativePiece R F K p := by
  choose U ho hu hs using h
  have hc : univ ⊆ ⋃ u, p ⁻¹' U u := fun t _ => mem_iUnion.mpr ⟨p t,hu (p t)⟩
  obtain ⟨t,ht,hm,⟨n,hn⟩,hw⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun u => (ho u).preimage p.continuous) hc
  have ha (i : ℕ) : RelativePiece R F K (p.subpath (t i) (t (i+1))) := by
    obtain ⟨u,hsub⟩ := hw i
    have he := hm (Nat.le_succ i)
    apply hs u
    exact fun s => hsub ⟨Icc.le_convexComb he s,Icc.convexComb_le he s⟩
  have hb (i : ℕ) : RelativePiece R F K (p.subpath (t 0) (t (i+1))) := by
    induction i with
    | zero => exact ha 0
    | succ i ih => exact RelativePiece.join p (hm (Nat.zero_le _)) (hm (Nat.le_succ _)) ih (ha _)
  have h₀ := hb n
  rw [ht,hn _ (Nat.le_succ n),Path.subpath_zero_one] at h₀
  intro ε hε
  obtain ⟨q,hq,he,hl,hf⟩ := h₀ ε hε
  exact ⟨q.cast p.source.symm p.target.symm,hq,he,hl,hf⟩

theorem RelativePiece.away (p : Path x y) (hK : 1 ≤ K) (hp : ∀ t, p t ∉ F) : RelativePiece R F K p := by
  intro ε _
  have hl : p.length ≤ K * p.length := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (show (0:ℝ≥0∞) ≤ p.length from bot_le)
  exact ⟨p,Path.Homotopic.refl _,rfl,hl.trans le_self_add,(show {t | p t ∈ F}.Finite by simp [hp])⟩

/-- 在整个区间拼合后，才把统一的乘法误差换成任意给定的加法误差。 -/
theorem RelativePiece.finish {p : Path x y} (hp : p.length ≠ ⊤)
    (h : ∀ r : ℝ≥0, 1 < r → RelativePiece R F (ENNReal.ofReal ((r:ℝ)^2)) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Path x y, q.Homotopic p ∧ edge R q.toContinuousMap = edge R p.toContinuousMap ∧
      q.length ≤ p.length + ENNReal.ofReal ε ∧ FiniteHits F q := by
  let L := p.length.toReal
  have ht : Tendsto (fun r : ℝ => r^2 * L) (𝓝[>] (1:ℝ)) (𝓝 (1^2 * L)) :=
    (by fun_prop : Continuous (fun r : ℝ => r^2 * L)).continuousWithinAt
  have he : 1^2 * L < L + ε/2 := by linarith
  obtain ⟨s,hs,hℓ⟩ := ((show ∀ᶠ r in 𝓝[>] (1:ℝ), r ∈ Ioi (1:ℝ) from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  change 1 < s at hs
  change s^2 * L < L + ε/2 at hℓ
  let r : ℝ≥0 := ⟨s,by linarith⟩
  obtain ⟨q,hq,hc,hl,hf⟩ := h r (show 1 < s from hs) (ε/2) (by positivity)
  refine ⟨q,hq,hc,hl.trans ?_,hf⟩
  change ENNReal.ofReal (s^2) * p.length + ENNReal.ofReal (ε/2) ≤ _
  have hm : ENNReal.ofReal (s^2) * p.length ≤ p.length + ENNReal.ofReal (ε/2) := by
    have h₁ := ENNReal.ofReal_le_ofReal hℓ.le
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_add
      (show 0 ≤ L from ENNReal.toReal_nonneg) (by positivity)] at h₁
    unfold L at h₁
    rwa [ENNReal.ofReal_toReal hp] at h₁
  calc
    _ ≤ p.length + ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by gcongr
    _ = _ := by rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- 每条原弧只需一个折点；拼合时原端点不动。 -/
theorem patch_relative (R : Type*) [CommRing R] (e : OpenPartialHomeomorph Point X)
    (hF : ∀ u ∈ e.source, e u ∈ F ↔ u.2 = 0) {W : Set Point}
    (ho : IsOpen W) (hc : Convex ℝ W) (hs : W ⊆ e.source)
    (L : Point →L[ℝ] Plane) (r : ℝ≥0) (hb : ∀ u ∈ W, ∀ v ∈ W,
      dist (e u) (e v) ≤ (r:ℝ) * dist (L u) (L v) ∧
      dist (L u) (L v) ≤ (r:ℝ) * dist (e u) (e v))
    {x y : X} (p : Path x y) (hp : Set.range p ⊆ e '' W) :
    RelativePiece R F (ENNReal.ofReal ((r:ℝ)^2)) p := by
  obtain ⟨a,ha,rfl⟩ := hp (show x ∈ Set.range p from ⟨0,p.source⟩)
  obtain ⟨b,hb',rfl⟩ := hp (show y ∈ Set.range p from ⟨1,p.target⟩)
  intro ε hε
  obtain ⟨w,hw,hn,hl⟩ := bend L r (ho.mem_nhds ha) b hε
  have hm (u) (hu : u ∈ W) (v) (hv : v ∈ W) := (hb u hu v hv).1
  obtain ⟨q,hq,hf,hq'⟩ := segment e hF hc hs L r hm ha hw (Or.inr hn)
  obtain ⟨s,ht,hg,ht'⟩ := segment e hF hc hs L r hm hw hb' (Or.inl hn)
  refine ⟨q.trans s,chart_homotopic e hc hs _ p ?_ hp,chart_edge R e hc hs _ p ?_ hp,?_,hf.trans hg⟩
  · rw [Path.trans_range]
    exact union_subset hq ht
  · rw [Path.trans_range]
    exact union_subset hq ht
  rw [Path.length_trans]
  apply (add_le_add hq' ht').trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_le_ofReal hl).trans
  rw [ENNReal.ofReal_add (by positivity) hε.le]
  apply add_le_add_left
  have he := mul_le_mul_of_nonneg_left (hb a ha b hb').2 r.coe_nonneg
  rw [← mul_assoc,← sq] at he
  apply (ENNReal.ofReal_le_ofReal he).trans
  rw [ENNReal.ofReal_mul (sq_nonneg _),← edist_dist]
  exact mul_le_mul_of_nonneg_left p.edist_le_length bot_le

end Local

section Curves
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {F : Set M}

variable (R : Type*) [CommRing R]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 以中心张量冻结参数，任意小凸片内坐标距离与环境距离一致比较。 -/
theorem local_relative (hc : IsClosed F) (h : Straight F) (r : ℝ≥0) (hr : 1 < r)
    (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
    ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ V) → RelativePiece R F (ENNReal.ofReal ((r:ℝ)^2)) p := by
  by_cases hx : x ∈ F
  · obtain ⟨C,hx',hF⟩ := h x hx
    let z := C.e.symm x
    have hz : z ∈ C.e.source := C.e.map_target hx'
    obtain ⟨W,ho,hw,hs,hb⟩ := C.pullback.freezing z hz r hr
    obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp ho z hw
    have hu : ball z ρ ⊆ C.e.source := hsub.trans hs
    let L := (C.form z).frameLinear
    refine ⟨C.e '' ball z ρ,C.e.isOpen_image_of_subset_source isOpen_ball hu,
      ⟨z,mem_ball_self hρ,C.e.right_inv hx'⟩,?_⟩
    intro a b p hp
    refine patch_relative R C.e hF isOpen_ball (convex_ball z ρ) hu L r ?_ p (range_subset_iff.mpr hp)
    intro u hv v hv'
    have he := hb u (hsub hv) v (hsub hv')
    rw [← Form.frame_dist (C.tensor.pos z hz)] at he
    exact he
  refine ⟨Fᶜ,hc.isOpen_compl,hx,?_⟩
  intro a b p hp
  apply RelativePiece.away p _ hp
  exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (show (1:ℝ) ≤ r from hr.le))

/-- 保持端点与一链类，长度至多增加 ε，只有有限多个接触时刻。 -/
theorem relative_approximation (hc : IsClosed F) (h : Straight F) {x y : M} (p : Path x y)
    (hp : p.length ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Path x y, q.Homotopic p ∧ edge R q.toContinuousMap = edge R p.toContinuousMap ∧
      q.length ≤ p.length + ENNReal.ofReal ε ∧ {t | q t ∈ F}.Finite :=
  RelativePiece.finish hp (fun r hr => RelativePiece.of_local (local_relative R hc h r hr) p) hε


open Rounding
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- 光滑正则嵌入圈的轴图。`near_axis` 处理远处参数重新靠近当前图的问题。 -/
theorem straight_loop (c : Seam.Loop M) : Straight (Seam.carrier c) := by
  apply Straight.of_local
  rintro _ ⟨t,rfl⟩
  rw [← run_eq c.path t]
  obtain ⟨U,h,_⟩ := Tube.local_tube c t
  obtain ⟨hf,e,hs,he,hg⟩ := h.self_of_nhds.1
  have ha : ∀ᶠ s in 𝓝 (t:ℝ), e (s,0) = run c.path s := by
    filter_upwards [h.near,(continuousAt_id.prodMk_nhds continuousAt_const).eventually he]
      with s h' h''
    exact h''.symm.trans h'.center
  have hp := Seam.near_axis c t e hs ha
  have hf' : ContMDiffAt P J 1 e ((t:ℝ),0) :=
    (hf.of_le (by simp)).congr_of_eventuallyEq he.symm
  have hg' : ContMDiffAt J P 1 e.symm (e ((t:ℝ),0)) := by
    rw [← he.self_of_nhds]
    exact hg.of_le (by simp)
  have hu := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf'
  have hv := (e.continuousAt hs).eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hg')
  obtain ⟨W,hw,ho,hx⟩ := _root_.mem_nhds_iff.mp (hu.and hv)
  let d := e.restrOpen W ho
  have hd : ContMDiffOn P J 1 d d.source := fun _ hy => (hw hy.2).1.contMDiffWithinAt
  have hb : ContMDiffOn J P 1 d.symm d.target := by
    intro y hy
    have he' := (hw hy.2).2
    rw [e.right_inv hy.1] at he'
    exact he'.contMDiffWithinAt
  refine ⟨⟨d,hd,hb⟩,?_,hp⟩
  rw [← ha.self_of_nhds]
  exact d.map_source ⟨hs,hx⟩

/-- 引理 12。端点可在障碍上，两次到访同一点分别计数。 -/
theorem finite_contacts {ι : Type*} [Finite ι] (c : ι → Seam.Loop M)
    (hd : ∀ i j, i ≠ j → Disjoint (Seam.carrier (c i)) (Seam.carrier (c j)))
    {x y : M} (p : Path x y) (hp : p.length ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Path x y, q.Homotopic p ∧ edge R q.toContinuousMap = edge R p.toContinuousMap ∧
      q.length ≤ p.length + ENNReal.ofReal δ ∧ {t | ∃ i, q t ∈ Seam.carrier (c i)}.Finite := by
  have hc (i) : IsClosed (Seam.carrier (c i)) := (isCompact_range (c i).path.continuous).isClosed
  obtain ⟨q,hq,he,hl,hfin⟩ := relative_approximation R (isClosed_iUnion_of_finite hc)
    (Straight.iUnion hc hd (fun i => straight_loop (c i))) p hp hδ
  exact ⟨q,hq,he,hl,by simpa only [mem_iUnion] using hfin⟩

end Curves

end BKP.PaperSurface
