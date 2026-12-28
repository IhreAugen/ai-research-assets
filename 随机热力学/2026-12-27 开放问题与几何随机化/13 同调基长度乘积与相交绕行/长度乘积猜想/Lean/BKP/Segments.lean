module
public import BKP.PairMetric
public import BKP.CoreIntegral

/-!
# 最短弧的交集、去重和有限嵌入图

对应展开稿的最短测地段引理。所有最短弧都用单位区间上的常速参数；
允许长度为零，此时只保留该点。局部非分支的几何来源是距离平方在
对角线处的 C² 正则性。离散的一阶变分和逆函数定理见 PairMetric。

商空间由顶点与闭区间按关联粘接。其到曲面中各原段像的并集的映射是同胚。
去重后每条边按实际长度只收一次，且模二同调满射保留。
在任意开集里，先作有限个最短段的替换，再抽取实际单射的模二支撑圈。
所得简单多边形在开集本身的同调中相加等于原圈，总长度不增。
末节直接从距离平方的一端变分建立各顶点附近所有关联半边的同时直线化，
并在真实切平面中证明各出射单位切向量互异。
-/

@[expose] public noncomputable section
open scoped ENNReal Topology
open Set unitInterval Filter BKP.Singular
namespace BKP.Segments
open Geodesic
variable {X : Type*} [MetricSpace X] {x y z : X}


/-- 包括常值路径，速度正好等于端点距离。 -/
def Minimizing (p : Path x y) : Prop :=
  ∀ s t, dist (p s) (p t) = dist x y * dist s t

namespace Minimizing
variable {p : Path x y}

lemma source (h : Minimizing p) (t : I) : dist x (p t) = dist x y * t := by
  have e := h 0 t
  rwa [p.source,Subtype.dist_eq,Real.dist_eq,(show ((0:I):ℝ) = 0 from rfl),zero_sub,abs_neg,
    abs_of_nonneg t.property.1] at e

lemma target (h : Minimizing p) (t : I) : dist (p t) y = dist x y * (1 - t) := by
  have e := h t 1
  rwa [p.target,Subtype.dist_eq,Real.dist_eq,(show ((1:I):ℝ) = 1 from rfl),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)] at e

lemma between (h : Minimizing p) (t : I) : dist x (p t) + dist (p t) y = dist x y := by
  rw [h.source,h.target]
  ring

lemma inj (h : Minimizing p) (hne : x ≠ y) : Function.Injective p := by
  intro s t e
  have hs := h s t
  rw [e,dist_self,eq_comm,mul_eq_zero] at hs
  exact dist_eq_zero.mp (hs.resolve_left (dist_pos.mpr hne).ne')

lemma length (h : Minimizing p) : p.length = edist x y := by
  refine le_antisymm ?_ p.edist_le_length
  rw [edist_dist]
  exact Speed.length (p := p) (fun s t => (h s t).le) dist_nonneg

lemma subpath (h : Minimizing p) (a b : I) : Minimizing (p.subpath a b) := by
  intro u v
  change dist (p (Icc.convexComb a b u)) (p (Icc.convexComb a b v)) =
    dist (p a) (p b) * dist u v
  rw [h,h,mul_assoc]
  congr 1
  simp only [Subtype.dist_eq,Real.dist_eq,Icc.coe_convexComb]
  rw [abs_sub_comm (a : ℝ),← abs_mul]
  congr 1
  ring

lemma symm (h : Minimizing p) : Minimizing p.symm := by
  intro s t
  change dist (p (σ s)) (p (σ t)) = _
  rw [h,dist_comm y x]
  simp only [Subtype.dist_eq,Real.dist_eq,unitInterval.coe_symm_eq,sub_sub_sub_cancel_left,
    abs_sub_comm (t : ℝ)]

lemma constant (h : Minimizing p) (he : x = y) (t : I) : p t = x := by
  have ht := h.source t
  rw [dist_eq_zero.mpr he,zero_mul] at ht
  exact (dist_eq_zero.mp ht).symm

lemma of_speed (hs : Speed (dist x y) p) : Minimizing p := by
  have step (s t : I) (hst : s ≤ t) : dist (p s) (p t) = dist x y * dist s t := by
    have h₁ := hs 0 s
    have h₂ := hs t 1
    rw [p.source,Subtype.dist_eq,Real.dist_eq,(show ((0:I):ℝ) = 0 from rfl),zero_sub,abs_neg,
      abs_of_nonneg s.property.1] at h₁
    rw [p.target,Subtype.dist_eq,Real.dist_eq,(show ((1:I):ℝ) = 1 from rfl),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)] at h₂
    apply le_antisymm (hs s t)
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (show (s : ℝ) ≤ t from hst))]
    linarith [dist_triangle x (p s) y,dist_triangle (p s) (p t) y]
  intro s t
  rcases le_total s t with h | h
  · exact step s t h
  · rw [dist_comm,dist_comm s t]
    exact step t s h

end Minimizing


/-- 紧内在度量空间中，每对点都有上述常速最短弧。
    先用归一化的弧长时钟，再在有统一速度上界的路径族中取极小。 -/
theorem exists_minimizing [CompactSpace X] (hi : Intrinsic X) (x y : X) :
    ∃ p : Path x y, Minimizing p := by
  by_cases he : x = y
  · subst y
    exact ⟨Path.refl x,fun s t => by simp⟩
  have hd := dist_pos.mpr he
  let K := dist x y + 1
  let S : Set (ℝ × C(I, X)) :=
    {w | w.1 ∈ Icc 0 K ∧ Speed w.1 w.2 ∧ w.2 0 = x ∧ w.2 1 = y}
  have hcl : IsClosed S := by
    unfold S Speed
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_eq (by fun_prop) continuous_const).inter
            (isClosed_eq (by fun_prop) continuous_const)))
  have hk : IsCompact S := by
    apply (isCompact_Icc.prod (compact_speed (X := X) K (by unfold K; positivity))).of_isClosed_subset hcl
    exact fun v hv => ⟨hv.1, fun s t => (hv.2.1 s t).trans
      (mul_le_mul_of_nonneg_right hv.1.2 dist_nonneg)⟩
  have approach {r : ℝ} (hr : dist x y < r) (hr' : r ≤ K) :
      ∃ w ∈ S, w.1 < r := by
    obtain ⟨p, hp⟩ := hi.path_lt hr
    have hf := (hp.trans ENNReal.ofReal_lt_top).ne
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hp
    rw [ENNReal.toReal_ofReal (hd.trans hr).le] at hlt
    have hp' : 0 < p.length.toReal := by
      have hle := ENNReal.toReal_mono hf p.edist_le_length
      rw [edist_dist, ENNReal.toReal_ofReal hd.le] at hle
      exact hd.trans_le hle
    choose pick hpick using clock_onto hf hp'
    let g := p ∘ pick
    have hs : Speed p.length.toReal g := by
      intro s t
      have h := dist_le_clock hf hp' (pick s) (pick t)
      rw [hpick,hpick] at h
      exact h
    have hg : ∀ t, g (clock hf hp' t) = p t := by
      intro t
      have h := dist_le_clock hf hp' (pick (clock hf hp' t)) t
      rw [hpick,dist_self,mul_zero] at h
      exact dist_le_zero.mp h
    refine ⟨(p.length.toReal,⟨g,(hs.lipschitz hp'.le).continuous⟩),
      ⟨⟨hp'.le,hlt.le.trans hr'⟩,hs,?_,?_⟩,hlt⟩
    · have h := hg 0
      rwa [clock_zero,p.source] at h
    · have h := hg 1
      rwa [clock_one,p.target] at h
  obtain ⟨v,hv,_⟩ := approach (show dist x y < K by unfold K; linarith) le_rfl
  obtain ⟨w,hw,hmin⟩ := hk.exists_isMinOn ⟨v,hv⟩ continuous_fst.continuousOn
  have hle : w.1 ≤ dist x y := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := approach h hw.1.2
    exact hz'.not_ge (hmin hz)
  exact ⟨⟨w.2,hw.2.2.1,hw.2.2.2⟩, Minimizing.of_speed
    (fun s t => (hw.2.1 s t).trans (mul_le_mul_of_nonneg_right hle dist_nonneg))⟩


section Rays
open BKP.Pair

/-- 一条入射弧在 x 后不能立即分成两条不同的最短弧。
    仅比较三个足够近的点，要求两条出射弧的长度相同。 -/
def RaysAt (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ a b c : X,
    dist x a < r → dist x b < r → dist x c < r →
    0 < dist x a → 0 < dist x b → dist x b = dist x c →
    dist a b = dist x a + dist x b → dist a c = dist x a + dist x c → b = c

/-- 利用离散变分方程，两个延伸点在径向坐标下相同，
    故在局部也确实是同一点。不假定最短弧有切向量。 -/
theorem rays_of_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : X → E} {V : E → X} (h : SmoothSquare D V x)
    (hl : LocalLower D x) : RaysAt x := by
  have h₀ : V (D x) = x := h.left.self_of_nhds
  obtain ⟨r,hr,hb⟩ := hl 2 one_lt_two
  have hlow : ∀ᶠ z in 𝓝 (D x), dist z (D x) ≤ 2 * dist (V z) (V (D x)) := by
    have hnb : Metric.ball x r ∈ 𝓝 (V (D x)) := by rw [h₀]; exact Metric.ball_mem_nhds x hr
    filter_upwards [h.back.preimage_mem_nhds hnb,h.right] with z hz he
    have hb' := hb (V z) x hz (by simpa)
    rw [he] at hb'
    rwa [h₀]
  obtain ⟨W,hW⟩ := adapted_map h.smooth hlow
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P : E → E := W ∘ radialMap V (D x)
  let Q := hW.localInverse P (ContinuousLinearEquiv.refl ℝ E) (D x)
  have ht : Tendsto (fun z => (D x, D z)) (𝓝 x) (𝓝 (D x,D x)) :=
    tendsto_const_nhds.prodMk_nhds h.chart.tendsto
  have good : ∀ᶠ z in 𝓝 x, V (D z) = z ∧ Q (P (D z)) = D z ∧
      DifferentiableAt ℝ (squareDistance V) (D x,D z) := by
    filter_upwards [h.left,h.chart.tendsto.eventually hW.eventually_left_inverse,
      ht.eventually (h.smooth.eventually (by norm_num))] with z hz hz' hd
    exact ⟨hz,hz',hd.differentiableAt (by norm_num)⟩
  obtain ⟨ρ,hρ,he⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨ρ,hρ,?_⟩
  intro a b c ha hb' hc ha₀ hb₀ heq hab hac
  obtain ⟨ea,_,da⟩ := he (by rwa [dist_comm] : dist a x < ρ)
  obtain ⟨eb,ib,db⟩ := he (by rwa [dist_comm] : dist b x < ρ)
  obtain ⟨ec,ic,dc⟩ := he (by rwa [dist_comm] : dist c x < ρ)
  have f := radial_balance ha₀ hb₀ (by rw [h₀,ea]) (by rw [h₀,eb]) (by rwa [ea,eb]) da db
  have g := radial_balance ha₀ hb₀ (by rw [h₀,ea]) (by rw [h₀,ec,heq])
    (by rwa [ea,ec,heq]) da dc
  have he' := smul_right_injective (E →L[ℝ] ℝ) ha₀.ne' (add_left_cancel (f.trans g.symm))
  have hbc : D b = D c := ib.symm.trans ((congrArg (Q ∘ W) he').trans ic)
  exact eb.symm.trans ((congrArg V hbc).trans ec)

/-- 允许固定的入射起点 a 在小球以外。 -/
def NonBranching (X : Type*) [MetricSpace X] : Prop :=
  ∀ x a : X, 0 < dist a x → ∃ r : ℝ, 0 < r ∧ ∀ b c : X,
    dist x b < r → dist x b = dist x c →
    dist a b = dist a x + dist x b → dist a c = dist a x + dist x c → b = c

theorem nonBranching [CompactSpace X] (hi : Intrinsic X) (hray : ∀ x : X, RaysAt x) :
    NonBranching X := by
  intro x a hxa
  obtain ⟨r,hr,h⟩ := hray x
  obtain ⟨p,hp⟩ := exists_minimizing hi x a
  have ha : 0 < dist x a := by rwa [dist_comm]
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min zero_lt_one (div_pos hr ha))
  let u : I := ⟨t,ht.le,(ht'.trans_le (min_le_left _ _)).le⟩
  have hu : dist x (p u) < r := by
    rw [hp.source, mul_comm]
    exact (lt_div_iff₀ ha).mp (ht'.trans_le (min_le_right _ _))
  have hu₀ : 0 < dist x (p u) := by rw [hp.source]; exact mul_pos ha ht
  have swap (b : X) (hb : dist a b = dist a x + dist x b) :
      dist (p u) b = dist x (p u) + dist x b := by
    have up := dist_triangle_left (p u) b x
    have lo := dist_triangle_left a b (p u)
    rw [dist_comm a x] at hb
    linarith [hp.between u]
  refine ⟨r,hr,?_⟩
  intro b c hb he hab hac
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x b) with hz | hz
  · exact (dist_eq_zero.mp hz.symm).symm.trans (dist_eq_zero.mp (hz.symm ▸ he.symm))
  exact h (p u) b c hu hb (he ▸ hb) hu₀ hz he (swap b hab) (swap c hac)

section Surface
open scoped Bundle ContDiff
open Manifold Bundle

local notation "J₀" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace Plane M]
    [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

theorem surface_nonBranching (h : DiagonalC2 M) : NonBranching M := by
  let _ := continuous_tensor (M := M)
  apply nonBranching riemannian_intrinsic
  intro x
  obtain ⟨V,hV⟩ := h.in_tangent_chart x
  exact rays_of_square hV (local_lower x)

end Surface

end Rays


section Agreement
variable {p : Path x y}

lemma Minimizing.add_dist (hp : Minimizing p) {u v : I} (huv : u ≤ v) :
    dist x (p v) = dist x (p u) + dist (p u) (p v) := by
  rw [hp.source,hp.source,hp,Subtype.dist_eq,Real.dist_eq,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (show (u : ℝ) ≤ v from huv))]
  ring

lemma Minimizing.extension (hp : Minimizing p) {a : X} (ha : dist a y = dist a x + dist x y)
    (t : I) : dist a (p t) = dist a x + dist x (p t) := by
  linarith [hp.between t, dist_triangle a x (p t), dist_triangle a (p t) y]

/-- 相同端点的两条最短弧，只要其中一条能越过起点继续保持最短，
    两条弧就逐时刻相等。证明只用局部非分支，不要求任意端点间都唯一。 -/
theorem agree_after (nb : NonBranching X) {q : Path x y} (hp : Minimizing p)
    (hq : Minimizing q) {a : X} (ha : 0 < dist a x)
    (he : dist a y = dist a x + dist x y) (t : I) : p t = q t := by
  let A := Iic t ∩ {s | p s = q s}
  have hA : IsCompact A := isClosed_Iic.isCompact.inter_right (isClosed_eq p.continuous q.continuous)
  obtain ⟨u,⟨hut,hu⟩,hmax⟩ := hA.exists_isGreatest
    ⟨0,unitInterval.nonneg t,p.source.trans q.source.symm⟩
  change u ≤ t at hut
  change p u = q u at hu
  rcases hut.eq_or_lt with rfl | hut
  · exact hu
  have hpos : 0 < dist a (p u) := by
    rw [hp.extension he]
    exact add_pos_of_pos_of_nonneg ha dist_nonneg
  obtain ⟨r,hr,h⟩ := nb (p u) a hpos
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (p.continuous.continuousAt (x := u)) r hr
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min (show (u:ℝ) < t from hut)
    (lt_add_of_pos_right (u:ℝ) hδ))
  let v : I := ⟨w,u.property.1.trans hw.le,
    (hw'.trans_le (min_le_left _ _)).le.trans t.property.2⟩
  have huv : u < v := hw
  have hvt : v < t := hw'.trans_le (min_le_left _ _)
  have hδ' : dist v u < δ := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hw)]
    exact sub_lt_iff_lt_add'.mpr (hw'.trans_le (min_le_right _ _))
  have hv : p v = q v := by
    apply h
    · rw [dist_comm]
      exact hd hδ'
    · rw [hp,hu,hq]
    · rw [hp.extension he,hp.add_dist huv.le,hp.extension he,add_assoc]
    · rw [hu,hq.extension he,hq.add_dist huv.le,hq.extension he,add_assoc]
  exact (huv.not_ge (hmax (show v ∈ A from ⟨hvt.le,hv⟩))).elim

/-- 若 u 是非退化原弧的内点，原弧与另一条最短弧共同经过 u 及 v，
    则二者之间的整段相同，且按同向的单位区间参数逐点相同。 -/
theorem agree_subpaths (nb : NonBranching X) {x' y' : X} {q : Path x' y'}
    (hp : Minimizing p) (hq : Minimizing q) (hne : x ≠ y)
    {u v s t : I} (hu : u ∈ Ioo (0:I) 1) (hs : p u = q s) (ht : p v = q t)
    (r : I) : p.subpath u v r = q.subpath s t r := by
  have ex : ∃ a : X, 0 < dist a (p u) ∧ dist a (p v) = dist a (p u) + dist (p u) (p v) := by
    rcases le_total u v with h | h
    · refine ⟨x,?_,hp.add_dist h⟩
      rw [hp.source]
      exact mul_pos (dist_pos.mpr hne) hu.1
    · refine ⟨y,?_,?_⟩
      · rw [dist_comm,hp.target]
        exact mul_pos (dist_pos.mpr hne) (sub_pos.mpr hu.2)
      · rw [dist_comm y (p v),dist_comm y (p u),dist_comm (p u) (p v)]
        linarith [hp.add_dist h,hp.between u,hp.between v]
  obtain ⟨a,ha,he⟩ := ex
  let Q := (q.subpath s t).cast hs ht
  have hQ : Minimizing Q := by
    intro i j
    change dist (q.subpath s t i) (q.subpath s t j) = dist (p u) (p v) * dist i j
    rw [hs,ht,hq.subpath]
  exact agree_after nb (hp.subpath u v) hQ ha he r

/-- “从一个内点发出的所有公共区间”确实覆盖闭区间的每个点。 -/
theorem common_interval (nb : NonBranching X) {x' y' : X} {q : Path x' y'}
    (hp : Minimizing p) (hq : Minimizing q) (hne : x ≠ y)
    {u v : I} (hu : u ∈ Ioo (0:I) 1) (hs : p u ∈ range q) (ht : p v ∈ range q) :
    uIcc u v ⊆ p ⁻¹' range q := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  intro w hw
  have hmem : p w ∈ range (p.subpath u v) := by
    rw [Path.range_subpath]
    exact mem_image_of_mem _ hw
  obtain ⟨r,hr⟩ := hmem
  rw [agree_subpaths nb hp hq hne hu hs.symm ht.symm] at hr
  exact ⟨Icc.convexComb s t r,hr⟩

end Agreement


section Intersection
variable {x' y' : X} {p : Path x y} {q : Path x' y'}

def times (p : Path x y) (q : Path x' y') : Set I := p ⁻¹' range q

lemma times_compact (p : Path x y) (q : Path x' y') : IsCompact (times p q) :=
  ((isCompact_range q.continuous).isClosed.preimage p.continuous).isCompact

/-- 两段相交若包含第一段的一个内点，则第一段上的交集参数集是闭区间。
    退化为单点的闭区间也包括在内。 -/
theorem times_interval (nb : NonBranching X) (hp : Minimizing p) (hq : Minimizing q)
    (hne : x ≠ y) {u : I} (hu : u ∈ Ioo (0:I) 1) (h : p u ∈ range q) :
    ∃ a b : I, a ≤ b ∧ times p q = Icc a b := by
  have hn : (times p q).Nonempty := ⟨u,h⟩
  obtain ⟨a,ha,hmin⟩ := (times_compact p q).exists_isLeast hn
  obtain ⟨b,hb,hmax⟩ := (times_compact p q).exists_isGreatest hn
  refine ⟨a,b,hmin hb,Subset.antisymm (fun _ hw => ⟨hmin hw,hmax hw⟩) ?_⟩
  rintro t ⟨ht₁,ht₂⟩
  rcases le_total t u with ht | ht
  · exact common_interval nb hp hq hne hu h ha (show t ∈ uIcc u a by
      rw [uIcc_of_ge (ht₁.trans ht)]
      exact ⟨ht₁,ht⟩)
  · exact common_interval nb hp hq hne hu h hb (show t ∈ uIcc u b by
      rw [uIcc_of_le (ht.trans ht₂)]
      exact ⟨ht,ht₂⟩)

/-- 展开稿最短段相交引理，包括另一段是常值路径的情况。 -/
theorem intersection (nb : NonBranching X) (hp : Minimizing p) (hq : Minimizing q) :
    (∃ a b : I, a ≤ b ∧ range p ∩ range q = p '' Icc a b) ∨
      range p ∩ range q ⊆ {x,y} := by
  by_cases he : x = y
  · right
    rintro _ ⟨⟨t,rfl⟩,_⟩
    exact Or.inl (hp.constant he t)
  by_cases h : ∃ u ∈ Ioo (0:I) 1, p u ∈ range q
  · obtain ⟨u,hu,hq'⟩ := h
    obtain ⟨a,b,hab,hab'⟩ := times_interval nb hp hq he hu hq'
    refine .inl ⟨a,b,hab,?_⟩
    rw [← hab']
    exact (image_preimage_eq_range_inter).symm
  right
  rintro _ ⟨⟨t,rfl⟩,ht⟩
  rcases (unitInterval.nonneg t).eq_or_lt with h₀ | h₀
  · exact Or.inl ((show (0:I) = t from Subtype.ext h₀) ▸ p.source)
  rcases (unitInterval.le_one t).eq_or_lt with h₁ | h₁
  · exact Or.inr ((show (1:I) = t from Subtype.ext h₁.symm) ▸ p.target)
  exact (h ⟨t,⟨h₀,h₁⟩,ht⟩).elim

end Intersection


/-! ## 从共同区间选取有限标记集 -/

section Gaps
variable {x' y' : X} {p : Path x y} {q : Path x' y'} {F : Set X} {a b : I}

/-- 两个连续标记时刻之间的空档。 -/
structure Gap (p : Path x y) (F : Set X) (a b : I) : Prop where
  lt : a < b
  left : p a ∈ F
  right : p b ∈ F
  avoid : ∀ t ∈ Ioo a b, p t ∉ F

/-- 一条几何边只有起点和终点落在标记集里。 -/
structure Clean (p : Path x y) (F : Set X) : Prop where
  ne : x ≠ y
  left : x ∈ F
  right : y ∈ F
  avoid : ∀ t ∈ Ioo (0:I) 1, p t ∉ F

lemma Gap.clean (g : Gap p F a b) (hp : Minimizing p) (he : x ≠ y) :
    Clean (p.subpath a b) F := by
  refine ⟨fun h => g.lt.ne (hp.inj he h),g.left,g.right,?_⟩
  intro t ht
  apply g.avoid (Icc.convexComb a b t)
  change (a : ℝ) < Icc.convexComb a b t ∧ ((Icc.convexComb a b t : I) : ℝ) < b
  have hab : (a : ℝ) < b := g.lt
  have ht₀ : 0 < (t : ℝ) := ht.1
  have ht₁ : (t : ℝ) < 1 := ht.2
  rw [Icc.coe_convexComb]
  constructor <;> nlinarith

lemma Clean.interior (h : Clean p F) {u : I} (hu : p u ∉ F) : u ∈ Ioo (0:I) 1 := by
  have h₀ : u ≠ 0 := fun e => hu (by rw [e,p.source]; exact h.left)
  have h₁ : u ≠ 1 := fun e => hu (by rw [e,p.target]; exact h.right)
  exact ⟨lt_of_le_of_ne (unitInterval.nonneg u) h₀.symm,lt_of_le_of_ne
    (unitInterval.le_one u) h₁⟩

lemma Clean.endpoint (h : Clean p F) (h₁ : z ∈ range p) (h₂ : z ∈ F) :
    z = x ∨ z = y := by
  obtain ⟨t,rfl⟩ := h₁
  rcases (show (0:I) ≤ t from unitInterval.nonneg t).eq_or_lt with h₀ | h₀
  · exact .inl (h₀ ▸ p.source)
  rcases (show t ≤ (1:I) from unitInterval.le_one t).eq_or_lt with h₁ | h₁
  · exact .inr (h₁.symm ▸ p.target)
  exact (h.avoid t ⟨h₀,h₁⟩ h₂).elim

lemma Gap.time (g : Gap p F a b) (hz : z ∈ range (p.subpath a b)) (hF : z ∉ F) :
    ∃ t ∈ Ioo a b, p t = z := by
  rw [Path.range_subpath,uIcc_of_le g.lt.le] at hz
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hz
  exact ⟨t,⟨ht.lt_of_ne (fun e => hF (e ▸ g.left)),
    ht'.lt_of_ne (fun e => hF (e.symm ▸ g.right))⟩,rfl⟩

lemma Gap.interior (_g : Gap p F a b) {t : I} (ht : t ∈ Ioo a b) : t ∈ Ioo (0:I) 1 :=
  ⟨lt_of_le_of_lt (unitInterval.nonneg a) ht.1,lt_of_lt_of_le ht.2 (unitInterval.le_one b)⟩

/-- 在 p、q 上选至多两个标记点就能保证：
    当别的标记加入后，p 上任一空档若有内点落在 q 上，
    该空档连同两端全都落在 q 上。交集为单点时同样成立。 -/
def MarksFor (p : Path x y) (q : Path x' y') (M : Set X) : Prop :=
  ∀ F : Set X, M ⊆ F → ∀ a b, Gap p F a b →
    ∀ u ∈ Ioo a b, p u ∈ range q → range (p.subpath a b) ⊆ range q

lemma pair_marks (nb : NonBranching X) (hp : Minimizing p) (hq : Minimizing q) :
    ∃ M : Set X, M.Finite ∧ M ⊆ range p ∧ MarksFor p q M := by
  by_cases h : ∃ u ∈ Ioo (0:I) 1, p u ∈ range q ∧ x ≠ y
  · obtain ⟨u,hu,hu',hne⟩ := h
    obtain ⟨l,r,hlr,ht⟩ := times_interval nb hp hq hne hu hu'
    refine ⟨{p l,p r},by simp,?_,?_⟩
    · rintro w (hw | hw)
      · exact ⟨l,hw.symm⟩
      · exact ⟨r,(mem_singleton_iff.mp hw).symm⟩
    intro F hF i j g v hv hv'
    have hm : v ∈ Icc l r := ht ▸ (show v ∈ times p q from hv')
    have hli : l ≤ i := by
      by_contra! hc
      exact g.avoid l ⟨hc,hm.1.trans_lt hv.2⟩ (hF (.inl rfl))
    have hjr : j ≤ r := by
      by_contra! hc
      exact g.avoid r ⟨hv.1.trans_le hm.2,hc⟩ (hF (.inr rfl))
    rw [Path.range_subpath,uIcc_of_le g.lt.le]
    rintro _ ⟨w,hw,rfl⟩
    exact (show w ∈ times p q by rw [ht]; exact Icc_subset_Icc hli hjr hw)
  refine ⟨∅,finite_empty,empty_subset _,?_⟩
  intro F _ i j g v hv hv'
  have hne : x ≠ y := by
    intro e
    have hvi := (hp.constant e v).trans (hp.constant e i).symm
    exact g.avoid v hv (hvi.symm ▸ g.left)
  exact (h ⟨v,g.interior hv,hv',hne⟩).elim

end Gaps


section Coincidence

variable {x' y' : X} {p : Path x y} {q : Path x' y'} {F : Set X} {a b c d : I}

/-- 一条无内点标记的弧若落在 q 上，且与 q 的某个空档在非标记点相交，
    就不能越过该空档的任何一个端点。 -/
lemma Clean.in_gap (h : Clean p F) (nb : NonBranching X) (hp : Minimizing p)
    (hq : Minimizing q) (hne : x' ≠ y') (g : Gap q F c d)
    (hsub : range p ⊆ range q) (hz : z ∈ range p ∩ range (q.subpath c d)) (hz' : z ∉ F) :
    range p ⊆ range (q.subpath c d) := by
  obtain ⟨u,hu⟩ := hz.1
  obtain ⟨v,hv,he⟩ := g.time hz.2 hz'
  have hu' := h.interior (u := u) (hu.symm ▸ hz')
  rintro _ ⟨t,rfl⟩
  obtain ⟨j,hj⟩ := hsub (mem_range_self (f := p) t)
  have avoid (k : I) (hm : q k ∈ F) (hkj : k ≠ j) (hkv : k ∈ uIcc v j) : False := by
    have ha : q k ∈ range (q.subpath v j) := by
      rw [Path.range_subpath]
      exact mem_image_of_mem _ hkv
    obtain ⟨w,hw⟩ := ha
    rw [agree_subpaths nb hq hp hne (g.interior hv) (he.trans hu.symm) hj] at hw
    have hb : q k ∈ range (p.subpath u t) := ⟨w,hw⟩
    rw [Path.range_subpath] at hb
    obtain ⟨s,hs,hsk⟩ := hb
    have hn : s ≠ t := by
      rintro rfl
      exact hkj (hq.inj hne (hsk.symm.trans hj.symm))
    have hi : s ∈ Ioo (0:I) 1 := by
      rcases mem_uIcc.mp hs with h₁ | h₁
      · exact ⟨hu'.1.trans_le h₁.1,(h₁.2.lt_of_ne hn).trans_le (unitInterval.le_one t)⟩
      · exact ⟨lt_of_le_of_lt (unitInterval.nonneg t) (h₁.1.lt_of_ne hn.symm),
          h₁.2.trans_lt hu'.2⟩
    exact h.avoid s hi (hsk.symm ▸ hm)
  have hc : c ≤ j := by
    by_contra! hc
    exact avoid c g.left hc.ne' (mem_uIcc_of_ge hc.le hv.1.le)
  have hd : j ≤ d := by
    by_contra! hd
    exact avoid d g.right hd.ne (mem_uIcc_of_le hv.2.le hd.le)
  rw [Path.range_subpath,uIcc_of_le g.lt.le]
  exact ⟨j,⟨hc,hd⟩,hj⟩

/-- 两个空档只要在非标记点相遇，闭弧的像就完全相同。 -/
theorem gap_coincidence (nb : NonBranching X) (hp : Minimizing p) (hq : Minimizing q)
    (hne : x ≠ y) (hne' : x' ≠ y') (g : Gap p F a b) (g' : Gap q F c d)
    (h : MarksFor p q F) (h' : MarksFor q p F)
    (hz : z ∈ range (p.subpath a b) ∩ range (q.subpath c d)) (hz' : z ∉ F) :
    range (p.subpath a b) = range (q.subpath c d) := by
  obtain ⟨u,hu,eu⟩ := g.time hz.1 hz'
  obtain ⟨v,hv,ev⟩ := g'.time hz.2 hz'
  apply Subset.antisymm
  · have hs := h F (Subset.refl _) a b g u hu ⟨v,ev.trans eu.symm⟩
    exact (g.clean hp hne).in_gap nb (hp.subpath a b) hq hne' g' hs hz hz'
  have hs := h' F (Subset.refl _) c d g' v hv ⟨u,eu.trans ev.symm⟩
  exact (g'.clean hq hne').in_gap nb (hq.subpath c d) hp hne g hs ⟨hz.2,hz.1⟩ hz'

lemma same_map (hp : Minimizing p) (hq : Minimizing q)
    (hne : x ≠ y) (hs : x = x') (ht : y = y') (hr : range p ⊆ range q) :
    p.toContinuousMap = q.toContinuousMap := by
  subst x' y'
  apply ContinuousMap.ext
  intro t
  obtain ⟨u,hu⟩ := hr (mem_range_self t)
  have e : dist x y * (u:ℝ) = dist x y * (t:ℝ) := by
    rw [← hq.source,← hp.source,hu]
  have et : u = t := Subtype.ext (mul_left_cancel₀ (dist_pos.mpr hne).ne' e)
  exact et ▸ hu.symm

/-- 去重后可逐参数读取原边，方向可能反转。不仅是像的相等。 -/
theorem equal_or_reverse (hp : Minimizing p) (hq : Minimizing q)
    (h : Clean p F) (h' : Clean q F) (hr : range p = range q) :
    p.toContinuousMap = q.toContinuousMap ∨ p.toContinuousMap = q.symm.toContinuousMap := by
  have hs := h'.endpoint (hr ▸ (show x ∈ range p from ⟨0,p.source⟩)) h.left
  have ht := h'.endpoint (hr ▸ (show y ∈ range p from ⟨1,p.target⟩)) h.right
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact (h.ne (hs.trans ht.symm)).elim
  · exact .inl (same_map hp hq h.ne hs ht hr.subset)
  · right
    apply same_map hp hq.symm h.ne hs ht
    rw [Path.symm_range,hr]
  · exact (h.ne (hs.trans ht.symm)).elim

end Coincidence


section Family

variable {ι : Type*} {a b : ι → X} (p : ∀ i, Path (a i) (b i))

/-- 以原段的所有端点、每对段局部选出的至多两个点为标记。
    这些标记确实都落在输入上，因而不会凭空增加孤立顶点。 -/
theorem finite_marks [Finite ι] (nb : NonBranching X) (hp : ∀ i, Minimizing (p i)) :
    ∃ F : Finset X, (∀ i, a i ∈ F) ∧ (∀ i, b i ∈ F) ∧
      (F : Set X) ⊆ ⋃ i, range (p i) ∧ ∀ i j, MarksFor (p i) (p j) F := by
  classical
  choose M hf hs hm using fun i j => pair_marks nb (hp i) (hp j)
  let A := range a ∪ range b ∪ ⋃ i, ⋃ j, M i j
  have fA : A.Finite := ((finite_range _).union (finite_range _)).union
    (finite_iUnion fun i => finite_iUnion (hf i))
  refine ⟨fA.toFinset,fun i => fA.mem_toFinset.mpr (.inl (.inl (mem_range_self i))),
    fun i => fA.mem_toFinset.mpr (.inl (.inr (mem_range_self i))),?_,?_⟩
  · intro z hz
    rcases fA.mem_toFinset.mp hz with (⟨i,rfl⟩ | ⟨i,rfl⟩) | h
    · exact mem_iUnion.mpr ⟨i,0,(p i).source⟩
    · exact mem_iUnion.mpr ⟨i,1,(p i).target⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,hs i j hj⟩
  · intro i j F hF
    apply hm i j F
    exact fun z hz => hF (fA.mem_toFinset.mpr
      (.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hz⟩⟩)))

end Family

/-- n 是实际空档的数目。常值弧单独作为顶点，故恰好没有空档。 -/
structure Schedule (p : Path x y) (F : Set X) where
  n : ℕ
  t : ℕ → I
  start : t 0 = 0
  stop : x ≠ y → t n = 1
  active : ∀ j, j < n → x ≠ y
  gap : ∀ j, j < n → Gap p F (t j) (t (j+1))

section Schedules

variable {F : Set X} {p : Path x y}

theorem schedule_exists (hp : Minimizing p) (hF : F.Finite) (hx : x ∈ F) (hy : y ∈ F) :
    Nonempty (Schedule p F) := by
  classical
  by_cases he : x = y
  · exact ⟨⟨0,fun _ => 0,rfl,fun hn => (hn he).elim,by simp,by simp⟩⟩
  have ht := hF.preimage (hp.inj he).injOn
  let T := ht.toFinset
  have hmem (t : I) : t ∈ T ↔ p t ∈ F := ht.mem_toFinset
  have h₀ : (0:I) ∈ T := (hmem _).mpr (by rwa [p.source])
  have h₁ : (1:I) ∈ T := (hmem _).mpr (by rwa [p.target])
  let n := T.card - 1
  have hcard : T.card = n+1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,h₀⟩)).symm
  let f := T.orderEmbOfFin hcard
  let t (j : ℕ) := if h : j < n+1 then f ⟨j,h⟩ else (1:I)
  have te (j : ℕ) (hj : j ≤ n) : t j = f ⟨j,Nat.lt_succ_of_le hj⟩ := by unfold t; simp [Nat.lt_succ_of_le hj]
  have range_f : range f = (T : Set I) := T.range_orderEmbOfFin hcard
  have mem_t (j : ℕ) (hj : j ≤ n) : p (t j) ∈ F := by
    rw [te j hj]
    exact (hmem _).mp (T.orderEmbOfFin_mem hcard _)
  refine ⟨⟨n,t,?_,?_,fun _ _ => he,?_⟩⟩
  · obtain ⟨i,hi⟩ := (show (0:I) ∈ range f by rw [range_f]; exact h₀)
    rw [te 0 (Nat.zero_le _)]
    exact le_antisymm ((f.monotone (show (⟨0,by omega⟩:Fin (n+1)) ≤ i from
      Nat.zero_le i.val)).trans_eq hi) (unitInterval.nonneg _)
  · intro _
    obtain ⟨i,hi⟩ := (show (1:I) ∈ range f by rw [range_f]; exact h₁)
    rw [te n le_rfl]
    exact le_antisymm (unitInterval.le_one _) (hi.symm.trans_le (f.monotone
      (show i ≤ (⟨n,by omega⟩ : Fin (n+1)) from Nat.le_of_lt_succ i.isLt)))
  · intro j hj
    refine ⟨?_,mem_t j hj.le,mem_t (j+1) hj,?_⟩
    · rw [te j hj.le,te (j+1) hj]
      exact f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    · intro u hu h
      obtain ⟨i,hi⟩ := (show u ∈ range f by rw [range_f]; exact (hmem u).mpr h)
      rw [te j hj.le,te (j+1) hj,← hi] at hu
      have lo : j < i.val := (f.lt_iff_lt.mp hu.1)
      have up : i.val < j+1 := (f.lt_iff_lt.mp hu.2)
      omega

namespace Schedule
variable (s : Schedule p F)

def part (i : Fin s.n) := p.subpath (s.t i) (s.t (i.val+1))

lemma minimizing (hp : Minimizing p) (i : Fin s.n) : Minimizing (s.part i) :=
  hp.subpath _ _

lemma clean (hp : Minimizing p) (i : Fin s.n) : Clean (s.part i) F :=
  (s.gap i i.isLt).clean hp (s.active _ i.isLt)

lemma part_subset (i : Fin s.n) : range (s.part i) ⊆ range p := by
  rw [part,Path.range_subpath]
  exact image_subset_range _ _

lemma cover (hne : x ≠ y) : range p ⊆ ⋃ i, range (s.part i) := by
  rintro _ ⟨u,rfl⟩
  have hn : 0 < s.n := by
    by_contra! h
    have hstop := s.stop hne
    rw [Nat.eq_zero_of_le_zero h,s.start] at hstop
    exact zero_ne_one hstop
  have step (k : ℕ) (hk : k ≤ s.n) (hpos : 0 < k) (hu : u ≤ s.t k) :
      p u ∈ ⋃ i, range (s.part i) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases le_total (s.t k) u with h | h
      · apply mem_iUnion.mpr
        refine ⟨⟨k,hk⟩,?_⟩
        rw [part,Path.range_subpath]
        exact ⟨u,mem_uIcc_of_le h hu,rfl⟩
      by_cases h₀ : k = 0
      · subst k
        apply mem_iUnion.mpr
        refine ⟨⟨0,hk⟩,?_⟩
        rw [part,Path.range_subpath]
        exact ⟨u,mem_uIcc_of_le (by change s.t 0 ≤ u; rw [s.start]; exact unitInterval.nonneg u) hu,rfl⟩
      exact ih (by omega) (by omega) h
  exact step s.n le_rfl hn (by rw [s.stop hne]; exact unitInterval.le_one _)

theorem sum_length (hp : Minimizing p) : ∑ i, (s.part i).length = p.length := by
  by_cases he : x = y
  · have hn : s.n = 0 := Nat.eq_zero_of_not_pos (fun h => s.active 0 h he)
    have : IsEmpty (Fin s.n) := by rw [hn]; infer_instance
    rw [Fintype.sum_empty,hp.length,edist_eq_zero.mpr he]
  let ℓ := fun i => (p.subpath (s.t i) (s.t (i+1))).length
  have hsum (m : ℕ) (hm : m ≤ s.n) : ∑ i ∈ Finset.range m, ℓ i = (p.subpath 0 (s.t m)).length := by
    induction m with
    | zero => rw [s.start, Path.subpath_self, Path.length_refl, Finset.sum_range_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      exact subpath_add _ (show (0 : I) ≤ s.t k from unitInterval.nonneg _) (s.gap k hm).lt.le
  change ∑ i : Fin s.n, ℓ i.val = p.length
  rw [Fin.sum_univ_eq_sum_range ℓ,hsum s.n le_rfl,s.stop he,Path.subpath_zero_one]
  rfl

end Schedule
end Schedules


/-! ## 由空档去重得到 CoreIntegral.Drawing -/

open CoreIntegral Graph

/-- 有限嵌入图，顶点是实际点，边是去重后的闭弧像。
    schedule 和 tag 保存每条原路径的有向细分数据；常值段只贡献一个顶点。 -/
structure Subdivision {ι : Type*} {a b : ι → X} (p : ∀ i, Path (a i) (b i)) where
  marks : Finset X
  arcs : Finset (Set X)
  drawing : Drawing X (↥marks) (↥arcs)
  pos : drawing.pos = Subtype.val
  image : ∀ e, range (drawing.path e) = e.val
  shortest : ∀ e, Minimizing (drawing.path e)
  clean : ∀ e, Clean (drawing.path e) marks
  support : range drawing.pos ∪ ⋃ e, range (drawing.path e) = ⋃ i, range (p i)
  source : ∀ i, a i ∈ marks
  target : ∀ i, b i ∈ marks
  schedule : ∀ i, Schedule (p i) marks
  tag : (Σ i, Fin (schedule i).n) → ↥arcs
  covers : Function.Surjective tag
  segment : ∀ i (j : Fin (schedule i).n),
    ((schedule i).part j).toContinuousMap =
      (drawing.path (tag ⟨i,j⟩)).toContinuousMap ∨
    ((schedule i).part j).toContinuousMap =
      (drawing.path (tag ⟨i,j⟩)).symm.toContinuousMap

section Construct

variable {ι : Type*} {a b : ι → X} (p : ∀ i, Path (a i) (b i))

/-- 非分支空间中任意有限族常速最短段构成有限嵌入图。
    允许自交的输入序列、反向重复、公共子弧及孤立点。 -/
theorem subdivide [Fintype ι] (nb : NonBranching X) (hp : ∀ i, Minimizing (p i)) :
    Nonempty (Subdivision p) := by
  classical
  obtain ⟨F,hx,hy,hcov,hm⟩ := finite_marks p nb hp
  let s (i : ι) := Classical.choice (schedule_exists (hp i) F.finite_toSet (hx i) (hy i))
  let J := Σ i, Fin (s i).n
  let u (j : J) := p j.1 ((s j.1).t j.2)
  let v (j : J) := p j.1 ((s j.1).t (j.2.val+1))
  let q (j : J) : Path (u j) (v j) := (s j.1).part j.2
  have hq (j : J) : Minimizing (q j) := (s j.1).minimizing (hp j.1) j.2
  have hc (j : J) : Clean (q j) F := (s j.1).clean (hp j.1) j.2
  let f (j : J) := range (q j)
  let E := Finset.univ.image f
  let tag (j : J) : ↥E := ⟨f j,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have hon : Function.Surjective tag := by
    intro e
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp e.property
    exact ⟨j,Subtype.ext hj⟩
  obtain ⟨rep,hrep⟩ := hon.hasRightInverse
  have him (e : ↥E) : range (q (rep e)) = e.val := congrArg Subtype.val (hrep e)
  let G : Multi (↥F) (↥E) := ⟨fun e => ⟨_,(hc (rep e)).left⟩,fun e => ⟨_,(hc (rep e)).right⟩⟩
  have hv : range (Subtype.val : ↥F → X) = (F : Set X) := by ext; simp
  have inner (e : ↥E) :
      (range (q (rep e)) \ range (Subtype.val : ↥F → X)).Nonempty := by
    rw [hv]
    obtain ⟨t,ht,ht'⟩ := exists_between (show (0:I) < 1 from zero_lt_one)
    exact ⟨_,mem_range_self t,(hc (rep e)).avoid t ⟨ht,ht'⟩⟩
  have meet (e e' : ↥E) (hne : e ≠ e') :
      range (q (rep e)) ∩ range (q (rep e')) ⊆ range (Subtype.val : ↥F → X) := by
    rw [hv]
    intro z hz
    by_contra hz'
    let i := rep e
    let j := rep e'
    have hij : range (q i) = range (q j) :=
      gap_coincidence nb (hp i.1) (hp j.1)
        ((s i.1).active _ i.2.isLt) ((s j.1).active _ j.2.isLt)
        ((s i.1).gap _ i.2.isLt) ((s j.1).gap _ j.2.isLt)
        (hm i.1 j.1) (hm j.1 i.1) hz hz'
    exact hne (Subtype.ext ((him e).symm.trans (hij.trans (him e'))))
  let D : Drawing X (↥F) (↥E) :=
    ⟨G,Subtype.val,fun e => q (rep e),Subtype.val_injective,inner,meet⟩
  have supp : range D.pos ∪ ⋃ e, range (D.path e) = ⋃ i, range (p i) := by
    apply Subset.antisymm
    · rintro z (hz | hz)
      · exact hcov (hv ▸ (show z ∈ range (Subtype.val : ↥F → X) from hz))
      obtain ⟨e,he⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨(rep e).1,(s (rep e).1).part_subset (rep e).2 he⟩
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases he : a i = b i
    · left
      obtain ⟨t,rfl⟩ := hi
      exact ⟨⟨_,hx i⟩,((hp i).constant he t).symm⟩
    right
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((s i).cover he hi)
    let e := tag ⟨i,j⟩
    exact mem_iUnion.mpr ⟨e,(him e).symm ▸ (show z ∈ e.val from hj)⟩
  refine ⟨⟨F,E,D,rfl,him,fun e => hq (rep e),fun e => hc (rep e),supp,hx,hy,s,tag,hon,?_⟩⟩
  intro i j
  let k : J := ⟨i,j⟩
  let l := rep (tag k)
  exact equal_or_reverse (hq k) (hq l) (hc k) (hc l) (him (tag k)).symm

end Construct


/-! ## 逐段读取、长度估计与奇异链 -/

namespace Subdivision

variable {ι : Type*} {a b : ι → X} {p : ∀ i, Path (a i) (b i)} (S : Subdivision p)

/-- 每一段非退化原弧在去重图上逐点按给定参数读取。 -/
theorem subdivides (i : ι) (hne : a i ≠ b i) : S.drawing.Subdivides (p i) :=
  ⟨(S.schedule i).n,(S.schedule i).t,(S.schedule i).start,(S.schedule i).stop hne,
    fun j hj => ⟨S.tag ⟨i,⟨j,hj⟩⟩,S.segment i ⟨j,hj⟩⟩⟩

/-- 原族无常值段时直接给出 CoreIntegral 的完整细分结构。 -/
def pieces (hne : ∀ i, a i ≠ b i) : S.drawing.Pieces p where
  n i := (S.schedule i).n
  t i := (S.schedule i).t
  start i := (S.schedule i).start
  stop i := (S.schedule i).stop (hne i)
  mono i j hj := ((S.schedule i).gap j hj).lt.le
  tag := S.tag
  covers := S.covers
  segment := S.segment

private lemma length_congr {u v : X} {m : Path x y} {m' : Path u v}
    (h : m.toContinuousMap = m'.toContinuousMap) : m.length = m'.length := by
  rw [Path.length_eq_eVariationOn,Path.length_eq_eVariationOn]
  exact congrArg (fun f : C(I, X) => eVariationOn f Set.univ) h

/-- 长度在每次细分时严格相加；保留重数。 -/
lemma sum_one (hp : Minimizing (p i)) :
    ∑ j : Fin (S.schedule i).n, (S.drawing.path (S.tag ⟨i,j⟩)).length = (p i).length := by
  rw [← (S.schedule i).sum_length hp]
  apply Finset.sum_congr rfl
  intro j _
  rcases S.segment i j with h | h
  · exact (length_congr h).symm
  exact (Path.length_symm _).symm.trans (length_congr h).symm

/-- 去掉重数和常值段后总长不增。 -/
theorem sum_le [Fintype ι] (hp : ∀ i, Minimizing (p i)) :
    ∑ e, (S.drawing.path e).length ≤ ∑ i, (p i).length := by
  classical
  have h := Finset.sum_image_le_of_nonneg (g := S.tag) (s := Finset.univ)
    (f := fun e => (S.drawing.path e).length) (fun _ _ => zero_le)
  rw [Finset.image_univ_of_surjective S.covers,Fintype.sum_sigma] at h
  exact h.trans (Finset.sum_le_sum (fun i _ => (S.sum_one (hp i)).le))

variable (R : Type*) [CommRing R]

/-- 每次切分都在模三角形边界的链空间给出严格等式。
    这个版本同时覆盖整数、模二，以及常值段。 -/
theorem chain_sum (i : ι) (hp : Minimizing (p i)) :
    ∑ j, edge R ((S.schedule i).part j).toContinuousMap = edge R (p i).toContinuousMap := by
  let s := S.schedule i
  let m := p i
  let f := fun k => edge R (m.subpath (s.t k) (s.t (k+1))).toContinuousMap
  have hsum (k : ℕ) (hk : k ≤ s.n) :
      ∑ j ∈ Finset.range k, f j = edge R (m.subpath 0 (s.t k)).toContinuousMap := by
    induction k with
    | zero =>
      rw [s.start,Path.subpath_self,Finset.sum_range_zero]
      exact (constant_edge R _).symm
    | succ k ih =>
      rw [Finset.sum_range_succ,ih (by omega)]
      exact split_path R m 0 (s.t k) (s.t (k+1))
  change ∑ i : Fin s.n, f i.val = _
  rw [Fin.sum_univ_eq_sum_range f,hsum _ le_rfl]
  by_cases he : a i = b i
  · have hn : s.n = 0 := Nat.eq_zero_of_not_pos (fun h => s.active 0 h he)
    have hm : (p i).toContinuousMap = ContinuousMap.const I (a i) :=
      ContinuousMap.ext (hp.constant he)
    rw [hn,s.start,Path.subpath_self,hm,constant_edge]
    exact constant_edge R _
  rw [s.stop he,Path.subpath_zero_one]
  rfl

theorem edge_mem (i : ι) (hp : Minimizing (p i)) :
    edge R (p i).toContinuousMap ∈
      LinearMap.range (S.drawing.graph.pathMap R S.drawing.pos S.drawing.path) := by
  classical
  let D := S.drawing
  let K := LinearMap.range (D.graph.pathMap R D.pos D.path)
  have mem (e : ↥S.arcs) : edge R (D.path e).toContinuousMap ∈ K := by
    refine ⟨Pi.single e 1,?_⟩
    rw [Multi.pathMap_apply,Finset.sum_eq_single e]
    · simp
    · intro i _ hie
      simp [Pi.single_eq_of_ne hie]
    simp
  rw [← S.chain_sum R i hp]
  apply Submodule.sum_mem
  intro j _
  rcases S.segment i j with h | h
  · rw [h]
    exact mem _
  rw [h,reverse]
  exact K.neg_mem (mem _)

end Subdivision


/-! ## 真实拓扑实现

先取顶点和边标签的离散并，每条边附一份单位闭区间。只按抽象关联表粘接
端点。下面直接证明所得商空间与曲面中的输入并集同胚。 -/

namespace Geometric
variable {V E : Type*}

/-- 组合标签取离散拓扑，完全不使用曲面位置来定义抽象图的拓扑。 -/
structure Label (V : Type*) where
  val : V

instance : TopologicalSpace (Label V) := ⊥
instance : DiscreteTopology (Label V) := ⟨rfl⟩
instance [Finite V] : Finite (Label V) :=
  Finite.of_injective Label.val (fun ⟨_⟩ ⟨_⟩ h => congrArg Label.mk h)

abbrev Cells (V E : Type*) := Label V ⊕ (Label E × I)

/-- 等价关系由每条边的两个端点生成。 -/
def attach (G : Multi V E) (u v : Cells V E) : Prop :=
  ∃ e : E, (u = Sum.inr (⟨e⟩,0) ∧ v = Sum.inl ⟨G.src e⟩) ∨
    (u = Sum.inr (⟨e⟩,1) ∧ v = Sum.inl ⟨G.dst e⟩)

abbrev Realization (G : Multi V E) := Quot (attach G)

variable (D : Drawing X V E)

def evaluate : Cells V E → X :=
  Sum.elim (fun v => D.pos v.val) (fun p => D.path p.1.val p.2)

lemma evaluation_respects (u v : Cells V E) (h : attach D.graph u v) :
    evaluate D u = evaluate D v := by
  rcases h with ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact (D.path e).source
  exact (D.path e).target

def realize : Realization D.graph → X := Quot.lift (evaluate D) (evaluation_respects D)

theorem continuous_realize : Continuous (realize D) := by
  apply continuous_quot_lift
  apply Continuous.sumElim continuous_of_discreteTopology
  exact continuous_prod_of_discrete_left.mpr (fun e => (D.path e.val).continuous)

lemma range_realize : range (realize D) = range D.pos ∪ ⋃ e, range (D.path e) := by
  apply Subset.antisymm
  · rintro z ⟨a,rfl⟩
    induction a using Quot.inductionOn with
    | _ a =>
      rcases a with ⟨⟨v⟩⟩ | ⟨⟨e⟩,t⟩
      · exact .inl ⟨v,rfl⟩
      exact .inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  rintro z (⟨v,rfl⟩ | h)
  · exact ⟨Quot.mk _ (.inl ⟨v⟩),rfl⟩
  obtain ⟨e,⟨t,rfl⟩⟩ := mem_iUnion.mp h
  exact ⟨Quot.mk _ (.inr (⟨e⟩,t)),rfl⟩

/-- 在抽象图上每条开边单射，且避开所有顶点。 -/
structure Regular : Prop where
  inj : ∀ e, Function.Injective (D.path e)
  avoid : ∀ e t, t ∈ Ioo (0:I) 1 → D.path e t ∉ range D.pos

variable {D}

lemma Regular.at_vertex (h : Regular D) {u : Cells V E} {v : V}
    (he : evaluate D u = D.pos v) :
    Quot.mk (attach D.graph) u = Quot.mk _ (.inl ⟨v⟩) := by
  rcases u with ⟨⟨v'⟩⟩ | ⟨⟨e⟩,t⟩
  · have hv : v' = v := D.inj he
    rw [hv]
  change D.path e t = D.pos v at he
  rcases (show (0:I) ≤ t from unitInterval.nonneg t).eq_or_lt with ht | ht
  · subst t
    have hv := D.inj ((D.path e).source.symm.trans he)
    subst v
    exact Quot.sound ⟨e,.inl ⟨rfl,rfl⟩⟩
  rcases (show t ≤ (1:I) from unitInterval.le_one t).eq_or_lt with ht' | ht'
  · subst t
    have hv := D.inj ((D.path e).target.symm.trans he)
    subst v
    exact Quot.sound ⟨e,.inr ⟨rfl,rfl⟩⟩
  exact (h.avoid e t ⟨ht,ht'⟩ ⟨v,he.symm⟩).elim

lemma Regular.injective (h : Regular D) : Function.Injective (realize D) := by
  intro u v
  induction u using Quot.inductionOn with
  | _ u =>
    induction v using Quot.inductionOn with
    | _ v =>
      intro he
      change evaluate D u = evaluate D v at he
      by_cases hx : evaluate D u ∈ range D.pos
      · obtain ⟨x,hx⟩ := hx
        exact (h.at_vertex hx.symm).trans (h.at_vertex (he.symm.trans hx.symm)).symm
      rcases u with ⟨⟨x⟩⟩ | ⟨⟨e⟩,t⟩
      · exact (hx ⟨x,rfl⟩).elim
      rcases v with ⟨⟨x⟩⟩ | ⟨⟨e'⟩,s⟩
      · exact (hx ⟨x,he.symm⟩).elim
      have he' : e = e' := by
        by_contra hne
        exact hx (D.meet e e' hne ⟨⟨t,rfl⟩,⟨s,he.symm⟩⟩)
      subst e'
      have ht : t = s := h.inj e he
      rw [ht]

theorem Regular.embedded [Finite V] [Finite E] (h : Regular D) :
    Topology.IsClosedEmbedding (realize D) :=
  (continuous_realize D).isClosedEmbedding h.injective

end Geometric

namespace Subdivision
open Geometric

variable {ι : Type*} {a b : ι → X} {p : ∀ i, Path (a i) (b i)} (S : Subdivision p)

theorem regular : Regular S.drawing where
  inj e := (S.shortest e).inj (S.clean e).ne
  avoid e t ht := by
    rintro ⟨v,hv⟩
    have hv' : v.val = S.drawing.path e t := (congrFun S.pos v).symm.trans hv
    exact (S.clean e).avoid t ht (hv' ▸ v.property)

/-- 抽象图的拓扑实现与输入段族的并集同胚。 -/
def homeomorph : Realization S.drawing.graph ≃ₜ (↥(⋃ i, range (p i))) :=
  S.regular.embedded.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ((range_realize S.drawing).trans S.support))

end Subdivision


/-! ## 细分保留任意系数的实际同调像 -/
section Homology
open Classical

variable {V E : Type*} [Fintype E] (R : Type*) [CommRing R]

/-- 将曲面链的闭性逐个顶点读回抽象关联方程。 -/
theorem incidence_of_cycle [DecidableEq V] (D : Drawing X V E) (f : E → R)
    (h : D.graph.pathMap R D.pos D.path f ∈ cyclesMod R X) :
    f ∈ D.graph.cycles R := by
  let B : ChainsMod R X →ₗ[R] (X →₀ R) :=
    (boundaries R X).liftQ (boundary R X) (cycles_contain_boundaries R X)
  have ker : LinearMap.ker B = cyclesMod R X := Submodule.ker_liftQ _ _ _
  have hb (e : E) : B (edge R (D.path e).toContinuousMap) =
      Finsupp.single (D.pos (D.graph.dst e)) 1 - Finsupp.single (D.pos (D.graph.src e)) 1 := by
    unfold B
    rw [edge,Submodule.mkQ_apply,Submodule.liftQ_apply,boundary_generator]
    simp
  rw [← ker,LinearMap.mem_ker] at h
  apply (D.graph.mem_cycles f).mpr
  intro v
  let atV := (FunLike.evalLinearMap R (X →₀ R) (D.pos v)).comp B
  have hz : atV (D.graph.pathMap R D.pos D.path f) = 0 := by
    rw [LinearMap.comp_apply, h, map_zero]
  rw [Multi.pathMap_apply,map_sum] at hz
  apply neg_eq_zero.mp
  refine Eq.trans ?_ hz
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul,smul_eq_mul]
  unfold atV
  rw [LinearMap.comp_apply,hb]
  change _ = f e * ((Finsupp.single (D.pos (D.graph.dst e)) (1 : R) -
    Finsupp.single (D.pos (D.graph.src e)) 1 : X →₀ R) (D.pos v))
  rw [sub_apply,Finsupp.single_apply,Finsupp.single_apply]
  simp only [D.inj.eq_iff, ← mul_neg,neg_sub,eq_comm]

/-- 任何落在旧边张成子模内的同调类，都由新图的一个真正的圈链实现。
    这里不需要原图嵌入，也不要求原图或新图连通。 -/
theorem Subdivision.lift_class {ι : Type*} {a b : ι → X}
    {p : ∀ i, Path (a i) (b i)} (S : Subdivision p) [DecidableEq ↥S.marks]
    (hp : ∀ i, Minimizing (p i)) (z : H1 R X)
    (hz : z.val ∈ Submodule.span R (range (fun i => edge R (p i).toContinuousMap))) :
    ∃ w : S.drawing.graph.cycles R, S.drawing.graph.pathMap R S.drawing.pos S.drawing.path w.val =
      z.val := by
  let D := S.drawing
  have he : Submodule.span R (range (fun i => edge R (p i).toContinuousMap)) ≤
      LinearMap.range (D.graph.pathMap R D.pos D.path) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact S.edge_mem R i (hp i)
  obtain ⟨u,hu⟩ := he hz
  exact ⟨⟨u,incidence_of_cycle R D u (by rw [hu]; exact z.property)⟩,hu⟩

theorem Subdivision.onto_of_span {ι : Type*} {a b : ι → X}
    {p : ∀ i, Path (a i) (b i)} (S : Subdivision p) [DecidableEq ↥S.marks]
    (hp : ∀ i, Minimizing (p i))
    (h : cyclesMod F₂ X ≤ Submodule.span F₂ (range (fun i => edge F₂ (p i).toContinuousMap))) :
    Function.Surjective (S.drawing.graph.toHomology S.drawing.pos S.drawing.path S.drawing.inj) := by
  intro z
  obtain ⟨w,hw⟩ := S.lift_class F₂ hp z (h z.property)
  exact ⟨w,Subtype.ext hw⟩

theorem Subdivision.onto [DecidableEq V] {G : Multi V E} {z : V → X}
    (hz : Function.Injective z) {p : ∀ e, Path (z (G.src e)) (z (G.dst e))}
    (S : Subdivision p) [DecidableEq ↥S.marks] (hp : ∀ e, Minimizing (p e))
    (hon : Function.Surjective (G.toHomology z p hz)) :
    Function.Surjective (S.drawing.graph.toHomology S.drawing.pos S.drawing.path S.drawing.inj) := by
  apply S.onto_of_span hp
  intro w hw
  obtain ⟨v,hv⟩ := hon ⟨w,hw⟩
  have he : G.pathMap F₂ z p v.val = w := congrArg Subtype.val hv
  rw [← he,Multi.pathMap_apply]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self i)))

end Homology


/-! ## 将厚核网格直接变成整系数步骤需要的嵌入图 -/

open MeasureTheory Module
open Classical

/-- 带有模二同调满射与总长预算的短嵌入图。
    未作补域删边，因此交叉分割可能使图的圈秩大于曲面的秩。 -/
structure ShortCore (X : Type*) [MetricSpace X] (T : ℝ≥0∞) where
  vertices : Finset X
  edges : Finset (Set X)
  drawing : Drawing X (↥vertices) (↥edges)
  regular : Geometric.Regular drawing
  shortest : ∀ e, Minimizing (drawing.path e)
  onto : Function.Surjective (drawing.graph.toHomology drawing.pos drawing.path drawing.inj)
  budget : ∑ e, (drawing.path e).length ≤ T

/-- 直接接受 Skeleton 中的任意短边。逐边最短化产生的二边形周长小于一，
    因而同调不变。再应用最短段引理，同时保留满射和长度预算。 -/
theorem core_of_short_edges [CompactSpace X] (hi : Intrinsic X) (hs : UnitSystole X)
    (nb : NonBranching X) {ι : Type*} [Fintype ι] {a b : ι → X}
    (p : ∀ i, Path (a i) (b i)) (hlen : ∀ i, (p i).length < ENNReal.ofReal (1/2))
    (hspan : cyclesMod F₂ X ≤ Submodule.span F₂ (range (fun i => edge F₂ (p i).toContinuousMap)))
    {T : ℝ≥0∞} (ht : ∑ i, (p i).length ≤ T) : Nonempty (ShortCore X T) := by
  choose q hq using fun i => exists_minimizing hi (a i) (b i)
  have hle (i : ι) : (q i).length ≤ (p i).length := by
    rw [(hq i).length]
    exact (p i).edist_le_length
  have he : (fun i => edge F₂ (p i).toContinuousMap) =
      (fun i => edge F₂ (q i).toContinuousMap) :=
    funext fun i => short_halves hs (hlen i) ((hle i).trans_lt (hlen i))
  rw [he] at hspan
  obtain ⟨S⟩ := subdivide q nb hq
  exact ⟨⟨S.marks,S.arcs,S.drawing,S.regular,S.shortest,S.onto_of_span hq hspan,
    (S.sum_le hq).trans ((Finset.sum_le_sum fun i _ => hle i).trans ht)⟩⟩

/-- 展开稿整系数论证的图 Q：从小球面积下界开始，无需假设网格本身嵌入。
    数值与原稿相同，不为交叉增添的顶点另付费用。 -/
theorem embedded_core_from_balls [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hi : Intrinsic X) (hs : UnitSystole X)
    (nb : NonBranching X) {q : ℕ} (hq : 0 < q) (base : Fin q → X)
    (p : ∀ i, Path (base i) (base i)) (hp : ∀ i, (p i).length ≠ ⊤)
    (B : Basis (Fin q) F₂ (H1 F₂ X)) (hB : ∀ i, B i = loopClass F₂ (p i))
    (hball : ∀ i, ∀ t : I, 1/32 ≤ μ.real (Metric.ball (p i t) (1/8))) :
    Nonempty (ShortCore X (ENNReal.ofReal ((32 * μ.real univ + q) / 2))) := by
  obtain ⟨s,_,hn,hs'⟩ := packing_onto μ hi hs hq base p hp B hB hball
  let z : ↥s → X := fun x => x.val
  let w := netChain hi (z := z)
  obtain ⟨E,a,ha,hspan,hind⟩ := exists_linearIndependent' F₂ w
  let _ : Fintype E := Fintype.ofInjective a ha
  let G : Multi (↥s) E := ⟨fun e => (a e).val.1, fun e => (a e).val.2⟩
  let arcs : ∀ e, Path (z (G.src e)) (z (G.dst e)) := fun e => netArc hi (a e)
  have hf : cyclesMod F₂ X ≤ Submodule.span F₂ (range (w ∘ a)) := by
    rw [hspan]
    exact hs'
  have hdim : modTwoRank X = q := by
    unfold modTwoRank
    rw [finrank_eq_card_basis B,Fintype.card_fin]
  obtain ⟨_,hcount⟩ := G.core_card z arcs Subtype.val_injective hind hf
  rw [hdim,Fintype.card_coe] at hcount
  have hc : (Fintype.card E : ℝ) ≤ (s.card : ℝ) + q := by exact_mod_cast hcount
  refine core_of_short_edges hi hs nb arcs (fun e => netArc_lt hi (a e)) hf ?_
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => (netArc_lt hi (a e)).le))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith)

section Transfer
variable {F : Type*} [Fintype F] [DecidableEq F] [ConnectedSpace X] [ChartedSpace Plane X]
    [Module.Free ℤ (H1 ℤ X)] (ω : H1 ℤ X →ₗ[ℤ] H1 ℤ X →ₗ[ℤ] ℤ)

/-- 向 CoreIntegral 的删边定理移交。面数据与交数局部规则仍是几何输入。 -/
theorem ShortCore.integral {A : ℝ} (hA : 0 ≤ A) (hq : 0 < modTwoRank X)
    (Q : ShortCore X (ENNReal.ofReal ((32 * A + modTwoRank X) / 2)))
    (faces : Q.drawing.Regions Finset.univ F) (hn : faces.FaceNull)
    (hcross : Q.drawing.LocalCrossings ω) :
    ∃ s : Finset (↥Q.edges), IsConnected (Q.drawing.outside s) ∧
      Nonempty ((Q.drawing.shrink s).IntegralResult ω (modTwoRank X)
        ((32 * A + modTwoRank X) * L (modTwoRank X))) :=
  Drawing.integral_core_free hq faces hn Q.onto hcross hA Q.budget

end Transfer


/-! ## 从模二闭链分离实际简单多边形 -/

/-- 有限条最短弧的拼接。这里不要求整条路径最短。 -/
inductive Polygonal : {x y : X} → Path x y → Prop
  | segment {x y : X} {p : Path x y} (h : Minimizing p) : Polygonal p
  | join {x y z : X} {p : Path x y} {q : Path y z}
      (hp : Polygonal p) (hq : Polygonal q) : Polygonal (p.trans q)

/-- 控制拼接点以及可能的封口。半开参数区间排除同一圈的首尾重合。 -/
theorem splice_inj {p : Path x y} {q : Path y z} (hp : Function.Injective p)
    (hq : Function.Injective q) {A : Set I}
    (meet : ∀ u v : I, p u = q v → v = 0 ∨ ((1:I) ∉ A ∧ v = 1)) :
    InjOn (p.trans q) A := by
  have dis {u v : I} (hv : v ∈ A) (hu' : (u:ℝ) ≤ 1/2) (hv' : 1/2 < (v:ℝ))
      (he : (p.trans q) u = (p.trans q) v) : False := by
    rw [Path.trans_apply,Path.trans_apply,dite_eq_left hu',dite_eq_right hv'.not_ge] at he
    rcases meet _ _ he with h | ⟨h,h'⟩
    · have h₀ : 2 * (v:ℝ) - 1 = 0 := congrArg Subtype.val h
      linarith
    have h₁ : 2 * (v:ℝ) - 1 = 1 := congrArg Subtype.val h'
    have hv₁ : v = 1 := Subtype.ext (show (v:ℝ) = 1 by linarith)
    exact h (hv₁ ▸ hv)
  intro u hu v hv he
  rcases le_or_gt (u:ℝ) (1/2) with hu' | hu' <;>
    rcases le_or_gt (v:ℝ) (1/2) with hv' | hv'
  · rw [Path.trans_apply,Path.trans_apply,dite_eq_left hu',dite_eq_left hv'] at he
    have hh : 2 * (u:ℝ) = 2 * (v:ℝ) := congrArg Subtype.val (hp he)
    exact Subtype.ext (by linarith)
  · exact (dis hv hu' hv' he).elim
  · exact (dis hu hv' hu' he.symm).elim
  rw [Path.trans_apply,Path.trans_apply,dite_eq_right hu'.not_ge,
    dite_eq_right hv'.not_ge] at he
  have hh : 2 * (u:ℝ) - 1 = 2 * (v:ℝ) - 1 := congrArg Subtype.val (hq he)
  exact Subtype.ext (by linarith)

/-- 简单多边形保存在原始拓扑路径类型中。同调因此可在所在开集计算。 -/
structure SimplePolygon (X : Type*) [MetricSpace X] where
  base : X
  path : Path base base
  simple : InjOn path (Ico (0:I) 1)
  polygonal : Polygonal path

namespace Trails

variable {V E : Type*} {D : Drawing X V E}

def atom (x : X) : X →₀ F₂ := Finsupp.single x 1

def chain (D : Drawing X V E) (s : Finset E) :=
  ∑ e ∈ s, edge F₂ (D.path e).toContinuousMap

def flux (D : Drawing X V E) (s : Finset E) := endpoints X (chain D s)

def total (D : Drawing X V E) (s : Finset E) := ∑ e ∈ s, (D.path e).length

lemma flux_apply (D : Drawing X V E) (s : Finset E) :
    flux D s = ∑ e ∈ s, (atom (D.pos (D.graph.dst e)) - atom (D.pos (D.graph.src e))) := by
  simp only [flux,chain,map_sum,endpoints_edge,atom]

lemma endpoint {e : E} (hr : Geometric.Regular D) (hz : z ∈ range (D.path e))
    (hz' : z ∈ range D.pos) :
    z = D.pos (D.graph.src e) ∨ z = D.pos (D.graph.dst e) := by
  obtain ⟨t,rfl⟩ := hz
  rcases (show (0:I) ≤ t from unitInterval.nonneg t).eq_or_lt with h | h
  · exact .inl (h ▸ (D.path e).source)
  rcases (show t ≤ (1:I) from unitInterval.le_one t).eq_or_lt with h' | h'
  · exact .inr (h'.symm ▸ (D.path e).target)
  exact (hr.avoid e t ⟨h,h'⟩ hz').elim

lemma endpoints_ne (hr : Geometric.Regular D) (e : E) :
    D.pos (D.graph.src e) ≠ D.pos (D.graph.dst e) := by
  intro he
  exact zero_ne_one (hr.inj e ((D.path e).source.trans (he.trans (D.path e).target.symm)))

/-- 单条边的两种朝向对模二链贡献相同。 -/
structure First (D : Drawing X V E) (e : E) (p : Path x y) : Prop where
  ne : x ≠ y
  min : Minimizing p
  start : x ∈ range D.pos
  stop : y ∈ range D.pos
  image : range p = range (D.path e)
  only : ∀ a ∈ range p, a ∈ range D.pos → a = x ∨ a = y
  length : p.length = (D.path e).length
  chain : edge F₂ p.toContinuousMap = edge F₂ (D.path e).toContinuousMap

lemma first (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e)) (e : E) :
    First D e (D.path e) :=
  ⟨endpoints_ne hr e,hd e,mem_range_self _,mem_range_self _,rfl,
    fun _ hz hz' => endpoint hr hz hz',rfl,rfl⟩

lemma First.reverse {e : E} {p : Path x y} (h : First D e p) : First D e p.symm := by
  refine ⟨h.ne.symm,h.min.symm,h.stop,h.start,(Path.symm_range p).trans h.image,?_,
    (Path.length_symm p).trans h.length,(Pair.chain_reverse p).trans h.chain⟩
  intro a ha ha'
  rw [Path.symm_range] at ha
  exact (h.only a ha ha').symm

lemma First.flux {e : E} {p : Path x y} (h : First D e p) :
    Trails.flux D {e} = atom y - atom x := by
  simp only [Trails.flux,Trails.chain,Finset.sum_singleton,← h.chain,endpoints_edge,atom]

end Trails


namespace Trails
variable {V E : Type*} {D : Drawing X V E} {s : Finset E} {e : E}

/-- 沿单射路径曾到过的任一顶点到终点都有一条子链。这里保存这条
    代数性质，以便在递归中发现原起点再次出现时删去整个绕行。 -/
structure Arc (D : Drawing X V E) (s : Finset E) (p : Path x y) : Prop where
  inj : Function.Injective p
  poly : Polygonal p
  trace : ∀ a ∈ range p, ∃ e ∈ s, a ∈ range (D.path e)
  length : p.length = total D s
  chain : edge F₂ p.toContinuousMap = Trails.chain D s
  suffix : ∀ a ∈ range p, a ∈ range D.pos →
    ∃ t ⊆ s, flux D t = atom y - atom a

lemma First.single {p : Path x y} (h : First D e p) : Arc D {e} p := by
  refine ⟨h.min.inj h.ne,.segment h.min,?_,?_,?_,?_⟩
  · exact fun a ha => ⟨e,Finset.mem_singleton_self _,h.image ▸ ha⟩
  · simpa [total] using h.length
  · simpa [Trails.chain] using h.chain
  intro a ha ha'
  rcases h.only a ha ha' with rfl | rfl
  · exact ⟨{e},Finset.Subset.refl _,h.flux⟩
  exact ⟨∅,Finset.empty_subset _,by simp [Trails.flux_apply]⟩

lemma First.meet {p : Path x y} {q : Path y z} (h : First D e p)
    (he : e ∉ s) (r : Arc D s q) (u v : I) (huv : p u = q v) :
    q v = x ∨ q v = y := by
  have hp : q v ∈ range p := ⟨u,huv⟩
  obtain ⟨f,hf,hf'⟩ := r.trace _ (mem_range_self v)
  exact h.only _ hp (D.meet e f (fun h => he (h.symm ▸ hf)) ⟨h.image ▸ hp,hf'⟩)

lemma Arc.flux {p : Path x y} (r : Arc D s p) : Trails.flux D s = atom y - atom x := by
  rw [Trails.flux,← r.chain,endpoints_edge]
  rfl

variable [DecidableEq E]

lemma First.prepend {p : Path x y} {q : Path y z} (h : First D e p)
    (he : e ∉ s) (r : Arc D s q) (hn : x ∉ range q) :
    Arc D (insert e s) (p.trans q) := by
  have hinj : Function.Injective (p.trans q) := by
    apply injOn_univ.mp
    apply splice_inj (h.min.inj h.ne) r.inj
    intro u v huv
    rcases h.meet he r u v huv with hv | hv
    · exact (hn ⟨v,hv⟩).elim
    exact .inl (r.inj (hv.trans q.source.symm))
  have hchain : edge F₂ (p.trans q).toContinuousMap = Trails.chain D (insert e s) := by
    rw [Singular.join,h.chain,r.chain,Trails.chain,Trails.chain,Finset.sum_insert he]
  refine ⟨hinj,.join (.segment h.min) r.poly,?_,?_,hchain,?_⟩
  · intro a ha
    rw [Path.trans_range] at ha
    rcases ha with ha | ha
    · exact ⟨e,Finset.mem_insert_self _ _,h.image ▸ ha⟩
    obtain ⟨i,hi,hi'⟩ := r.trace a ha
    exact ⟨i,Finset.mem_insert_of_mem hi,hi'⟩
  · rw [Path.length_trans,h.length,r.length,total,total,Finset.sum_insert he]
  intro a ha ha'
  rw [Path.trans_range] at ha
  by_cases hx : a = x
  · subst a
    refine ⟨_,Finset.Subset.refl _,?_⟩
    rw [Trails.flux,← hchain,endpoints_edge]
    rfl
  have ha'' : a ∈ range q := ha.elim
    (fun ha => ⟨0,q.source.trans ((h.only a ha ha').resolve_left hx).symm⟩) id
  obtain ⟨t,ht,ht'⟩ := r.suffix a ha'' ha'
  exact ⟨t,ht.trans (Finset.subset_insert _ _),ht'⟩

lemma First.close {p : Path x y} {q : Path y x} (h : First D e p)
    (he : e ∉ s) (r : Arc D s q) :
    ∃ c : SimplePolygon X, edge F₂ c.path.toContinuousMap = Trails.chain D (insert e s) ∧
      c.path.length = total D (insert e s) := by
  have hsimple : InjOn (p.trans q) (Ico (0:I) 1) := by
    apply splice_inj (h.min.inj h.ne) r.inj
    intro u v huv
    rcases h.meet he r u v huv with hv | hv
    · exact .inr ⟨by simp, r.inj (hv.trans q.target.symm)⟩
    exact .inl (r.inj (hv.trans q.source.symm))
  refine ⟨⟨x,p.trans q,hsimple,.join (.segment h.min) r.poly⟩,?_,?_⟩
  · change edge F₂ (p.trans q).toContinuousMap = _
    rw [Singular.join,h.chain,r.chain,Trails.chain,Trails.chain,Finset.sum_insert he]
  · change (p.trans q).length = _
    rw [Path.length_trans,h.length,r.length,total,total,Finset.sum_insert he]

omit [DecidableEq E] in
lemma incident (h : flux D s = atom y - atom x) (hne : x ≠ y) :
    ∃ e ∈ s, D.pos (D.graph.src e) = x ∨ D.pos (D.graph.dst e) = x := by
  by_contra! hno
  let av := FunLike.evalLinearMap F₂ (X →₀ F₂) x
  have he := congrArg av h
  rw [flux_apply,map_sum,Finset.sum_eq_zero] at he
  · change 0 = (atom y - atom x) x at he
    simp [atom,Finsupp.single_eq_of_ne hne] at he
  intro e he
  change (atom (D.pos (D.graph.dst e)) - atom (D.pos (D.graph.src e))) x = 0
  simp [atom,Finsupp.single_eq_of_ne (hno e he).1.symm,Finsupp.single_eq_of_ne (hno e he).2.symm]

lemma drop_first {p : Path x y} (h : First D e p) (he : e ∈ s)
    (hf : flux D s = atom z - atom x) : flux D (s.erase e) = atom z - atom y := by
  have hs : flux D {e} + flux D (s.erase e) = flux D s := by
    rw [flux_apply,flux_apply,flux_apply,Finset.sum_singleton]
    exact Finset.add_sum_erase s (fun i => atom (D.pos (D.graph.dst i)) -
      atom (D.pos (D.graph.src i))) he
  rw [h.flux,hf] at hs
  exact add_left_cancel (hs.trans (by abel : atom z - atom x =
    atom y - atom x + (atom z - atom y)))

end Trails


namespace Trails
variable {V E : Type*} {D : Drawing X V E} {s : Finset E}

/-- 模二关联方程不必先给出整系数定向。从不平衡点出发删去一条边，
    余下的路若经过原起点，就从这个起点重新走，严格减少可用边数。 -/
theorem find_arc (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hne : x ≠ y) (h : flux D s = atom y - atom x) :
    ∃ t ⊆ s, ∃ p : Path x y, Arc D t p := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    obtain ⟨e,he,he'⟩ := incident h hne
    have ex : ∃ z, ∃ p : Path x z, First D e p := by
      rcases he' with e' | e'
      · subst x
        exact ⟨_,_,first hr hd e⟩
      subst x
      exact ⟨_,_,(first hr hd e).reverse⟩
    obtain ⟨z,p,hp⟩ := ex
    by_cases heq : z = y
    · subst z
      exact ⟨{e},Finset.singleton_subset_iff.mpr he,p,hp.single⟩
    obtain ⟨u,hu,q,hq⟩ := ih _ (Finset.erase_ssubset he) heq (drop_first hp he h)
    by_cases hx : x ∈ range q
    · obtain ⟨t,ht,ht'⟩ := hq.suffix x hx hp.start
      obtain ⟨r,hr',r',hr''⟩ := ih _ ((ht.trans hu).trans_ssubset (Finset.erase_ssubset he)) hne ht'
      exact ⟨r,hr'.trans ((ht.trans hu).trans (Finset.erase_subset _ _)),r',hr''⟩
    have hne' : e ∉ u := fun he' => Finset.notMem_erase _ _ (hu he')
    exact ⟨insert e u,Finset.insert_subset he (hu.trans (Finset.erase_subset _ _)),
      p.trans q,hp.prepend hne' hq hx⟩

/-- 从任意非空闭支撑中抽出一个非空简单圈，长度按边逐项相加。 -/
theorem peel (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (hne : s.Nonempty) (h : flux D s = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ c : SimplePolygon X,
      edge F₂ c.path.toContinuousMap = chain D t ∧ c.path.length = total D t := by
  obtain ⟨e,he⟩ := hne
  have hf := first hr hd e
  have h' : flux D s = atom (D.pos (D.graph.src e)) - atom (D.pos (D.graph.src e)) := by
    rw [h,sub_self]
  obtain ⟨t,ht,q,hq⟩ := find_arc hr hd hf.ne.symm (drop_first hf he h')
  have hne' : e ∉ t := fun he' => Finset.notMem_erase _ _ (ht he')
  exact ⟨insert e t,Finset.insert_subset he (ht.trans (Finset.erase_subset _ _)),
    Finset.insert_nonempty _ _,hf.close hne' hq⟩

/-- 不同圈之间允许公共顶点。每条保留边只用一次，所以长度等于支撑总长。 -/
theorem decompose (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (h : flux D s = 0) :
    ∃ (n : ℕ) (c : Fin n → SimplePolygon X),
      (∑ i, edge F₂ (c i).path.toContinuousMap) = chain D s ∧
      ∑ i, (c i).path.length = total D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0,Fin.elim0,by simp [chain],by simp [total]⟩
    obtain ⟨t,ht,ht',c,hc,hl⟩ := peel hr hd hn h
    have hz : flux D t = 0 := by
      rw [flux,← hc,endpoints_edge,sub_self]
    have hrest : flux D (s \ t) = 0 := by
      rw [flux_apply,Finset.sum_sdiff_eq_sub ht,← flux_apply,← flux_apply,h,hz,sub_zero]
    obtain ⟨n,u,hu,hu'⟩ := ih _ (Finset.sdiff_ssubset ht ht') hrest
    refine ⟨n+1,Fin.cons c u,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      change edge F₂ c.path.toContinuousMap + (∑ i, edge F₂ (u i).path.toContinuousMap) = _
      rw [hc,hu,add_comm]
      exact Finset.sum_sdiff ht
    rw [Fin.sum_univ_succ]
    change c.path.length + (∑ i, (u i).path.length) = _
    rw [hl,hu',add_comm]
    exact Finset.sum_sdiff ht

variable [Fintype E]

/-- 一个模二系数只能为零或一，故闭链的支撑直接给出圈分解，
    不需要将其提升为有向整数流。 -/
theorem of_chain (hr : Geometric.Regular D) (hd : ∀ e, Minimizing (D.path e))
    (z : H1 F₂ X) (hz : z.val ∈ LinearMap.range (D.graph.pathMap F₂ D.pos D.path)) :
    ∃ (n : ℕ) (c : Fin n → SimplePolygon X),
      (∑ i, loopClass F₂ (c i).path) = z ∧
      ∑ i, (c i).path.length ≤ ∑ e, (D.path e).length := by
  obtain ⟨f,hf⟩ := hz
  let s := Finset.univ.filter fun e => f e = 1
  have he : chain D s = z.val := by
    rw [← hf,Multi.pathMap_apply,chain,Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rcases (show ∀ t : F₂, t = 0 ∨ t = 1 by decide) (f e) with h | h <;> simp [h]
  have h : flux D s = 0 := by
    rw [flux,he]
    exact LinearMap.mem_ker.mp (by rw [ker_endpoints]; exact z.property)
  obtain ⟨n,c,hc,hl⟩ := decompose hr hd h
  refine ⟨n,c,?_,?_⟩
  · apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hc.trans he
  rw [hl,total]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)

end Trails


/-! ## 在任意开集内作多边形替换 -/

section Local

/-- 只在一个紧集上统一半径，环境空间可以不紧。开集内的同调因此没有
    被误换成整张曲面的同调。 -/
theorem small_loops_on [ChartedSpace Plane X] {K : Set X} (hk : IsCompact K) :
    ∃ r > 0, ∀ x ∈ K, ∀ p : Path x x, p.length < ENNReal.ofReal r →
      loopClass F₂ p = 0 := by
  let e := chartAt Plane (M := X)
  have rad (x : X) : ∃ r > 0, Metric.ball (e x x) r ⊆ (e x).target :=
    Metric.isOpen_iff.mp (e x).open_target _ ((e x).map_source (mem_chart_source Plane x))
  choose r hr hsub using rad
  let U (x : X) := (e x).source ∩ e x ⁻¹' Metric.ball (e x x) (r x)
  have ho (x : X) : IsOpen (U x) := (e x).isOpen_inter_preimage Metric.isOpen_ball
  have cov : K ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_chart_source Plane x,Metric.mem_ball_self (hr x)⟩
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hk ho cov
  refine ⟨δ,hδ,?_⟩
  intro x hx p hp
  obtain ⟨y,hy⟩ := h x hx
  apply vanish_in_chart F₂ (e y) (convex_ball _ _) (hsub y) p
  intro t
  apply hy
  have he := (on_path_edist p t 0).trans_lt hp
  rw [p.source,edist_dist] at he
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp he

/-- 非分支条件传给带诱导距离的任意子空间。 -/
theorem nonBranching_subtype (nb : NonBranching X) (U : Set X) : NonBranching (↥U) := by
  intro x a ha
  obtain ⟨r,hr,h⟩ := nb x.val a.val ha
  exact ⟨r,hr,fun b c hb hbc hab hac => Subtype.ext (h b.val c.val hb hbc hab hac)⟩

/-- 在开集内一条给定曲线的紧像上，充分近的两点可在开集中连以
    相对于原度量最短的弧。无需开集本身完备或测地凸。 -/
theorem short_in_open [CompactSpace X] (hi : Intrinsic X) {U : Set X} (hu : IsOpen U)
    {K : Set (↥U)} (hk : IsCompact K) :
    ∃ r > 0, ∀ x ∈ K, ∀ y : ↥U, dist x y < r →
      ∃ q : Path x y, Minimizing q := by
  have hsub : (Subtype.val '' K : Set X) ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨r,hr,h⟩ := (hk.image continuous_subtypeVal).exists_thickening_subset_open hu hsub
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  obtain ⟨q,hq⟩ := exists_minimizing hi x.val y.val
  have hqU (t : I) : q t ∈ U := by
    apply h
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.val,⟨x,hx,rfl⟩,?_⟩
    rw [dist_comm]
    exact lt_of_le_of_lt (by linarith [hq.between t,dist_nonneg (x := q t) (y := y.val)] :
      dist x.val (q t) ≤ dist x.val y.val) hy
  let Q : Path x y := ⟨⟨fun t => ⟨q t,hqU t⟩,q.continuous.subtype_mk hqU⟩,
    Subtype.ext q.source,Subtype.ext q.target⟩
  exact ⟨Q,fun s t => hq s t⟩

/-- 有限次、按时间递增的细分，并按每一段的实际长度检验网格宽度。 -/
theorem fine_partition {p : Path x y} (hp : p.length ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (t : ℕ → I), t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ i < n, (p.subpath (t i) (t (i+1))).length < ENNReal.ofReal r := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (elapsed_continuous hp)) r hr
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let n := m + 1
  let t (i : ℕ) : I := Set.projIcc 0 1 zero_le_one ((i:ℝ)/n)
  have hpos : (0:ℝ) < n := by unfold n; positivity
  have te (i : ℕ) (h : i ≤ n) : (t i : ℝ) = (i:ℝ)/n := by
    have hu' : (i:ℝ)/n ∈ Icc 0 1 := ⟨by positivity,(div_le_one hpos).mpr (by exact_mod_cast h)⟩
    simp only [t,Set.projIcc_of_mem _ hu']
  refine ⟨n,t,Subtype.ext (show (t 0 : ℝ) = 0 by rw [te 0 (Nat.zero_le _),Nat.cast_zero,zero_div]),
    Subtype.ext (show (t n : ℝ) = 1 by rw [te n le_rfl,div_self hpos.ne']),?_,?_⟩
  · intro i j hij
    exact Set.monotone_projIcc zero_le_one (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hij) hpos.le)
  intro i hi
  rw [subpath_length_eq hp,ENNReal.ofReal_lt_ofReal_iff hr,← Real.dist_eq]
  apply hu
  rw [Subtype.dist_eq,Real.dist_eq,te (i+1) hi,te i hi.le,← sub_div,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos (by positivity)]
  simpa [n] using hm

end Local


section PolygonalApproximation

/-- 时间细分带来的两个恒等式，左边保留所有重数。 -/
lemma partition_sums (p : Path x y) (n : ℕ) (t : ℕ → I)
    (h₀ : t 0 = 0) (h₁ : t n = 1) (ht : Monotone t) :
    (∑ i : Fin n, edge F₂ (p.subpath (t i) (t (i.val+1))).toContinuousMap) =
      edge F₂ p.toContinuousMap ∧
    (∑ i : Fin n, (p.subpath (t i) (t (i.val+1))).length) = p.length := by
  let f := fun i => edge F₂ (p.subpath (t i) (t (i+1))).toContinuousMap
  let g := fun i => (p.subpath (t i) (t (i+1))).length
  have he (k : ℕ) : (∑ i ∈ Finset.range k, f i) = edge F₂ (p.subpath 0 (t k)).toContinuousMap ∧
      (∑ i ∈ Finset.range k, g i) = (p.subpath 0 (t k)).length := by
    induction k with
    | zero =>
      rw [h₀,Path.subpath_self,Finset.sum_range_zero,Finset.sum_range_zero,Path.length_refl]
      exact ⟨(constant_edge F₂ _).symm,rfl⟩
    | succ k ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2]
      exact ⟨split_path F₂ p _ _ _,subpath_add p (show (0:I) ≤ t k from
        unitInterval.nonneg _) (ht (Nat.le_succ _))⟩
  have h := he n
  rw [h₁,Path.subpath_zero_one,← Fin.sum_univ_eq_sum_range f,
    ← Fin.sum_univ_eq_sum_range g] at h
  exact h

/-- 开集只需在原路径的紧像附近有短距离极小弧。
    同调类在 X 中计算，以下应用时 X 将直接取为给定开集。 -/
theorem polygonal_resolution [ChartedSpace Plane X] (nb : NonBranching X)
    (p : Path x x) (hp : p.length ≠ ⊤)
    (hgeo : ∃ r > 0, ∀ a ∈ range p, ∀ b : X, dist a b < r →
      ∃ q : Path a b, Minimizing q) :
    ∃ (n : ℕ) (c : Fin n → SimplePolygon X),
      (∑ i, loopClass F₂ (c i).path) = loopClass F₂ p ∧
      (∑ i, (c i).path.length) ≤ p.length := by
  obtain ⟨ρ,hρ,hnull⟩ := small_loops_on (isCompact_range p.continuous)
  obtain ⟨r,hr,hshort⟩ := hgeo
  obtain ⟨n,t,h₀,h₁,ht,hfine⟩ := fine_partition hp (lt_min hr (show 0 < ρ/2 by positivity))
  let a (i : Fin n) := p (t i)
  let b (i : Fin n) := p (t (i.val+1))
  let u (i : Fin n) : Path (a i) (b i) := p.subpath (t i) (t (i.val+1))
  have hd (i : Fin n) : dist (a i) (b i) < r :=
    (dist_lt_of_length_lt (p := u i) (hfine i i.isLt)).trans_le (min_le_left _ _)
  choose q hq using fun i => hshort (a i) (mem_range_self _) (b i) (hd i)
  have hle (i : Fin n) : (q i).length ≤ (u i).length := by
    rw [(hq i).length]
    exact (u i).edist_le_length
  have eq (i : Fin n) :
      edge F₂ (u i).toContinuousMap = edge F₂ (q i).toContinuousMap := by
    have hu : (u i).length < ENNReal.ofReal (ρ/2) :=
      (hfine i i.isLt).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have hm : ((u i).trans (q i).symm).length < ENNReal.ofReal ρ := by
      rw [Path.length_trans,Path.length_symm]
      have hlt := ENNReal.add_lt_add hu ((hle i).trans_lt hu)
      rwa [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at hlt
    have he := congrArg Subtype.val (hnull (a i) (mem_range_self _) _ hm)
    change edge F₂ ((u i).trans (q i).symm).toContinuousMap = 0 at he
    rw [Singular.join,reverse,← sub_eq_add_neg] at he
    exact sub_eq_zero.mp he
  obtain ⟨hc,hl⟩ := partition_sums p n t h₀ h₁ ht
  obtain ⟨S⟩ := subdivide q nb hq
  have mem : (loopClass F₂ p).val ∈
      LinearMap.range (S.drawing.graph.pathMap F₂ S.drawing.pos S.drawing.path) := by
    change edge F₂ p.toContinuousMap ∈ _
    rw [← hc]
    apply Submodule.sum_mem
    intro i _
    exact (eq i).symm ▸ S.edge_mem F₂ i (hq i)
  obtain ⟨m,c,hc',hl'⟩ := Trails.of_chain S.regular S.shortest (loopClass F₂ p) mem
  exact ⟨m,c,hc',hl'.trans ((S.sum_le hq).trans
    ((Finset.sum_le_sum fun i _ => hle i).trans_eq hl))⟩

/-- 展开稿引理 11 的多边形部分。所有简单圈留在 U 内，类在 H₁(U;F₂)
    中精确相加，总长不超过原长。仍须把有限个拐角光滑化才是原文的最后结论。 -/
theorem simple_polygons [CompactSpace X] [ChartedSpace Plane X]
    (hi : Intrinsic X) (nb : NonBranching X) {U : Set X} (hu : IsOpen U)
    {v : ↥U} (p : Path v v) (hp : p.length ≠ ⊤) :
    ∃ (n : ℕ) (c : Fin n → SimplePolygon (↥U)),
      (∑ i, loopClass F₂ (c i).path) = loopClass F₂ p ∧
      (∑ i, (c i).path.length) ≤ p.length := by
  let _ : ChartedSpace Plane (↥U) :=
    TopologicalSpace.Opens.instChartedSpace (H := Plane) (⟨U,hu⟩ : TopologicalSpace.Opens X)
  exact polygonal_resolution (nonBranching_subtype nb U) p hp
    (short_in_open hi hu (isCompact_range p.continuous))

section Surface
open scoped Bundle ContDiff
open Manifold Bundle
local notation "J₀" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace Plane M]
    [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

theorem surface_simple_polygons (h : Pair.DiagonalC2 M)
    {U : Set M} (hu : IsOpen U) {v : ↥U} (p : Path v v) (hp : p.length ≠ ⊤) :
    ∃ (n : ℕ) (c : Fin n → SimplePolygon (↥U)),
      (∑ i, loopClass F₂ (c i).path) = loopClass F₂ p ∧
      (∑ i, (c i).path.length) ≤ p.length :=
  simple_polygons riemannian_intrinsic (surface_nonBranching h) hu p hp

end Surface
end PolygonalApproximation


/-! ## 一端出发的测地射线与顶点的星形邻域

非分支论证只需要比较相同距离的出射点。下面还要把所有出射点同时
直线化。关键是对从 x 到 q 的最短弧上的点 p 只变动 x，保持 p、q
不动。这样在弧的端点也能取变分，不需要先把最短弧延伸过该点。 -/

namespace Radial
open BKP.Pair

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- 在最短弧上 t 比例处，一端变分的径向坐标恰好按 t 缩放。 -/
lemma momentum_ratio {V : T → X} {u p q : T} {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
    (hp : dist (V u) (V p) = t * dist (V u) (V q))
    (hq : dist (V p) (V q) = (1-t) * dist (V u) (V q))
    (dp : DifferentiableAt ℝ (squareDistance V) (u,p))
    (dq : DifferentiableAt ℝ (squareDistance V) (u,q)) :
    radialMap V u p = t • radialMap V u q := by
  have hmin : IsLocalMin (fun a => dist (V a) (V p) ^ 2 - t * dist (V a) (V q) ^ 2) u := by
    apply Eventually.of_forall
    intro a
    have he := dist_triangle (V a) (V p) (V q)
    rw [hq] at he
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg he 2) ht.1
    have hg := mul_nonneg (sub_nonneg.mpr ht.2)
      (sq_nonneg (dist (V a) (V p) - t * dist (V u) (V q)))
    change dist (V u) (V p) ^ 2 - t * dist (V u) (V q) ^ 2 ≤ _
    rw [hp]
    nlinarith only [hs,hg]
  apply sub_eq_zero.mp
  exact hmin.hasFDerivAt_eq_zero ((momentum_deriv dp).sub ((momentum_deriv dq).const_smul t))

/-- P 与 Q 是切空间中的坐标变换及局部逆。二者在中心的导数均为恒等。
    直线化同时适用于任意多条最短弧。 -/
structure Chart (D : X → T) (x : X) where
  P : T → T
  Q : T → T
  zero : P (D x) = 0
  back : Q 0 = D x
  dP : HasFDerivAt P (ContinuousLinearMap.id ℝ T) (D x)
  dQ : HasFDerivAt Q (ContinuousLinearMap.id ℝ T) 0
  r : ℝ
  positive : 0 < r
  inverse : ∀ a, dist x a < r → Q (P (D a)) = D a
  inj : ∀ a b, dist x a < r → dist x b < r → P (D a) = P (D b) → a = b
  ratio : ∀ a b, dist x a < r → dist x b < r → ∀ t ∈ Icc (0:ℝ) 1,
    dist x a = t * dist x b → dist a b = (1-t) * dist x b → P (D a) = t • P (D b)

variable {D : X → T} {V : T → X}

theorem chart_exists [FiniteDimensional ℝ T] (h : SmoothSquare D V x) (hl : LocalLower D x) :
    Nonempty (Chart D x) := by
  have h₀ : V (D x) = x := h.left.self_of_nhds
  obtain ⟨r,hr,hb⟩ := hl 2 one_lt_two
  have hlow : ∀ᶠ z in 𝓝 (D x), dist z (D x) ≤ 2 * dist (V z) (V (D x)) := by
    have hnb : Metric.ball x r ∈ 𝓝 (V (D x)) := by rw [h₀]; exact Metric.ball_mem_nhds x hr
    filter_upwards [h.back.preimage_mem_nhds hnb,h.right] with z hz he
    have hb' := hb (V z) x hz (by simpa)
    rw [he] at hb'
    rwa [h₀]
  obtain ⟨W,hW⟩ := adapted_map h.smooth hlow
  let _ : CompleteSpace T := FiniteDimensional.completeSpace ℝ T
  let P : T → T := W ∘ radialMap V (D x)
  let Q := hW.localInverse P (ContinuousLinearEquiv.refl ℝ T) (D x)
  have hP : P (D x) = 0 := by simp [P,radialMap,momentum_self]
  have ht : Tendsto (fun z => (D x, D z)) (𝓝 x) (𝓝 (D x,D x)) :=
    tendsto_const_nhds.prodMk_nhds h.chart.tendsto
  have good : ∀ᶠ z in 𝓝 x, V (D z) = z ∧ Q (P (D z)) = D z ∧
      DifferentiableAt ℝ (squareDistance V) (D x,D z) := by
    filter_upwards [h.left,h.chart.tendsto.eventually hW.eventually_left_inverse,
      ht.eventually (h.smooth.eventually (by norm_num))] with z hz hz' hd
    exact ⟨hz,hz',hd.differentiableAt (by norm_num)⟩
  obtain ⟨ρ,hρ,he⟩ := Metric.eventually_nhds_iff.mp good
  have aux (z : X) (hz : dist x z < ρ) := he (show dist z x < ρ by rwa [dist_comm])
  refine ⟨⟨P,Q,hP,?_,hW.hasFDerivAt,?_,ρ,hρ,fun a ha => (aux a ha).2.1,?_,?_⟩⟩
  · rw [← hP]
    exact good.self_of_nhds.2.1
  · rw [← hP]
    exact hW.to_localInverse.hasFDerivAt
  · intro a b ha hb' h'
    obtain ⟨ea,ia,_⟩ := aux a ha
    obtain ⟨eb,ib,_⟩ := aux b hb'
    exact ea.symm.trans ((congrArg V (ia.symm.trans ((congrArg Q h').trans ib))).trans eb)
  intro a b ha hb' t h₁ h₂ h₃
  obtain ⟨ea,_,da⟩ := aux a ha
  obtain ⟨eb,_,db⟩ := aux b hb'
  have hratio := momentum_ratio h₁ (by rwa [h₀,ea,eb]) (by rwa [h₀,ea,eb]) da db
  simp only [P,Function.comp_apply,hratio,map_smul]

end Radial


namespace Radial
open Pair

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {D : X → T}

/-- 出射弧的真实弧长时间，在有效区间外常值延拓。 -/
def march (p : Path x y) (s : ℝ) : X := p.extend (s / dist x y)

variable {p : Path x y} {s t : ℝ}

lemma march_time (p : Path x y) (hs : 0 < s) (hs' : s < dist x y) :
    ∃ i ∈ Ioo (0:I) 1, (i:ℝ) = s / dist x y ∧ march p s = p i := by
  have hd := hs.trans hs'
  have h₀ := div_pos hs hd
  have h₁ := (div_lt_one hd).mpr hs'
  let i : I := ⟨_,h₀.le,h₁.le⟩
  exact ⟨i,⟨h₀,h₁⟩,rfl,p.extend_apply i.property⟩

lemma dist_march (hp : Minimizing p) (hs : 0 < s) (hs' : s < dist x y) :
    dist x (march p s) = s := by
  obtain ⟨i,_,hi,he⟩ := march_time p hs hs'
  rw [he,hp.source,hi,mul_div_cancel₀ _ (hs.trans hs').ne']

lemma march_between (hp : Minimizing p) (hs : 0 < s) (hst : s ≤ t) (ht : t < dist x y) :
    dist (march p s) (march p t) = t-s := by
  obtain ⟨i,_,hi,ei⟩ := march_time p hs (hst.trans_lt ht)
  obtain ⟨j,_,hj,ej⟩ := march_time p (hs.trans_le hst) ht
  have hd := (hs.trans_le hst).trans ht
  rw [ei,ej,hp,Subtype.dist_eq,Real.dist_eq,hi,hj,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hst hd.le)),
    ← sub_div,mul_div_cancel₀ _ hd.ne']

/-- 直线化的有效半径是同一个，直至碰到弧的终点或离开该球为止。 -/
def Shot (C : Chart D x) (p : Path x y) (v : T) : Prop :=
  ∀ t : ℝ, 0 < t → t < min C.r (dist x y) → C.P (D (march p t)) = t • v

variable {C : Chart D x} {v : T}

lemma shoot (C : Chart D x) (hp : Minimizing p) (he : x ≠ y) :
    ∃ v : T, Shot C p v := by
  have hpos := lt_min C.positive (dist_pos.mpr he)
  obtain ⟨s,hs,hs'⟩ := exists_between hpos
  let f := fun t => C.P (D (march p t))
  have rel (u w : ℝ) (hu : 0 < u) (huw : u ≤ w) (hw : w < min C.r (dist x y)) :
      f u = (u/w) • f w := by
    have hw' := hu.trans_le huw
    have hc := lt_min_iff.mp hw
    have du := dist_march hp hu (huw.trans_lt hc.2)
    have dw := dist_march hp hw' hc.2
    apply C.ratio _ _ (du.trans_lt (huw.trans_lt hc.1)) (dw.trans_lt hc.1)
      _ ⟨(div_pos hu hw').le,(div_le_one hw').mpr huw⟩
    · rw [du,dw,div_mul_cancel₀ _ hw'.ne']
    rw [march_between hp hu huw hc.2,dw,sub_mul,div_mul_cancel₀ _ hw'.ne',one_mul]
  refine ⟨s⁻¹ • f s,?_⟩
  intro t ht ht'
  change f t = _
  rw [smul_smul,← div_eq_mul_inv]
  rcases le_total t s with he' | he'
  · exact rel _ _ ht he' hs'
  rw [rel s t hs he' ht',smul_smul,div_mul_div_cancel₀ hs.ne',div_self ht.ne',one_smul]

lemma Shot.deriv (h : Shot C p v) (hp : Minimizing p) (he : x ≠ y) :
    HasDerivWithinAt (D ∘ march p) v (Ioi (0:ℝ)) 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have dh : HasFDerivAt C.Q (ContinuousLinearMap.id ℝ T) ((0:ℝ) • v) := by simpa using C.dQ
  have hd := dh.comp_hasDerivAt 0 hv
  change HasDerivAt (fun t : ℝ => C.Q (t • v)) v 0 at hd
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min C.r (dist x y) :=
      (eventually_lt_nhds (lt_min C.positive (dist_pos.mpr he))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₀,h₁] with t ht ht'
    obtain ⟨htr,htd⟩ := lt_min_iff.mp ht'
    change D (march p t) = C.Q (t • v)
    rw [← h t ht ht',C.inverse _ ((dist_march hp ht htd).trans_lt htr)]
  simp [march,C.back]

lemma Shot.unit (h : Shot C p v) (hp : Minimizing p) (he : x ≠ y)
    (hu : LocalUpper D x) (hl : LocalLower D x) : ‖v‖ = 1 := by
  have bnd (ε : ℝ) (hε : 0 < ε) :
      1 ≤ (1+ε) * (‖v‖ + ε) ∧ ‖v‖ ≤ 1 + ε + ε := by
    have hk : 1 < 1 + ε := by linarith
    obtain ⟨a,ha,ha'⟩ := hu _ hk
    obtain ⟨b,hb,hb'⟩ := hl _ hk
    have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min (min a b) (dist x y) :=
      (eventually_lt_nhds (lt_min (lt_min ha hb) (dist_pos.mpr he))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,ht',ht''⟩ := (h₀.and (h₁.and ((h.deriv hp he).isLittleO.def hε))).exists
    obtain ⟨htb,htd⟩ := lt_min_iff.mp ht'
    obtain ⟨hta,htb⟩ := lt_min_iff.mp htb
    have d : dist (march p t) x = t := (dist_comm _ _).trans (dist_march hp ht htd)
    have up := ha' _ _ (d.trans_lt hta) (show dist x x < a by simpa)
    have lo := hb' _ _ (d.trans_lt htb) (show dist x x < b by simpa)
    rw [d,dist_eq_norm] at up lo
    have hz : march p 0 = x := by simp [march]
    simp only [Function.comp_apply,hz,sub_zero,Real.norm_eq_abs,abs_of_pos ht] at ht''
    have hn := abs_norm_sub_norm_le (D (march p t) - D x) (t • v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hn
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hn.trans ht'')
    constructor
    · apply le_of_mul_le_mul_right _ ht
      linarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1 + ε by linarith)]
    · apply le_of_mul_le_mul_right _ ht
      linarith
  apply le_antisymm
  · by_contra! hg
    linarith [(bnd ((‖v‖-1)/4) (by linarith)).2]
  · by_contra! hg
    nlinarith [(bnd ((1-‖v‖)/4) (by linarith)).1,sq_nonneg (1 - ‖v‖)]

end Radial


namespace Radial
open Pair

variable {T V E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : X → T} {B : Drawing X V E}

/-- 在 x 处的半边用经过该顶点的边作标签。非退化最短边不可能是自环。 -/
abbrev Incident (B : Drawing X V E) (x : X) := {e : E // x ∈ range (B.path e)}

theorem outgoing (hr : Geometric.Regular B) (hd : ∀ e, Minimizing (B.path e))
    (hx : x ∈ range B.pos) (i : Incident B x) :
    ∃ y, ∃ p : Path x y, Trails.First B i.val p := by
  obtain ⟨e,hi⟩ := i
  rcases Trails.endpoint hr hi hx with he | he
  · subst x
    exact ⟨_,_,Trails.first hr hd e⟩
  subst x
  exact ⟨_,_,(Trails.first hr hd e).reverse⟩

/-- 从有限性得到一个只看见所选顶点及关联边的小球。 -/
lemma isolate [Finite V] [Finite E] (B : Drawing X V E) (x : X) :
    ∃ r > 0, (∀ y ∈ range B.pos, y ≠ x → r ≤ dist x y) ∧
      ∀ e, ∀ y ∈ range (B.path e), dist x y < r → x ∈ range (B.path e) := by
  let K := (range B.pos \ {x}) ∪ ⋃ e : {e // x ∉ range (B.path e)}, range (B.path e.val)
  have hK : IsClosed K := ((finite_range _).sdiff).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_range (B.path i.val).continuous).isClosed)
  have hx : x ∈ Kᶜ := by
    rintro (⟨_,hx⟩ | hx)
    · exact hx rfl
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.property hi
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hK.isOpen_compl _ hx
  refine ⟨r,hr,?_,?_⟩
  · intro y hy hne
    by_contra! he
    exact h (show y ∈ Metric.ball x r by rwa [Metric.mem_ball,dist_comm]) (.inl ⟨hy,hne⟩)
  intro e y hy he
  by_contra hn
  exact h (show y ∈ Metric.ball x r by rwa [Metric.mem_ball,dist_comm])
    (.inr (mem_iUnion.mpr ⟨⟨e,hn⟩,hy⟩))

/-- 顶点星形邻域。关联边的标签映到互异的单位切向量。每一条开射线的
    参数是真弧长，而非不确定的比例。最后的集合等式还排除了其他边的干扰。 -/
structure Star (B : Drawing X V E) (D : X → T) (x : X) where
  chart : Chart D x
  r : ℝ
  positive : 0 < r
  radius : r ≤ chart.r
  dir : Incident B x → T
  unit : ∀ i, ‖dir i‖ = 1
  distinct : Function.Injective dir
  tangent : ∀ i, ∃ y, ∃ p : Path x y, Trails.First B i.val p ∧
    HasDerivWithinAt (D ∘ march p) (dir i) (Ioi (0:ℝ)) 0
  rays : ∀ i : Incident B x, ∀ y : X, dist x y < r →
    (y ∈ range (B.path i.val) ↔ chart.P (D y) = dist x y • dir i)
  filled : ∀ (i : Incident B x) (t : ℝ), 0 < t → t < r →
    ∃ y ∈ range (B.path i.val), dist x y = t ∧ chart.P (D y) = t • dir i
  support : ∀ y : X, dist x y < r →
    (y ∈ range B.pos ∪ ⋃ e, range (B.path e) ↔
      y = x ∨ ∃ i, chart.P (D y) = dist x y • dir i)

theorem star [Finite V] [Finite E] (hr : Geometric.Regular B)
    (hd : ∀ e, Minimizing (B.path e)) (hx : x ∈ range B.pos)
    (C : Chart D x) (hu : LocalUpper D x) (hl : LocalLower D x) :
    Nonempty (Star B D x) := by
  obtain ⟨δ,hδ,hv,ha⟩ := isolate B x
  let r := min C.r δ
  have hpos := lt_min C.positive hδ
  have hr₁ : r ≤ C.r := min_le_left _ _
  have hr₂ : r ≤ δ := min_le_right _ _
  choose y p hf using outgoing hr hd hx
  choose v hs using fun i => shoot C (hf i).min (hf i).ne
  have hlen (i : Incident B x) : r ≤ min C.r (dist x (y i)) :=
    le_min hr₁ (hr₂.trans (hv _ (hf i).stop (hf i).ne.symm))
  have shot (i : Incident B x) (t : ℝ) (ht : 0 < t) (ht' : t < r) :
      ∃ w ∈ range (B.path i.val), dist x w = t ∧ C.P (D w) = t • v i := by
    have ht'' := ht'.trans_le (hlen i)
    have hty := (lt_min_iff.mp ht'').2
    obtain ⟨u,_,_,he⟩ := march_time (p i) ht hty
    refine ⟨_,?_,dist_march (hf i).min ht hty,hs i t ht ht''⟩
    rw [← (hf i).image,he]
    exact mem_range_self _
  have heq (i : Incident B x) (w : X) (hw : dist x w < r) :
      w ∈ range (B.path i.val) ↔ C.P (D w) = dist x w • v i := by
    rcases (dist_nonneg : 0 ≤ dist x w).eq_or_lt with hz | hz
    · have ew := dist_eq_zero.mp hz.symm
      subst w
      rw [C.zero,dist_self,zero_smul]
      exact iff_of_true i.property rfl
    obtain ⟨z,hz',hdz,hpz⟩ := shot i _ hz hw
    constructor
    · intro hw'
      rw [← (hf i).image] at hw' hz'
      obtain ⟨u,hu⟩ := hw'
      obtain ⟨s,hs⟩ := hz'
      have eq : dist x (p i s) = dist x (p i u) := by rw [hs,hu,hdz]
      rw [(hf i).min.source,(hf i).min.source] at eq
      have he : s = u := Subtype.ext (mul_left_cancel₀ (dist_pos.mpr (hf i).ne).ne' eq)
      have hzw : z = w := hs.symm.trans ((congrArg (p i) he).trans hu)
      rw [← hzw] at hdz hpz ⊢
      exact hpz
    intro hpw
    exact (C.inj z w (hdz.trans_lt (hw.trans_le hr₁)) (hw.trans_le hr₁)
      (hpz.trans hpw.symm)) ▸ hz'
  refine ⟨⟨C,r,hpos,hr₁,v,fun i => (hs i).unit (hf i).min (hf i).ne hu hl,?_,
    fun i => ⟨_,_,hf i,(hs i).deriv (hf i).min (hf i).ne⟩,heq,shot,?_⟩⟩
  · intro i j hij
    obtain ⟨t,ht,ht'⟩ := exists_between hpos
    obtain ⟨w,hw,hdw,hpw⟩ := shot i t ht ht'
    have hw' : w ∈ range (B.path j.val) := (heq j _ (hdw.trans_lt ht')).mpr
      (by rw [hpw,hij,hdw])
    apply Subtype.ext
    by_contra hn
    have hxw := dist_pos.mp (ht.trans_eq hdw.symm)
    exact (hdw.trans_lt (ht'.trans_le hr₂)).not_ge (hv w (B.meet _ _ hn ⟨hw,hw'⟩) hxw.symm)
  intro w hw
  constructor
  · rintro (hw' | hw')
    · exact .inl (by_contra fun hn => (hw.trans_le hr₂).not_ge (hv w hw' hn))
    obtain ⟨e,he⟩ := mem_iUnion.mp hw'
    let i : Incident B x := ⟨e,ha e w he (hw.trans_le hr₂)⟩
    exact .inr ⟨i,(heq i w hw).mp he⟩
  rintro (rfl | ⟨i,hi⟩)
  · exact .inl hx
  exact .inr (mem_iUnion.mpr ⟨i.val,(heq i w hw).mpr hi⟩)

section Surface
open scoped Bundle ContDiff
open Manifold Bundle
local notation "J₀" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

/-- 光滑曲面上的真实切平面版本。这里不借助图的补域信息或一般位置扰动。 -/
theorem surface_star [Finite V] [Finite E] (h : DiagonalC2 M) {B : Drawing M V E}
    (hr : Geometric.Regular B) (hd : ∀ e, Minimizing (B.path e))
    (x : M) (hx : x ∈ range B.pos) :
    Nonempty (Star B (tangentCoordinates x) x) := by
  let _ := continuous_tensor (M := M)
  obtain ⟨V,hV⟩ := h.in_tangent_chart x
  obtain ⟨C⟩ := chart_exists hV (local_lower x)
  exact star hr hd hx C (local_upper x) (local_lower x)

end Surface
end Radial

end BKP.Segments
