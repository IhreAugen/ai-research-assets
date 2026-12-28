module
public import BKP.Pair
public import BKP.Area
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# 相交对的局部黎曼几何

本文件给出两条证明 Pair.lean 的局部两分性 GermLaw 的途径。
定理 local_upper 和 local_lower 给出任意连续黎曼度量在中心点切空间坐标下
趋于一的双 Lipschitz 比较。取弧长时间，正反参数满足同一二阶方程时，
ODE 唯一性给出同初值的局部延伸。不同初始方向由 Pair.lean 给出严格缩角。
最终 pair_riemannian 仍显式要求几何交形式、主定理的短基，以及从局部
距离极小到经典测地线方程的 ChartEquation 接口。

另一路是 pair_of_diagonal。它把所有曲线的正则性和唯一性归约为一个标量
条件 DiagonalC2，即距离平方在对角线处为 C²。沿任意等距小弧，在一个
可动中间点对权重为两侧时间倒数的距离平方和取极小，所得偏导数随弧长
时间线性变化。径向坐标非退化性来自均值定理和局部双 Lipschitz 比较。
逆函数定理给出统一正规形，因而得到单位切向量及延伸唯一性。

两条路线各需上述一项局部输入。本文件未从光滑黎曼度量推导出该项，
也未建立模二交形式的存在性。最后的 oriented_pair_riemannian 把横截性
落实成切向量线性无关，并证明反向选择可以使唯一交点的局部符号为正。
-/

@[expose] public section
noncomputable section
open scoped ENNReal Topology
open Filter BKP.Singular
namespace BKP.Pair


section Circle
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 把参数接缝粘好，再从 s 出发按弧长时间沿 e=±1 的方向行走。 -/
def circle (c : ClosedGeodesic X) : AddCircle (1 : ℝ) → X :=
  AddCircle.liftIco 1 0 c.path.extend

def run (c : ClosedGeodesic X) (s : I) (e t : ℝ) : X :=
  circle c (((s : ℝ) + e*t/c.len : ℝ) : AddCircle (1 : ℝ))

lemma circle_continuous (c : ClosedGeodesic X) : Continuous (circle c) :=
  AddCircle.liftIco_zero_continuous
    (c.path.extend_zero.trans c.path.extend_one.symm) c.path.extend.continuous.continuousOn

lemma circle_eq (c : ClosedGeodesic X) (s : I) :
    circle c ((s : ℝ) : AddCircle (1 : ℝ)) = c.path s := by
  rcases lt_or_eq_of_le s.property.2 with h | h
  · exact (AddCircle.liftIco_zero_coe_apply (f := c.path.extend)
      ⟨s.property.1,h⟩).trans (c.path.extend_apply s.property)
  · have hs : s = 1 := Subtype.ext h
    rw [h,AddCircle.coe_period,hs,c.path.target]
    have h₀ := AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (x := 0)
      (f := c.path.extend) ⟨le_rfl,zero_lt_one⟩
    simpa [circle] using h₀.trans c.path.extend_zero

lemma circle_mem (c : ClosedGeodesic X) (z : AddCircle (1 : ℝ)) :
    circle c z ∈ Trace c := by
  unfold Trace
  rw [← c.path.extend_range]
  exact ⟨(AddCircle.equivIco (1 : ℝ) 0 z).val,rfl⟩

lemma run_continuous (c : ClosedGeodesic X) (s : I) (e : ℝ) :
    Continuous (run c s e) := by
  have h : Continuous (fun t : ℝ => (s : ℝ) + e*t/c.len) := by fun_prop
  exact (circle_continuous c).comp ((AddCircle.continuous_mk' 1).comp h)

@[simp] lemma run_zero (c : ClosedGeodesic X) (s : I) (e : ℝ) :
    run c s e 0 = c.path s := by simp [run,circle_eq]

lemma run_mem (c : ClosedGeodesic X) (s : I) (e t : ℝ) : run c s e t ∈ Trace c :=
  circle_mem c _

lemma run_path (c : ClosedGeodesic X) (s t : I) :
    run c s 1 (c.len * ((t : ℝ)-s)) = c.path t := by
  rw [run,one_mul,mul_div_cancel_left₀ _ c.len_pos.ne',add_sub_cancel,circle_eq]

lemma Simple.run_eq {c : ClosedGeodesic X} (hc : Simple c) {s u : I}
    (h : c.path s = c.path u) (e : ℝ) : run c s e = run c u e := by
  have param (r : I) : ∃ t : I, t ∈ Set.Ico 0 1 ∧ c.path r = c.path t ∧
      ((r : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rcases lt_or_eq_of_le r.property.2 with hr | hr
    · exact ⟨r,⟨r.property.1,hr⟩,rfl,rfl⟩
    · have he : r = 1 := Subtype.ext hr
      exact ⟨0,⟨le_rfl,zero_lt_one⟩,by rw [he,c.path.source,c.path.target],
        by rw [hr,AddCircle.coe_period]; simp⟩
  obtain ⟨s',hs',hs,hs₀⟩ := param s
  obtain ⟨u',hu',hu,hu₀⟩ := param u
  have e' := hc hs' hu' ((hs.symm.trans h).trans hu)
  funext t
  rw [run,run,AddCircle.coe_add,AddCircle.coe_add,hs₀,hu₀,e']

lemma direction_of_run {D : X → E} {c : ClosedGeodesic X}
    (hc : Simple c) (s : I) {v : E} (hv : ‖v‖ = 1)
    (h : HasDerivAt (D ∘ run c s 1) v 0) : Direction D (c.path s) c v := by
  refine ⟨hv,?_⟩
  intro u hu
  rw [hc.run_eq hu.symm] at h
  let f (t : ℝ) := c.len*(t-(u : ℝ))
  have h' : HasDerivAt f c.len (u : ℝ) := by
    simpa only [mul_one] using (((hasDerivAt_id' (u : ℝ)).sub_const (u : ℝ)).const_mul c.len)
  have g := h.scomp_of_eq (u : ℝ) h' (by simp [f])
  have ht (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (D ∘ c.path.extend) t = ((D ∘ run c u 1) ∘ f) t := by
    rw [Function.comp_apply,c.path.extend_apply ht,Function.comp_apply,Function.comp_apply]
    exact congrArg D (run_path c u ⟨t,ht⟩).symm
  exact g.hasDerivWithinAt.congr ht (ht _ u.property)

end Circle


/-- 固定中心坐标中的反向估计。 -/
def LocalLower {X E : Type*} [MetricSpace X] [MetricSpace E] (D : X → E) (x : X) : Prop :=
  ∀ K : ℝ, 1 < K → ∃ ρ : ℝ, 0 < ρ ∧ ∀ z w : X, dist z x < ρ → dist w x < ρ →
    dist (D z) (D w) ≤ K * dist z w


section UnitSpeed
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ClosedGeodesic X} {D : X → E} {x : X}

/-- 从局部距离公式检验弧长时间。遇到参数接缝时用同一点的参数 0。 -/
lemma right_speed (c : ClosedGeodesic X) (s : I) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (run c s 1 t) (c.path s) = t := by
  have aux (s : I) (hs : (s : ℝ) < 1) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (run c s 1 t) (c.path s) = t := by
    obtain ⟨δ,hδ,hmin⟩ := c.localMin
    have hsmall : Tendsto (fun t : ℝ => t/c.len) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).div_const c.len
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hp,hsmall.eventually_lt_const hδ,
      hsmall.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num),
      hsmall.eventually_lt_const (sub_pos.mpr hs)] with t ht htδ ht' hts
    have ha := div_pos ht c.len_pos
    let u : I := ⟨(s : ℝ)+t/c.len,by constructor <;> linarith [s.property.1]⟩
    have hu : circleGap u s = t/c.len := by
      unfold circleGap
      rw [show (u : ℝ)-s = t/c.len by dsimp [u]; ring, abs_of_pos ha]
      exact min_eq_left (by linarith)
    have h := hmin u s (hu.trans_lt htδ)
    have hr : run c s 1 t = c.path u := by
      rw [run,one_mul]
      exact circle_eq c u
    rw [hr,h,hu]
    exact mul_div_cancel₀ _ c.len_pos.ne'
  rcases lt_or_eq_of_le s.property.2 with hs | hs
  · exact aux s hs
  · have hs' : s = 1 := Subtype.ext hs
    have he : run c 1 1 = run c 0 1 := by
      funext t
      rw [run,run,show ((1 : I) : ℝ) = 1 by rfl,show ((0 : I) : ℝ) = 0 by rfl,
        AddCircle.coe_add,AddCircle.coe_period,zero_add,zero_add]
    rw [hs',he,c.path.target,← c.path.source]
    exact aux 0 zero_lt_one

/-- 局部度量双边比较和距离单位速推出解析导数的范数为一。 -/
lemma unit_of_run (hD : LocalUpper D x) (hD' : LocalLower D x)
    {s : I} (hs : c.path s = x) {v : E} (h : HasDerivAt (D ∘ run c s 1) v 0) :
    ‖v‖ = 1 := by
  have bound (K ε : ℝ) (hk : 1 < K) (he : 0 < ε) :
      1 ≤ K * (‖v‖ + ε) ∧ ‖v‖ ≤ K + ε := by
    obtain ⟨a,ha,hup⟩ := hD K hk
    obtain ⟨b,hb,hdown⟩ := hD' K hk
    have ht : Tendsto (run c s 1) (𝓝[>] 0) (𝓝 x) := by
      have hg := (run_continuous c s 1).continuousAt (x := (0 : ℝ)) |>.tendsto
      rw [run_zero,hs] at hg
      exact hg.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht₀,h₁,h₂,h₃⟩ := (hpos.and ((right_speed c s).and
      ((ht.eventually (Metric.ball_mem_nhds x (lt_min ha hb))).and
        ((h.isLittleO.def he).filter_mono nhdsWithin_le_nhds)))).exists
    rw [hs] at h₁
    obtain ⟨ha',hb'⟩ := lt_min_iff.mp (Metric.mem_ball.mp h₂)
    have hu := hup _ _ ha' (show dist x x < a by simpa)
    have hd := hdown _ _ hb' (show dist x x < b by simpa)
    rw [h₁,dist_eq_norm] at hu hd
    simp only [Function.comp_apply,run_zero,hs,sub_zero,Real.norm_eq_abs,abs_of_pos ht₀] at h₃
    have hn := abs_norm_sub_norm_le (D (run c s 1 t) - D x) (t • v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht₀] at hn
    obtain ⟨hl,hh⟩ := abs_le.mp (hn.trans h₃)
    constructor
    · apply le_of_mul_le_mul_right _ ht₀
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ K by linarith)]
    · apply le_of_mul_le_mul_right _ ht₀
      linarith
  apply le_antisymm
  · by_contra! h'
    have h₁ := (bound ((‖v‖+1)/2) ((‖v‖-1)/4) (by linarith) (by linarith)).2
    linarith
  · by_contra! h'
    have h₁ := (bound (1 + (1-‖v‖)/4) ((1-‖v‖)/4) (by linarith) (by linarith)).1
    nlinarith [sq_nonneg (1 - ‖v‖)]

end UnitSpeed


section Uniqueness
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : ClosedGeodesic X} {D : X → E} {x : X} {v w : E}

lemma Direction.unique (h : Direction D x c v) (h' : Direction D x c w)
    (hx : x ∈ Trace c) : v = w := by
  obtain ⟨s,rfl⟩ := hx
  have hd := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) _ s.property
  exact (smul_right_inj c.len_pos.ne').mp
    (((h.2 s rfl).derivWithin hd).symm.trans ((h'.2 s rfl).derivWithin hd))

/-- 在坐标片内，单位弧长参数曲线满足同一个二阶自治方程。
    局部 Lipschitz 性只要求在初值附近成立。 -/
def Solves (A : E × E → E) (q p : ℝ → E) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt q (p t) t ∧ HasDerivAt p (A (q t,p t)) t

/-- 初值相同则两解在某邻域相等。应用 Mathlib 的 ODE 唯一性到相空间。 -/
lemma Solves.same {A : E × E → E} {q p r u : ℝ → E}
    (hA : ContDiffAt ℝ 1 (fun z : E × E => (z.2,A z)) (q 0,p 0))
    (h : Solves A q p) (k : Solves A r u) (hq : q 0 = r 0) (hp : p 0 = u 0) :
    q =ᶠ[𝓝 0] r := by
  let f (t : ℝ) := (q t,p t)
  let g (t : ℝ) := (r t,u t)
  let F (z : E × E) := (z.2,A z)
  have hfg : f 0 = g 0 := Prod.ext hq hp
  obtain ⟨K,U,hU,hL⟩ := hA.exists_lipschitzOnWith
  have df : ∀ᶠ t in 𝓝 0, HasDerivAt f (F (f t)) t :=
    h.mono fun _ ht => ht.1.prodMk ht.2
  have dg : ∀ᶠ t in 𝓝 0, HasDerivAt g (F (g t)) t :=
    k.mono fun _ ht => ht.1.prodMk ht.2
  have he := ODE_solution_unique_of_eventually (K := K) (v := fun _ => F) (s := fun _ => U)
    (Eventually.of_forall fun _ => hL)
    (df.and (df.self_of_nhds.continuousAt.preimage_mem_nhds hU))
    (dg.and (dg.self_of_nhds.continuousAt.preimage_mem_nhds (hfg ▸ hU))) hfg
  exact he.mono fun _ ht => congrArg Prod.fst ht

lemma reflected {s : I} (h : HasDerivAt (D ∘ run c s 1) v 0) :
    HasDerivAt (D ∘ run c s (-1)) (-v) 0 := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have k := h.scomp_of_eq 0 hneg (by simp)
  have he : (D ∘ run c s 1) ∘ (fun t : ℝ => -t) = D ∘ run c s (-1) := by
    ext t
    simp [run]
  rwa [he,neg_one_smul] at k

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- 局部坐标相等推出原曲线在交点附近的迹包含。无需将基点选在参数内部。 -/
lemma run_germ {s t : I} {e : ℝ} (hc : Simple c) (hs : c.path s = x) (ht : d.path t = x)
    (hi : ∃ U ∈ 𝓝 x, Set.InjOn D U)
    (he : D ∘ run c s 1 =ᶠ[𝓝 0] D ∘ run d t e) :
    ∀ᶠ z in 𝓝 x, z ∈ Trace c → z ∈ Trace d := by
  obtain ⟨U,hU,hD⟩ := hi
  have he₀ : run c s 1 =ᶠ[𝓝 0] run d t e := by
    have h₁ : U ∈ 𝓝 (run c s 1 0) := by rwa [run_zero,hs]
    have h₂ : U ∈ 𝓝 (run d t e 0) := by rwa [run_zero,ht]
    filter_upwards [he,(run_continuous c s 1).continuousAt.preimage_mem_nhds h₁,
      (run_continuous d t e).continuousAt.preimage_mem_nhds h₂] with r heq hru hrv
    exact hD hru hrv heq
  apply on_trace_eventually
  intro u hu
  let a (z : I) := c.len * ((z : ℝ)-u)
  have ha : Tendsto a (𝓝 u) (𝓝 0) := by
    have h : Continuous a := by unfold a; fun_prop
    simpa [a] using h.continuousAt (x := u) |>.tendsto
  filter_upwards [ha.eventually he₀] with z hz
  rw [hc.run_eq (hs.trans hu.symm)] at hz
  rw [← run_path c u z]
  exact hz.symm ▸ run_mem d t e (a z)

/-- 坐标中测地线方程的接口。A 是加速度函数，正反向的参数都要求满足方程。
    这条条件不涉及不同曲线间的任何比较。 -/
def Equation (D : X → E) (x : X) : Prop :=
  ∃ A : E × E → E, (∀ v, ContDiffAt ℝ 1 (fun z : E × E => (z.2,A z)) (D x,v)) ∧
    ∀ c : ClosedGeodesic X, Simple c → ∀ s : I, c.path s = x →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ p : ℝ → E, ‖p 0‖ = 1 ∧
        Solves A (D ∘ run c s e) p

/-- 从测地线方程直接推出局部正则性和同切向量唯一性。
    反向的情形先把第二条曲线的时间参数取反。 -/
theorem Equation.initial_data (h : Equation D x)
    (hi : ∃ U ∈ 𝓝 x, Set.InjOn D U) : InitialData D x := by
  obtain ⟨A,hA,ode⟩ := h
  constructor
  · intro c hc hx
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨p,hp,h⟩ := ode c hc s rfl 1 (.inl rfl)
    exact ⟨p 0,direction_of_run hc s hp h.self_of_nhds.1⟩
  · intro c d hc hd hx v w hv hw he
    obtain ⟨s,hs⟩ := hx.1
    obtain ⟨t,ht⟩ := hx.2
    obtain ⟨p,hp,h⟩ := ode c hc s hs 1 (.inl rfl)
    obtain ⟨u,hu,k⟩ := ode d hd t ht 1 (.inl rfl)
    have he₁ := direction_of_run hc s hp h.self_of_nhds.1
    have he₂ := direction_of_run hd t hu k.self_of_nhds.1
    rw [hs] at he₁
    rw [ht] at he₂
    rw [hv.unique he₁ hx.1,hw.unique he₂ hx.2] at he
    have hA' : ContDiffAt ℝ 1 (fun z : E × E => (z.2,A z))
        ((D ∘ run c s 1) 0,p 0) := by simpa [hs] using hA (p 0)
    rcases he with he | he
    · exact run_germ hc hs ht hi (Solves.same hA' h k (by simp [hs,ht]) he)
    · obtain ⟨u',_,k'⟩ := ode d hd t ht (-1) (.inr rfl)
      have hr : -u 0 = u' 0 := (reflected k.self_of_nhds.1).unique k'.self_of_nhds.1
      exact run_germ hc hs ht hi (Solves.same hA' h k' (by simp [hs,ht]) (he.trans hr))

end Uniqueness


section Equation
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ClosedGeodesic X} {D : X → E} {x : X}

/-- 闭测地线与坐标中经典测地线方程的桥接条件。
    沿正向弧长参数，位置和速度满足 q'=p, p'=A(q,p)。
    只需在中心各初值处 C¹，且加速度关于速度是偶函数。 -/
def ChartEquation (D : X → E) (x : X) : Prop :=
  ∃ A : E × E → E,
    (∀ v, ContDiffAt ℝ 1 (fun z : E × E => (z.2,A z)) (D x,v)) ∧
    (∀ q p, A (q,-p) = A (q,p)) ∧
    ∀ c : ClosedGeodesic X, Simple c → ∀ s : I, c.path s = x →
      ∃ p : ℝ → E, Solves A (D ∘ run c s 1) p

lemma Solves.reverse {A : E × E → E} (heven : ∀ q p, A (q,-p) = A (q,p))
    {s : I} {p : ℝ → E} (h : Solves A (D ∘ run c s 1) p) :
    Solves A (D ∘ run c s (-1)) (fun t => -p (-t)) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg
  have heq : D ∘ run c s (-1) = (D ∘ run c s 1) ∘ (fun t : ℝ => -t) := by
    ext t
    simp [run]
  unfold Solves
  filter_upwards [hneg.eventually h] with t ht
  have hd : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
  have h₁ := ht.1.scomp t hd
  have h₂ := (ht.2.scomp t hd).neg
  rw [neg_one_smul] at h₁
  rw [neg_one_smul,neg_neg] at h₂
  rw [heq,heven]
  exact ⟨h₁,h₂⟩

omit [NormedSpace ℝ E] in
lemma LocalUpper.injective (hD : LocalUpper D x) : ∃ U ∈ 𝓝 x, Set.InjOn D U := by
  obtain ⟨r,hr,h⟩ := hD 2 one_lt_two
  refine ⟨Metric.ball x r,Metric.ball_mem_nhds _ hr,?_⟩
  intro z hz w hw he
  have hl := h z w hz hw
  rw [he,dist_self,mul_zero] at hl
  exact dist_eq_zero.mp (hl.antisymm dist_nonneg)

theorem ChartEquation.initial_data (h : ChartEquation D x) (hu : LocalUpper D x)
    (hl : LocalLower D x) : InitialData D x := by
  obtain ⟨A,hA,heven,hode⟩ := h
  apply Equation.initial_data _ hu.injective
  refine ⟨A,hA,?_⟩
  intro c hc s hs e he
  obtain ⟨p,hp⟩ := hode c hc s hs
  have hn := unit_of_run hu hl hs hp.self_of_nhds.1
  rcases he with rfl | rfl
  · exact ⟨p,hn,hp⟩
  · exact ⟨_,by simpa using hn,hp.reverse heven⟩

end Equation


section Riemannian
open scoped Bundle ContDiff
open Set MeasureTheory Bundle Manifold
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

local notation "J₀" => 𝓘(ℝ, Plane)
variable [IsManifold J₀ 1 M]

/-- 将图册坐标通过中心点的线性平凡化拉回切空间。
    此处使用该点真实的黎曼内积来量距离。 -/
def atCenter (x : M) : Plane →L[ℝ] TangentSpace J₀ x :=
  (trivializationAt Plane (fun x : M => TangentSpace J₀ x) x).symmL ℝ x

def tangentCoordinates (x z : M) : TangentSpace J₀ x := atCenter x (extChartAt J₀ x z)

set_option backward.isDefEq.respectTransparency false in
lemma center_id (x : M) (v : Plane) :
    (trivializationAt Plane (fun x : M => TangentSpace J₀ x) x).continuousLinearMapAt ℝ x (atCenter x v) = v := by
  let e := trivializationAt Plane (fun x : M => TangentSpace J₀ x) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  change e.continuousLinearMapAt ℝ x (e.symmL ℝ x v) = v
  rw [e.symmL_apply hx,← e.coe_continuousLinearEquivAt_eq hx,
    ← e.continuousLinearEquivAt_symm_apply ℝ x hx]
  exact (e.continuousLinearEquivAt ℝ x hx).apply_symm_apply v

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J₀ x)]

set_option backward.isDefEq.respectTransparency false in
lemma inverse_norm (x : M) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ a in 𝓝 (extChartAt J₀ x x),
      ∀ v : Plane,
        ‖mfderivWithin J₀ J₀ (extChartAt J₀ x).symm (Set.range J₀) a v‖ ≤
          K * ‖atCenter x v‖ := by
  have aux := eventually_norm_symmL_trivializationAt_comp_self_lt Plane (fun x : M => TangentSpace J₀ x) x hK
  let e := trivializationAt Plane (fun x : M => TangentSpace J₀ x) x
  have he : ∀ᶠ z in 𝓝 x, ∀ v : Plane, ‖e.symmL ℝ z v‖ ≤ K * ‖atCenter x v‖ := by
    filter_upwards [aux] with z hz
    intro v
    let L := (e.symmL ℝ z) ∘L (e.continuousLinearMapAt ℝ x)
    have h := (L.le_opNorm (atCenter x v)).trans
      (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
    unfold L at h
    rw [ContinuousLinearMap.comp_apply,show e.continuousLinearMapAt ℝ x (atCenter x v) = v
      from center_id x v] at h
    exact h
  let f := extChartAt J₀ x
  have hc : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    have h : ContinuousAt f.symm (f x) := continuousAt_extChartAt_symm x
    have heq : f.symm (f x) = x := f.left_inv (by simp [f])
    have hd := h.tendsto
    rw [heq] at hd
    exact hd
  filter_upwards [hc.eventually he, extChartAt_target_mem_nhds (I := J₀) x] with a h ha
  have hx : f.symm a ∈ (chartAt Plane x).source := by
    rw [← extChartAt_source J₀]
    exact f.map_target ha
  unfold e at h
  rw [TangentBundle.symmL_trivializationAt (I := J₀) hx] at h
  have ea : extChartAt J₀ x (f.symm a) = a := f.right_inv ha
  rw [ea] at h
  exact h


variable [IsRiemannianManifold J₀ M]

set_option backward.isDefEq.respectTransparency false in
/-- 黎曼距离在线性化坐标中有任意接近一的局部上界。
    两端点都允许移动，这一点用于缩短横截的角。
    证明沿坐标直线积分速度。平凡化的比较常数取自 Mathlib 的
    eventually_norm_symmL_trivializationAt_comp_self_lt。 -/
theorem local_upper (x : M) : LocalUpper (tangentCoordinates x) x := by
  intro K hK
  let f := extChartAt J₀ x
  have hK₀ : 0 < K := lt_trans zero_lt_one hK
  obtain ⟨R,hR,hctrl⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds (I := J₀) x) (inverse_norm x hK))
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ f.source ∧ f z ∈ Metric.ball (f x) R := by
    have hc : ContinuousAt f x := continuousAt_extChartAt x
    exact inter_mem (by rw [show f.source = _ from extChartAt_source _ _]
                        exact chart_source_mem_nhds _ _)
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hR))
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ρ,hρ,?_⟩
  intro z w hz hw
  let η := ContinuousAffineMap.lineMap (R := ℝ) (f z) (f w)
  let γ : ℝ → M := f.symm ∘ η
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ Metric.ball (f x) R := by
    change Icc (0 : ℝ) 1 ⊆ η ⁻¹' Metric.ball (f x) R
    rw [← image_subset_iff]
    simp only [η,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset (h hz).2 (h hw).2
  have htgt : Icc (0 : ℝ) 1 ⊆ η ⁻¹' f.target := fun t ht =>
    (hctrl (hη t ht)).1
  have smooth : ContMDiffOn 𝓘(ℝ, ℝ) J₀ 1 η (Icc 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact η.contDiff.contDiffOn
  have hlen : riemannianEDist J₀ z w ≤ pathELength J₀ γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp smooth htgt
    · simpa only [γ,η,Function.comp_apply,ContinuousAffineMap.coe_lineMap_eq,
        AffineMap.lineMap_apply_zero] using f.left_inv (h hz).1
    · simpa only [γ,η,Function.comp_apply,ContinuousAffineMap.coe_lineMap_eq,
        AffineMap.lineMap_apply_one] using f.left_inv (h hw).1
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖mfderivWithin 𝓘(ℝ, ℝ) J₀ γ (Icc 0 1) t 1‖ ≤
        K * dist (tangentCoordinates x z) (tangentCoordinates x w) := by
    have he : mfderivWithin 𝓘(ℝ, ℝ) J₀ γ (Icc 0 1) t =
        (mfderivWithin J₀ J₀ f.symm (Set.range J₀) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) J₀ η (Icc 0 1) t) := by
      apply mfderivWithin_comp
      · exact mdifferentiableWithinAt_extChartAt_symm (htgt ht)
      · exact smooth.mdifferentiableOn one_ne_zero t ht
      · exact htgt.trans (Set.preimage_mono (extChartAt_target_subset_range x))
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one t ht
    have he₁ : mfderivWithin 𝓘(ℝ, ℝ) J₀ γ (Icc 0 1) t 1 =
        (mfderivWithin J₀ J₀ f.symm (Set.range J₀) (η t))
          (mfderivWithin 𝓘(ℝ, ℝ) J₀ η (Icc 0 1) t 1) := congr($he 1)
    rw [he₁]
    have hline : mfderivWithin 𝓘(ℝ, ℝ) J₀ η (Icc 0 1) t 1 = f w - f z := by
      rw [mfderivWithin_eq_fderivWithin]
      change fderivWithin ℝ η (Icc 0 1) t 1 = _
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ ht)
        (ContinuousAffineMap.differentiableAt _)]
      simp [η]
    rw [hline]
    have hh := (hctrl (hη t ht)).2 (f w - f z)
    rw [map_sub (atCenter x)] at hh
    rw [dist_comm,dist_eq_norm]
    exact hh
  let B := K * dist (tangentCoordinates x z) (tangentCoordinates x w)
  change dist z w ≤ B
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK₀.le dist_nonneg),← edist_dist,
    IsRiemannianManifold.out («I» := J₀)]
  apply hlen.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc
    _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal B := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hspeed t ht)
    _ = _ := by simp [B]


omit [IsRiemannianManifold J₀ M] in
set_option backward.isDefEq.respectTransparency false in
lemma direct_norm (x : M) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ z in 𝓝 x, z ∈ (chartAt Plane x).source ∧
      ∀ v : TangentSpace J₀ z,
        ‖atCenter x (mfderiv J₀ J₀ (extChartAt J₀ x) z v)‖ ≤ K * ‖v‖ := by
  have aux := eventually_norm_symmL_trivializationAt_self_comp_lt Plane
    (fun x : M => TangentSpace J₀ x) x hK
  filter_upwards [aux,chart_source_mem_nhds Plane x] with z hz hs
  refine ⟨hs,fun v => ?_⟩
  let e := trivializationAt Plane (fun x : M => TangentSpace J₀ x) x
  let L := (e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z)
  have h := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
  unfold L e at h
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := J₀) hs] at h
  exact h

omit [IsRiemannianManifold J₀ M] [IsContinuousRiemannianBundle Plane
  (fun x : M => TangentSpace J₀ x)] in
set_option backward.isDefEq.respectTransparency false in
lemma length_in_chart (x : M) {K : ℝ} (hK : 0 < K)
    {γ : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ, ℝ) J₀ 1 γ (Icc 0 1))
    (hc' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt Plane x).source ∧
      ∀ v : TangentSpace J₀ (γ t),
        ‖atCenter x (mfderiv J₀ J₀ (extChartAt J₀ x) (γ t) v)‖ ≤ K * ‖v‖) :
    edist (tangentCoordinates x (γ 0)) (tangentCoordinates x (γ 1)) ≤
      ENNReal.ofReal K * pathELength J₀ γ 0 1 := by
  let f := extChartAt J₀ x ∘ γ
  let g := (atCenter x) ∘ f
  have hf : ContDiffOn ℝ 1 f (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp hc (fun t ht => (hc' t ht).1)
  have hg : ContDiffOn ℝ 1 g (Icc 0 1) := (atCenter x).contDiff.comp_contDiffOn hf
  change edist (g 0) (g 1) ≤ _
  rw [edist_comm,eDist_eq_eNorm_sub, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hg zero_le_one).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have he : mfderivWithin 𝓘(ℝ, ℝ) J₀ f (Icc 0 1) t =
      (mfderiv J₀ J₀ (extChartAt J₀ x) (γ t)) ∘L
      (mfderivWithin 𝓘(ℝ, ℝ) J₀ γ (Icc 0 1) t) := by
    apply mfderiv_comp_mfderivWithin
    · exact mdifferentiableAt_extChartAt (hc' t ht).1
    · exact hc.mdifferentiableOn one_ne_zero _ ht
    · rwa [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
  have he₁ : mfderivWithin 𝓘(ℝ, ℝ) J₀ f (Icc 0 1) t 1 =
      (mfderiv J₀ J₀ (extChartAt J₀ x) (γ t))
        (mfderivWithin 𝓘(ℝ, ℝ) J₀ γ (Icc 0 1) t 1) := congr($he 1)
  have he₂ : derivWithin g (Icc 0 1) t =
      atCenter x (mfderivWithin 𝓘(ℝ, ℝ) J₀ f (Icc 0 1) t 1) := by
    have df := (hf.differentiableOn one_ne_zero _ ht).hasDerivWithinAt
    rw [mfderivWithin_eq_fderivWithin]
    exact ((atCenter x).hasFDerivAt.comp_hasDerivWithinAt t df).derivWithin hu
  rw [he₂,he₁,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hK.le]
  exact ENNReal.ofReal_le_ofReal ((hc' t ht).2 _)

set_option backward.isDefEq.respectTransparency false in
/-- 取逼近距离的光滑曲线。从曲线足够短推出全程在同一坐标片，
    从而能反向估计坐标距离。 -/
theorem local_lower (x : M) : LocalLower (tangentCoordinates x) x := by
  intro K hK
  have hK₀ : 0 < K := lt_trans zero_lt_one hK
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp (direct_norm x hK)
  refine ⟨ρ/4,by positivity,?_⟩
  intro z w hz hw
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min
    (show dist z w < ρ/2 by linarith [dist_triangle_right z w x])
    ((lt_div_iff₀ hK₀).mpr (by rwa [mul_comm])))
  have hr₀ := dist_nonneg.trans_lt hr
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr'
  have hlt' : riemannianEDist J₀ z w < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out («I» := J₀),edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hr₀]
    exact hr
  obtain ⟨γ,hz',hw',hc,hh⟩ := exists_lt_of_riemannianEDist_lt hlt'
  have hem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) x < ρ := by
    have hv := riemannianEDist_le_pathELength
      (hc.mono (Icc_subset_Icc_right ht.2)) hz' rfl ht.1
    have hl := (hv.trans (pathELength_mono le_rfl ht.2)).trans_lt hh
    rw [← IsRiemannianManifold.out («I» := J₀),edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hr₀] at hl
    linarith [dist_triangle_left (γ t) x z]
  have hlen := length_in_chart x hK₀ hc (fun t ht => h (hem t ht))
  rw [hz',hw',edist_dist] at hlen
  have hweak := hlen.trans (mul_le_mul_right hh.le _)
  rw [← ENNReal.ofReal_mul hK₀.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK₀.le hr₀.le)] at hweak
  exact ((lt_div_iff₀ hK₀).mp hr₂).not_ge (by rwa [mul_comm])


/-- 除测地线方程的正则性接口外，局部角度、延伸与弧长换元
    已由黎曼距离的路径积分定义推出。 -/
theorem germ_law_of_equation
    (he : ∀ x : M, ChartEquation (tangentCoordinates x) x) : GermLaw M := by
  intro c d hc hd x hx
  have hu := local_upper x
  exact ((he x).initial_data hu (local_lower x)).germ hu hc hd hx

/-- 原稿第七节的黎曼版本。主定理提供的短基、几何交形式以及
    局部长度极小线满足经典测地线方程三项输入各自独立。 -/
theorem pair_riemannian [CompactSpace M]
    (he : ∀ x : M, ChartEquation (tangentCoordinates x) x)
    (J : Intersection M) {g : ℕ} (hg : 0 < g)
    (h : HasShortBasis F₂ M (2*g) (64 * L (2*g))) :
    HasPair J (64^2 * L (2*g)^2 * (surfaceArea M / (2*(g : ℝ)))) := by
  have hpair := pair_of_short_basis riemannian_intrinsic (germ_law_of_equation he)
    J (by omega : 0 < 2*g) h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hpair


end Riemannian

open Set


section Arclength
open unitInterval
variable {X : Type*} [MetricSpace X]

lemma gap_shift (s t : I) (a b : ℝ) (hab : |a-b| < 1/2)
    (hs : (s : ℝ) = a ∨ (s : ℝ) = a+1 ∨ (s : ℝ) = a-1)
    (ht : (t : ℝ) = b ∨ (t : ℝ) = b+1 ∨ (t : ℝ) = b-1) :
    circleGap s t = |a-b| := by
  have hl : -1 ≤ (s : ℝ)-t := by linarith [s.property.1,t.property.2]
  have hr : (s : ℝ)-t ≤ 1 := by linarith [s.property.2,t.property.1]
  have h₀ := abs_lt.mp hab
  have h : (s : ℝ)-t = a-b ∨ (s : ℝ)-t = a-b+1 ∨ (s : ℝ)-t = a-b-1 := by
    rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> grind
  unfold circleGap
  rcases h with h | h | h
  · rw [h,min_eq_left (by linarith : |a-b| ≤ 1 - |a-b|)]
  · rw [h,abs_of_nonneg (by linarith : 0 ≤ a-b+1),abs_of_nonpos (by linarith : a-b ≤ 0),
      min_eq_right (by linarith)]
    ring
  · rw [h,abs_of_nonpos (by linarith : a-b-1 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ a-b),
      min_eq_right (by linarith)]
    ring

lemma run_param (c : ClosedGeodesic X) (s : I) {t : ℝ}
    (ht : |t| < c.len) :
    ∃ u : I, run c s 1 t = c.path u ∧
      ((u : ℝ) = (s : ℝ)+t/c.len ∨ (u : ℝ) = (s : ℝ)+t/c.len+1 ∨
        (u : ℝ) = (s : ℝ)+t/c.len-1) := by
  let a : ℝ := (s : ℝ)+t/c.len
  have hlt : |t/c.len| < 1 := by
    rw [abs_div,abs_of_pos c.len_pos,div_lt_iff₀ c.len_pos,one_mul]
    exact ht
  have hlow : -1 < a := by unfold a; linarith [(abs_lt.mp hlt).1,s.property.1]
  have hupp : a < 2 := by unfold a; linarith [(abs_lt.mp hlt).2,s.property.2]
  have heq : run c s 1 t = circle c (a : AddCircle (1 : ℝ)) := by rw [run,one_mul]
  rw [heq]
  rcases le_total 0 a with h | h
  · rcases le_total a 1 with h' | h'
    · exact ⟨⟨a,h,h'⟩,circle_eq c ⟨a,h,h'⟩,.inl rfl⟩
    · let u : I := ⟨a-1,by constructor <;> linarith⟩
      refine ⟨u,?_,.inr (.inr rfl)⟩
      rw [← circle_eq]
      change circle c (a : AddCircle (1 : ℝ)) = circle c ((a-1 : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
  · let u : I := ⟨a+1,by constructor <;> linarith⟩
    refine ⟨u,?_,.inr (.inl rfl)⟩
    rw [← circle_eq]
    change circle c (a : AddCircle (1 : ℝ)) = circle c ((a+1 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add_period]

/-- 闭测地线在弧长时间的某段开区间上等距，含参数接缝。 -/
theorem run_isometry (c : ClosedGeodesic X) (s : I) :
    ∃ r : ℝ, 0 < r ∧ ∀ t u : ℝ, |t| < r → |u| < r →
      dist (run c s 1 t) (run c s 1 u) = |t-u| := by
  obtain ⟨δ,hδ,hmin⟩ := c.localMin
  let a := min δ (1/2)
  have ha : 0 < a := lt_min hδ (by norm_num)
  have hb : a ≤ 1/2 := min_le_right _ _
  have hL := c.len_pos
  refine ⟨a*c.len/2,by positivity,?_⟩
  intro t u ht hu
  have hsize : a*c.len/2 < c.len := by nlinarith
  have hlt : |((s : ℝ)+t/c.len)-((s : ℝ)+u/c.len)| < a := by
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hL,div_lt_iff₀ hL]
    linarith [abs_sub t u]
  obtain ⟨v,hv,hv'⟩ := run_param c s (ht.trans hsize)
  obtain ⟨w,hw,hw'⟩ := run_param c s (hu.trans hsize)
  have he := gap_shift v w _ _ (hlt.trans_le hb) hv' hw'
  rw [hv,hw,hmin v w (he.trans_lt (hlt.trans_le (min_le_left _ _))),he,
    add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hL]
  exact mul_div_cancel₀ _ hL.ne'

end Arclength


section Dual
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → X} {u : E}

/-- 用逆坐标 V 写的距离平方。 -/
def squareDistance (V : E → X) (p : E × E) : ℝ := dist (V p.1) (V p.2) ^ 2

/-- 对第一坐标求导，第二坐标留作参数。 -/
def momentum (V : E → X) (p : E × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ (squareDistance V) p).comp (ContinuousLinearMap.inl ℝ E E)

def radialMap (V : E → X) (u z : E) : E →L[ℝ] ℝ := momentum V (u,z)

lemma momentum_self (V : E → X) (u : E) : momentum V (u,u) = 0 := by
  have h : IsLocalMin (squareDistance V) (u,u) := by
    apply Eventually.of_forall
    intro p
    change squareDistance V (u,u) ≤ squareDistance V p
    simp [squareDistance]
  rw [momentum,h.fderiv_eq_zero]
  rfl

lemma momentum_deriv {v : E} (h : DifferentiableAt ℝ (squareDistance V) (u,v)) :
    HasFDerivAt (fun z => dist (V z) (V v) ^ 2) (momentum V (u,v)) u :=
  HasFDerivAt.comp (g := squareDistance V) (f := fun z => (z,v)) u h.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) u v)

lemma momentum_smooth (h : ContDiffAt ℝ 2 (squareDistance V) (u,u)) :
    ContDiffAt ℝ 1 (momentum V) (u,u) := by
  exact (h.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const

lemma radial_smooth (h : ContDiffAt ℝ 2 (squareDistance V) (u,u)) :
    ContDiffAt ℝ 1 (radialMap V u) u :=
  (momentum_smooth h).comp u (contDiffAt_const.prodMk contDiffAt_id)

/-- 若径向映射的线性化在 v 上退化，对角线消去也迫使第一变量的
    导数沿 v 退化。此处没有借用 Hessian 的对称性。 -/
lemma zero_left_if_zero_right (h : ContDiffAt ℝ 2 (squareDistance V) (u,u))
    {v : E} (hv : fderiv ℝ (radialMap V u) u v = 0) :
    HasDerivAt (fun t : ℝ => momentum V (u+t • v,u)) 0 0 := by
  let L := fderiv ℝ (momentum V) (u,u)
  have hd : HasFDerivAt (momentum V) L (u,u) :=
    ((momentum_smooth h).differentiableAt one_ne_zero).hasFDerivAt
  have hr : HasFDerivAt (radialMap V u) (L.comp (ContinuousLinearMap.inr ℝ E E)) u :=
    hd.comp u (hasFDerivAt_prodMk_right u u)
  rw [hr.fderiv,ContinuousLinearMap.comp_apply] at hv
  have d : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u
  have hf : HasFDerivAt (momentum V) L (u+(0:ℝ) • v,u+(0:ℝ) • v) := by simpa using hd
  have he : HasDerivAt (fun _ : ℝ => (0 : E →L[ℝ] ℝ)) (L (v,v)) 0 := by
    refine (hf.comp_hasDerivAt (0 : ℝ) (d.prodMk d)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => (momentum_self V _).symm
  have hz := he.unique (hasDerivAt_const _ _)
  have hq : L (v,0) = 0 := by
    change L (0,v) = 0 at hv
    rw [show (v,v) = (v,0) + (0,v) by simp, map_add,hv,add_zero] at hz
    exact hz
  have hf' : HasFDerivAt (momentum V) L (u+(0:ℝ) • v,u) := by simpa using hd
  rw [← hq]
  exact hf'.comp_hasDerivAt (0 : ℝ) (d.prodMk (hasDerivAt_const _ u))

/-- 实变均值定理排除径向映射退化。
    若距离平方在对角线附近至少二次增长，则上条给出的 o(t) 斜率不可能出现。 -/
lemma radial_injective (h : ContDiffAt ℝ 2 (squareDistance V) (u,u))
    (hl : ∀ᶠ z in 𝓝 u, dist z u ≤ 2 * dist (V z) (V u)) :
    Function.Injective (fderiv ℝ (radialMap V u) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  have hvp := norm_pos_iff.mpr hne
  let f (t : ℝ) := dist (V (u+t • v)) (V u) ^ 2
  let g (t : ℝ) := momentum V (u+t • v,u)
  have gd : HasDerivAt g 0 0 := zero_left_if_zero_right h hv
  have g₀ : g 0 = 0 := by simp [g,momentum_self]
  have small : ∀ᶠ t in 𝓝 0, ‖g t‖ ≤ (‖v‖/8) * |t| := by
    simpa [g₀,Real.norm_eq_abs] using gd.isLittleO.def (show 0 < ‖v‖/8 by positivity)
  have ta : Tendsto (fun t : ℝ => u+t • v) (𝓝 0) (𝓝 u) := by
    have ht : Continuous (fun t : ℝ => u+t • v) := by fun_prop
    simpa using ht.continuousAt (x := 0) |>.tendsto
  have ha : Tendsto (fun t : ℝ => (u+t • v,u)) (𝓝 0) (𝓝 (u,u)) :=
    ta.prodMk_nhds tendsto_const_nhds
  have df : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t v) t := by
    filter_upwards [ha.eventually (h.eventually (by norm_num))] with t ht
    have d : HasDerivAt (fun a : ℝ => u+a • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add u
    exact (momentum_deriv (ht.differentiableAt (by norm_num))).comp_hasDerivAt t d
  obtain ⟨ρ,hρ,hall⟩ := Metric.eventually_nhds_iff.mp
    (df.and (small.and (ta.eventually hl)))
  let t := ρ/2
  have ht : 0 < t := by unfold t; linarith
  have good (a : ℝ) (ha : a ∈ Icc (0 : ℝ) t) : dist a 0 < ρ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
    exact ha.2.trans_lt (by unfold t; linarith)
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope f (fun a => g a v) ht
    (fun a ha => (hall (good a ha)).1.continuousAt.continuousWithinAt)
    (fun a ha => (hall (good a (Ioo_subset_Icc_self ha))).1)
  have hs₀ := (hall (good s (Ioo_subset_Icc_self hs))).2.1
  rw [abs_of_pos hs.1] at hs₀
  have f₀ : f 0 = 0 := by simp [f]
  rw [f₀,sub_zero,sub_zero,eq_div_iff ht.ne'] at hs'
  have hlim : g s v ≤ (‖v‖/8*t)*‖v‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((g s).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (hs₀.trans (mul_le_mul_of_nonneg_left hs.2.le (by positivity))) hvp.le)
  have hlow := (hall (good t (right_mem_Icc.mpr ht.le))).2.2
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hlow
  have hsq := pow_le_pow_left₀ (mul_nonneg ht.le hvp.le) hlow 2
  have he : (t*‖v‖)^2 ≤ 4*f t := by unfold f; linarith
  nlinarith only [hs',he,mul_le_mul_of_nonneg_right hlim ht.le,
    sq_pos_of_pos (mul_pos ht hvp)]

end Dual


section Polar
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → X} {u : E}

/-- 只用有限维性选取线性左逆，得到在心点导数为恒等的坐标。 -/
theorem adapted_map [FiniteDimensional ℝ E] (h : ContDiffAt ℝ 2 (squareDistance V) (u,u))
    (hl : ∀ᶠ z in 𝓝 u, dist z u ≤ 2 * dist (V z) (V u)) :
    ∃ W : (E →L[ℝ] ℝ) →L[ℝ] E,
      HasStrictFDerivAt (W ∘ radialMap V u)
        ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u := by
  let L := fderiv ℝ (radialMap V u) u
  have hinj : Function.Injective L.toLinearMap := radial_injective h hl
  obtain ⟨w,hw⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let W := w.toContinuousLinearMap
  have he : W.comp L = ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) := by
    ext v
    exact DFunLike.congr_fun hw v
  have hd := (radial_smooth h).hasStrictFDerivAt
    ((radial_smooth h).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  refine ⟨W,?_⟩
  rw [← he]
  exact W.hasStrictFDerivAt.comp u hd

/-- 分段时间为 a,b 的路径，接点的加权平方距离之和在等速最短时最小。
    这是离散作用量，不依赖测地线的可微性。 -/
lemma least_action {p q y : X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : dist y p = a) (hq : dist y q = b) (hpq : dist p q = a+b) (z : X) :
    b * dist y p ^ 2 + a * dist y q ^ 2 ≤ b * dist z p ^ 2 + a * dist z q ^ 2 := by
  rw [hp,hq]
  have hl : a+b ≤ dist z p + dist z q := hpq.symm.le.trans (dist_triangle_left p q z)
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_pos ha hb).le hl 2) (mul_pos ha hb).le
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  nlinarith only [hs,sq_nonneg (b * dist z p - a * dist z q)]

/-- 变动一个中间点得到径向坐标的平衡方程。 -/
lemma radial_balance {p q : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : dist (V u) (V p) = a) (hq : dist (V u) (V q) = b)
    (hpq : dist (V p) (V q) = a+b)
    (hdp : DifferentiableAt ℝ (squareDistance V) (u,p))
    (hdq : DifferentiableAt ℝ (squareDistance V) (u,q)) :
    b • radialMap V u p + a • radialMap V u q = 0 := by
  have h : IsLocalMin (fun z => b * dist (V z) (V p)^2 + a * dist (V z) (V q)^2) u :=
    Eventually.of_forall fun z => least_action ha hb hp hq hpq (V z)
  exact h.hasFDerivAt_eq_zero
    (((momentum_deriv hdp).fun_const_smul b).add ((momentum_deriv hdq).fun_const_smul a))

/-- 若每一对异侧时刻满足平衡方程，则动量沿时间精确线性。 -/
lemma balance_linear (f : ℝ → E →L[ℝ] ℝ) (h₀ : f 0 = 0)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ a b : ℝ, 0 < a → a < r → 0 < b → b < r → b • f (-a) + a • f b = 0) :
    ∃ m : E →L[ℝ] ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), f t = t • m := by
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  have hn : f (-s) = -(f s) := by
    have hv := h s s hs hs' hs hs'
    rw [← smul_add,smul_eq_zero] at hv
    exact eq_neg_of_add_eq_zero_left (hv.resolve_left hs.ne')
  refine ⟨s⁻¹ • f s,Metric.eventually_nhds_iff.mpr ⟨r,hr,?_⟩⟩
  intro t ht
  rw [Real.dist_eq,sub_zero,abs_lt] at ht
  apply smul_right_injective (E →L[ℝ] ℝ) hs.ne'
  change s • f t = s • t • s⁻¹ • f s
  rw [smul_comm s t,smul_inv_smul₀ hs.ne']
  rcases lt_trichotomy t 0 with ht' | ht' | ht'
  · have hv := h (-t) s (by linarith) (by linarith [ht.1]) hs hs'
    ext v
    have hve := DFunLike.congr_fun hv v
    simp at hve ⊢
    linarith
  · simp [ht',h₀]
  · have hv := h s t hs hs' ht' ht.2
    rw [hn,smul_neg,neg_add_eq_zero] at hv
    exact hv.symm

end Polar


section NormalForm
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : X → E} {V : E → X} {x : X} {c : ClosedGeodesic X} {s : I}

/-- 一对互逆的局部坐标，外加距离平方在对角线处的 C² 性。 -/
structure SmoothSquare (D : X → E) (V : E → X) (x : X) : Prop where
  chart : ContinuousAt D x
  back : ContinuousAt V (D x)
  left : ∀ᶠ z in 𝓝 x, V (D z) = z
  right : ∀ᶠ a in 𝓝 (D x), D (V a) = a
  smooth : ContDiffAt ℝ 2 (squareDistance V) (D x,D x)

lemma SmoothSquare.run_tendsto (h : SmoothSquare D V x) (hs : c.path s = x) :
    Tendsto (D ∘ run c s 1) (𝓝 0) (𝓝 (D x)) := by
  have hc := (run_continuous c s 1).continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [run_zero,hs] at hc
  exact h.chart.tendsto.comp hc

/-- 对任意常速局部距离极小线，径向映射把其弧长参数变为通过原点的直线。
    只使用等距和离散作用量，无需预先知道该曲线有切向量。 -/
lemma SmoothSquare.linear_run (h : SmoothSquare D V x) (hs : c.path s = x) :
    ∃ m : E →L[ℝ] ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      radialMap V (D x) (D (run c s 1 t)) = t • m := by
  obtain ⟨r,hr,hd⟩ := run_isometry c s
  have hc := (run_continuous c s 1).continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [run_zero,hs] at hc
  have ht : Tendsto (fun t => (D x,D (run c s 1 t))) (𝓝 0) (𝓝 (D x,D x)) :=
    tendsto_const_nhds.prodMk_nhds (h.run_tendsto hs)
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp
    ((hc.eventually h.left).and (ht.eventually (h.smooth.eventually (by norm_num))))
  let f (t : ℝ) := radialMap V (D x) (D (run c s 1 t))
  have h₀ : f 0 = 0 := by simp only [f,run_zero,hs,radialMap,momentum_self]
  refine balance_linear f h₀ (lt_min hr ha) ?_
  intro b d hb hb' hd₀ hd'
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  obtain ⟨hb₃,hb₄⟩ := ha' (show dist (-b) (0 : ℝ) < a by
    rwa [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hb])
  obtain ⟨hd₃,hd₄⟩ := ha' (show dist d (0 : ℝ) < a by
    rwa [Real.dist_eq,sub_zero,abs_of_pos hd₀])
  have sz : |(0 : ℝ)| < r := by simpa
  have sb : |-b| < r := by rwa [abs_neg,abs_of_pos hb]
  have sd : |d| < r := by rwa [abs_of_pos hd₀]
  apply radial_balance hb hd₀ _ _ _
    (hb₄.differentiableAt (by norm_num)) (hd₄.differentiableAt (by norm_num))
  · have hz := hd 0 (-b) sz sb
    rw [run_zero,hs,zero_sub,neg_neg,abs_of_pos hb] at hz
    rwa [hb₃,h.left.self_of_nhds]
  · have hz := hd 0 d sz sd
    rw [run_zero,hs,zero_sub,abs_neg,abs_of_pos hd₀] at hz
    rwa [hd₃,h.left.self_of_nhds]
  · rw [hb₃,hd₃,hd (-b) d sb sd,abs_of_neg (by linarith)]
    ring

variable [FiniteDimensional ℝ E]

/-- 统一的中心坐标正规形。对一个固定 x 只用一个逆函数 Q，即使基点
    在时间参数的接缝上，也不需要单独延拓某条测地线。 -/
theorem SmoothSquare.normal_form (h : SmoothSquare D V x) (hl : LocalLower D x) :
    ∃ Q : E → E, ∀ c : ClosedGeodesic X, ∀ s : I, c.path s = x →
      ∃ v : E, HasDerivAt (D ∘ run c s 1) v 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), D (run c s 1 t) = Q (t • v) := by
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
  have hP : P (D x) = 0 := by simp [P,radialMap,momentum_self]
  have hQ : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) 0 := by
    rw [← hP]
    exact hW.to_localInverse.hasFDerivAt
  refine ⟨Q,?_⟩
  intro c s hs
  obtain ⟨m,hm⟩ := h.linear_run hs
  let v := W m
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), D (run c s 1 t) = Q (t • v) := by
    filter_upwards [hm,(h.run_tendsto hs).eventually hW.eventually_left_inverse]
      with t ht ht'
    have hp : P (D (run c s 1 t)) = t • v := by
      simp only [P,Function.comp_apply,ht,map_smul,v]
    rw [← hp]
    exact ht'.symm
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hQ' : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) ((0 : ℝ) • v) := by simpa
  have hder := HasFDerivAt.comp_hasDerivAt (l := Q) (l' := ContinuousLinearMap.id ℝ E)
    (f := fun t : ℝ => t • v) 0 hQ' hv
  exact ⟨v,hder.congr_of_eventuallyEq he,he⟩

end NormalForm


section SquareApplication
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : X → E} {V : E → X} {x : X}

/-- 同一个正规形 Q 同时控制过 x 的所有局部极小线。
    这给出一条不调用测地线微分方程的局部初值唯一性证明。 -/
theorem SmoothSquare.initial_data (h : SmoothSquare D V x)
    (hu : LocalUpper D x) (hl : LocalLower D x) : InitialData D x := by
  obtain ⟨Q,hQ⟩ := h.normal_form hl
  constructor
  · intro c hc hx
    obtain ⟨s,hs⟩ := hx
    obtain ⟨v,hv,_⟩ := hQ c s hs
    have hd := direction_of_run hc s (unit_of_run hu hl hs hv) hv
    exact ⟨v,hs ▸ hd⟩
  · intro c d hc hd hx v w hv hw he
    obtain ⟨s,hs⟩ := hx.1
    obtain ⟨t,ht⟩ := hx.2
    obtain ⟨v',hv',h₁⟩ := hQ c s hs
    obtain ⟨w',hw',h₂⟩ := hQ d t ht
    have kv := direction_of_run hc s (unit_of_run hu hl hs hv') hv'
    have kw := direction_of_run hd t (unit_of_run hu hl ht hw') hw'
    rw [hs] at kv
    rw [ht] at kw
    rw [hv.unique kv hx.1,hw.unique kw hx.2] at he
    rcases he with he | he
    · apply run_germ (e := 1) hc hs ht hu.injective
      filter_upwards [h₁,h₂] with a ha ha'
      change D (run c s 1 a) = D (run d t 1 a)
      rw [ha,ha',he]
    · apply run_germ (e := -1) hc hs ht hu.injective
      have hn : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by
        simpa using (show Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) from tendsto_id).neg
      filter_upwards [h₁,hn.eventually h₂] with a ha ha'
      have heq : run d t (-1) a = run d t 1 (-a) := by simp [run]
      change D (run c s 1 a) = D (run d t (-1) a)
      rw [heq,ha,ha',he,smul_neg,neg_smul]

end SquareApplication

section Surface
open scoped Bundle
open Manifold Bundle
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

local notation "J₀" => 𝓘(ℝ, Plane)

/-- 只对角线附近的一个标量函数提出正则性要求。
    这是已知黎曼几何事实的明确接口，未在这里从一般光滑度量建立。
    远离对角线的截迹不要求任何光滑性。 -/
def DiagonalC2 (M : Type*) [MetricSpace M] [ChartedSpace Plane M] : Prop :=
  ∀ x : M, ContDiffAt ℝ 2 (squareDistance (extChartAt J₀ x).symm)
    (extChartAt J₀ x x,extChartAt J₀ x x)

variable [IsManifold J₀ 1 M]

set_option backward.isDefEq.respectTransparency false in
lemma center_id' (x : M) (v : TangentSpace J₀ x) :
    atCenter x ((trivializationAt Plane (fun x : M => TangentSpace J₀ x) x).continuousLinearMapAt ℝ x v) = v := by
  let e := trivializationAt Plane (fun x : M => TangentSpace J₀ x) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  change e.symmL ℝ x (e.continuousLinearMapAt ℝ x v) = v
  rw [e.symmL_apply hx,← e.coe_continuousLinearEquivAt_eq hx,
    ← e.continuousLinearEquivAt_symm_apply ℝ x hx]
  exact (e.continuousLinearEquivAt ℝ x hx).symm_apply_apply v

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]

omit [IsRiemannianManifold J₀ M] [IsContinuousRiemannianBundle Plane
  (fun x : M => TangentSpace J₀ x)] in
set_option backward.isDefEq.respectTransparency false in
theorem DiagonalC2.in_tangent_chart (h : DiagonalC2 M) (x : M) :
    ∃ V : TangentSpace J₀ x → M, SmoothSquare (tangentCoordinates x) V x := by
  let L := (trivializationAt Plane (fun x : M => TangentSpace J₀ x) x).continuousLinearMapAt ℝ x
  let f := extChartAt J₀ x
  let V := f.symm ∘ L
  let D := tangentCoordinates x
  have hc (z : M) : L (D z) = f z := center_id x (f z)
  have hl : Tendsto L (𝓝 (D x)) (𝓝 (f x)) := by
    have ht := L.continuous.continuousAt (x := D x) |>.tendsto
    rwa [hc] at ht
  refine ⟨V,⟨?_,?_,?_,?_,?_⟩⟩
  · have hf : ContinuousAt f x := continuousAt_extChartAt x
    exact (atCenter x).continuous.continuousAt.comp hf
  · have hv : ContinuousAt f.symm (L (D x)) := by rw [hc]; exact continuousAt_extChartAt_symm x
    exact hv.comp L.continuous.continuousAt
  · filter_upwards [extChartAt_source_mem_nhds (I := J₀) x] with z hz
    change f.symm (L (D z)) = z
    rw [hc,f.left_inv hz]
  · filter_upwards [hl.eventually (extChartAt_target_mem_nhds (I := J₀) x)]
      with z hz
    change atCenter x (f (f.symm (L z))) = z
    rw [f.right_inv hz]
    exact center_id' x z
  · let T := TangentSpace J₀ x
    let A : T × T → Plane × Plane := fun z => (L z.1,L z.2)
    have hA : ContDiff ℝ 2 A := by
      exact (L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
    have h₁ : ContDiffAt ℝ 2 (squareDistance f.symm) (A (D x,D x)) := by
      change ContDiffAt ℝ 2 (squareDistance f.symm) (L (D x),L (D x))
      rw [hc]
      exact h x
    exact h₁.comp _ hA.contDiffAt

/-- 距离平方的局部 C² 正则性足以推出相交对所需的全部测地线局部性质。 -/
theorem germ_law_of_square (h : DiagonalC2 M) : GermLaw M := by
  intro c d hc hd x hx
  obtain ⟨V,hV⟩ := h.in_tangent_chart x
  have hu := local_upper x
  exact (hV.initial_data hu (local_lower x)).germ hu hc hd hx

theorem pair_of_diagonal [CompactSpace M]
    (hd : DiagonalC2 M) (J : Intersection M) {g : ℕ} (hg : 0 < g)
    (h : HasShortBasis F₂ M (2*g) (64 * L (2*g))) :
    HasPair J (64^2 * L (2*g)^2 * (surfaceArea M / (2*(g : ℝ)))) := by
  have hpair := pair_of_short_basis riemannian_intrinsic (germ_law_of_square hd)
    J (by omega : 0 < 2*g) h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hpair

end Surface


section Sign
open unitInterval
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : X → E} {x : X} {c d : ClosedGeodesic X} {s t : I} {v w : E}

/-- 单点相交排除共同的局部弧。配合初值唯一性，得到真正的切向量线性无关。 -/
theorem independent_at_crossing (h : InitialData D x) (hc : Simple c) (hd : Simple d)
    (hx : Trace c ∩ Trace d = {x}) (hs : c.path s = x)
    (hv : Direction D x c v) (hw : Direction D x d w) :
    LinearIndependent ℝ ![v,w] := by
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv.1]; exact one_ne_zero)
  rw [LinearIndependent.pair_iff' hv₀]
  intro a ha
  have heq : |a| = 1 := by
    have h₀ := congrArg (fun z : E => ‖z‖) ha
    simpa only [norm_smul,Real.norm_eq_abs,hv.1,hw.1,mul_one] using h₀
  have hor : v = w ∨ v = -w := by
    rcases (abs_eq zero_le_one).mp heq with h₁ | h₁
    · left; rwa [h₁,one_smul] at ha
    · right; rw [h₁,neg_one_smul] at ha; rw [← ha,neg_neg]
  have iu := h.unique c d hc hd (by rw [hx]; exact Set.mem_singleton _) v w hv hw hor
  have ht := (run_continuous c s 1).continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [run_zero,hs] at ht
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hsp,hi⟩ := (hpos.and
    ((right_speed c s).and ((ht.eventually iu).filter_mono nhdsWithin_le_nhds))).exists
  have hm := run_mem c s 1 r
  have hh : run c s 1 r ∈ Trace c ∩ Trace d := ⟨hm,hi hm⟩
  rw [hx,Set.mem_singleton_iff] at hh
  rw [hh,hs,dist_self] at hsp
  exact hr.ne hsp

/-- 给定交点处任意定向参考基，只要必要时把第二条曲线反向，
    即可使切向量行列式为正。反向参数的导数也在结论中给出。 -/
theorem positive_crossing (b : Module.Basis (Fin 2) ℝ E)
    (hi : LinearIndependent ℝ ![v,w]) (hw : HasDerivAt (D ∘ run d t 1) w 0) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ HasDerivAt (D ∘ run d t e) (e • w) 0 ∧
      0 < b.det ![v,e • w] := by
  have hn := ((b.is_basis_iff_det).mp
    ⟨hi,hi.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis b).symm⟩).ne_zero
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨-1,.inr rfl,by rw [neg_one_smul]; exact reflected hw,?_⟩
    have hu (z : E) : Function.update ![v,w] 1 z = ![v,z] := by
      funext i
      fin_cases i <;> simp
    rw [← hu,b.det.map_update_smul,hu,smul_eq_mul,neg_one_mul]
    exact neg_pos.mpr hneg
  · exact ⟨1,.inl rfl,by rwa [one_smul],by rwa [one_smul]⟩

end Sign

section Oriented
open scoped Bundle
open Manifold Bundle unitInterval
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

local notation "J₀" => 𝓘(ℝ, Plane)
variable [IsManifold J₀ 1 M]

/-- 切平面的有序参考基，可以在交点具体取用。 -/
def frameAt (x : M) : Module.Basis (Fin 2) ℝ (TangentSpace J₀ x) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    ((trivializationAt Plane (fun y : M => TangentSpace J₀ y) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm.toLinearEquiv

variable [RiemannianBundle (fun x : M => TangentSpace J₀ x)]

/-- 将角度条件具体落实到切平面。最后一项说明无论曲面在交点的定向如何，
    都能选择第二条曲线的走向，使唯一交点的局部符号为正。 -/
def HasOrientedPair (J : Intersection M) (B : ℝ) : Prop :=
  ∃ (c d : ClosedGeodesic M) (x : M) (s t : I) (v w : TangentSpace J₀ x),
    Simple c ∧ Simple d ∧ J.form (Cls c) (Cls d) = 1 ∧
    Trace c ∩ Trace d = {x} ∧ c.path s = x ∧ d.path t = x ∧
    HasDerivAt (tangentCoordinates x ∘ run c s 1) v 0 ∧
    HasDerivAt (tangentCoordinates x ∘ run d t 1) w 0 ∧
    ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ LinearIndependent ℝ ![v,w] ∧
    c.len * d.len ≤ B ∧
    ∀ b : Module.Basis (Fin 2) ℝ (TangentSpace J₀ x),
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        HasDerivAt (tangentCoordinates x ∘ run d t e) (e • w) 0 ∧
        0 < b.det ![v,e • w]

variable [IsContinuousRiemannianBundle Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

/-- 两套局部接口任一成立，都能得到解析横截性和定向符号。 -/
theorem orient_pair (hreg : DiagonalC2 M ∨ ∀ x : M, ChartEquation (tangentCoordinates x) x)
    {J : Intersection M} {B : ℝ} (h : HasPair J B) : HasOrientedPair J B := by
  obtain ⟨c,d,hc,hd,hJ,⟨x,hx,_⟩,hlen⟩ := h
  have hxy : x ∈ Trace c ∩ Trace d := by rw [hx]; exact Set.mem_singleton _
  obtain ⟨s,hs⟩ := hxy.1
  obtain ⟨t,ht⟩ := hxy.2
  let D := tangentCoordinates x
  have hu := local_upper x
  have hl := local_lower x
  have hr : InitialData D x ∧ ∀ g : ClosedGeodesic M, Simple g → ∀ a : I,
      g.path a = x → ∃ v, HasDerivAt (D ∘ run g a 1) v 0 := by
    rcases hreg with h | h
    · obtain ⟨V,hV⟩ := h.in_tangent_chart x
      obtain ⟨Q,hQ⟩ := hV.normal_form hl
      refine ⟨hV.initial_data hu hl,?_⟩
      intro g _ a ha
      obtain ⟨v,hv,_⟩ := hQ g a ha
      exact ⟨v,hv⟩
    · refine ⟨(h x).initial_data hu hl,?_⟩
      obtain ⟨_,_,_,hode⟩ := h x
      intro g hg a ha
      obtain ⟨p,hp⟩ := hode g hg a ha
      exact ⟨p 0,hp.self_of_nhds.1⟩
  obtain ⟨v,hv⟩ := hr.2 c hc s hs
  obtain ⟨w,hw⟩ := hr.2 d hd t ht
  have nv := unit_of_run hu hl hs hv
  have nw := unit_of_run hu hl ht hw
  have hv' := direction_of_run hc s nv hv
  have hw' := direction_of_run hd t nw hw
  rw [hs] at hv'
  rw [ht] at hw'
  have hi := independent_at_crossing hr.1 hc hd hx hs hv' hw'
  exact ⟨c,d,x,s,t,v,w,hc,hd,hJ,hx,hs,ht,hv,hw,nv,nw,hi,hlen,
    fun b => positive_crossing b hi hw⟩

/-- 以原稿第七节的常数和量词总结。两项可替代的正则性条件都不包含
    曲线交点的个数、切向量的比较或同调基的选择。 -/
theorem oriented_pair_riemannian [CompactSpace M]
    (hreg : DiagonalC2 M ∨ ∀ x : M, ChartEquation (tangentCoordinates x) x)
    (J : Intersection M) {g : ℕ} (hg : 0 < g)
    (h : HasShortBasis F₂ M (2*g) (64 * L (2*g))) :
    HasOrientedPair J (64^2 * L (2*g)^2 * (surfaceArea M / (2*(g : ℝ)))) := by
  apply orient_pair hreg
  rcases hreg with hd | he
  · exact pair_of_diagonal hd J hg h
  · exact pair_riemannian he J hg h

end Oriented


section Target
open scoped Bundle ContDiff
open Manifold Bundle
local notation "J₀" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
    [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

/-- 对接主定理的光滑假设，不额外要求连续张量实例。可以把比较系数
    取成任意大于 1 的实数，且在同一球中同时比较任意一对点。 -/
theorem surface_chart_comparison (x : M) (K : ℝ) (hK : 1 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ z w : M, dist z x < r → dist w x < r →
      dist z w ≤ K * dist (tangentCoordinates x z) (tangentCoordinates x w) ∧
      dist (tangentCoordinates x z) (tangentCoordinates x w) ≤ K * dist z w := by
  let _ := continuous_tensor (M := M)
  obtain ⟨r,hr,h₁⟩ := local_upper x K hK
  obtain ⟨s,hs,h₂⟩ := local_lower x K hK
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro z w hz hw
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
  obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw
  exact ⟨h₁ z w hz₁ hw₁,h₂ z w hz₂ hw₂⟩

end Target

section OriginalClaim
open scoped Bundle ContDiff
open Manifold Bundle
local notation "J₀" => 𝓘(ℝ, Plane)
variable {M : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
    [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
    [IsRiemannianManifold J₀ M]

/-- 直接以 Target.lean 的 SurfaceClaim 作为原稿第一定理的输入。
    秩等于 2g、几何交形式与局部正则性仍是显式接口。 -/
theorem surface_pair_of_claim (main : SurfaceClaim)
    (hreg : DiagonalC2 M ∨ ∀ x : M, ChartEquation (tangentCoordinates x) x)
    (J : Intersection M) {g : ℕ} (hg : 0 < g) (hb : modTwoRank M = 2*g) :
    HasOrientedPair J (64^2 * L (2*g)^2 * (surfaceArea M / (2*(g : ℝ)))) := by
  let _ := continuous_tensor (M := M)
  have h := main M (by omega)
  rw [hb] at h
  exact oriented_pair_riemannian hreg J hg h

end OriginalClaim

end BKP.Pair
