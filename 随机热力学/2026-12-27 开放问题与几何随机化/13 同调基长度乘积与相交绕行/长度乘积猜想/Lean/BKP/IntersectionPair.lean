module

public import BKP.IntersectionFlat

/-!
# 局部交点、非分离圈的对偶闭路与模二交替型

在曲线外沿连通补集连接横弧的两个端点，得到仅在基点穿过原圈一次的闭路。
不预先指定曲面的同调基或秩。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular
open scoped Topology


variable {X ι : Type*} [TopologicalSpace X]

namespace Potential

variable {R : Type*} [CommRing R] (A : Potential X ι R)

theorem eval_edge (q : C(I,X)) : A.onChains (edge R q) = A.integral q := by
  change Finsupp.linearCombination R A.integral (generator R q) = _
  rw [generator, Finsupp.linearCombination_single, one_smul]

theorem integral_trans {x y z : X} (p : Path x y) (q : Path y z) :
    A.integral (p.trans q).toContinuousMap =
      A.integral p.toContinuousMap + A.integral q.toContinuousMap := by
  rw [← A.eval_edge, Singular.join, map_add, A.eval_edge, A.eval_edge]

end Potential

namespace Sides

variable {C : Set X} (S : Sides C ι)

/-- 横弧位于同一张图内，端点在不同侧。用避开 C 的任意回路段把横弧闭合，
其配对值等于两个端点的标记之差。 -/
theorem close_arc {a b : X} (p : Path a b) (q : Path b a) (i : ι)
    (hp : ∀ t, p t ∈ S.U i) (hq : ∀ t, q t ∉ C) :
    S.parity (loopClass F₂ (p.trans q)) = S.side i b - S.side i a := by
  have ha : a ∉ C := q.target ▸ hq 1
  have hb : b ∉ C := q.source ▸ hq 0
  have ha' : a ∈ S.U i := p.source ▸ hp 0
  have hb' : b ∈ S.U i := p.target ▸ hp 1
  rw [parity, Potential.eval_loop, Potential.integral_trans, S.integral_off _ hq, add_zero,
    Potential.integral, S.potential.inc_chart _ isPreconnected_univ (i := i)
      (fun t _ => hp t) (mem_univ _) (mem_univ _)]
  change S.potentialValue i (p 1) - S.potentialValue i (p 0) = _
  rw [p.target,p.source,S.value_off i _ hb' hb,S.value_off i _ ha' ha]

end Sides

namespace LocallyFlat

variable {C : Set X} (F : LocallyFlat C) (hC : IsClosed C)

/-- 通过 x 的竖直短弧，满足给定开邻域的限制。除了穿过轴的一刻外均在轴外。 -/
theorem normal_arc (x : C) {W : Set X} (hw : W ∈ 𝓝 x.val) :
    ∃ (a b : X) (p : Path a b), (∀ t, p t ∈ W ∧ p t ∈ (F.chart x).source) ∧
      mark (F.chart x a) = 0 ∧ mark (F.chart x b) = 1 ∧
      (∀ t : I, p t ∈ C ↔ t = half) ∧ p half = x.val := by
  let e := F.chart x
  have h0 : (e x.val).2 = 0 := (F.axis x _ (F.chart_mem x)).mp x.property
  have ht : e x.val ∈ e.target := e.map_source (F.chart_mem x)
  have hw' : e.symm ⁻¹' W ∈ 𝓝 (e x.val) :=
    (e.symm.continuousAt ht) (by rwa [e.left_inv (F.chart_mem x)])
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) hw')
  let v := fun t : I => ((e x.val).1, (t.val - 1/2)*r)
  have hv (t : I) : v t ∈ Metric.ball (e x.val) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    apply max_lt
    · simpa [v] using hr
    change dist (((t:ℝ) - 1/2)*r) (e x.val).2 < r
    rw [Real.dist_eq, h0, sub_zero, abs_mul, abs_of_pos hr]
    apply mul_lt_of_lt_one_left hr
    exact abs_lt.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have hv' (t : I) : v t ∈ e.target := (hs (hv t)).1
  let p : Path (e.symm (v 0)) (e.symm (v 1)) :=
    ⟨⟨e.symm ∘ v, e.symm.continuousOn.comp_continuous (by unfold v; fun_prop) hv'⟩,rfl,rfl⟩
  have he (t : I) : e (p t) = v t := e.right_inv (hv' t)
  refine ⟨_,_,p, fun t => ⟨(hs (hv t)).2,e.map_target (hv' t)⟩, ?_, ?_, ?_, ?_⟩
  · change mark (e (p 0)) = 0
    rw [he,mark,ite_eq_right]
    change ¬ 0 < ((0:ℝ) - 1/2) * r
    linarith
  · change mark (e (p 1)) = 1
    rw [he,mark,ite_eq_left]
    change 0 < ((1:ℝ) - 1/2) * r
    linarith
  · intro t
    rw [F.axis x (p t) (e.map_target (hv' t))]
    change (e (p t)).2 = 0 ↔ _
    rw [he]
    change ((t:ℝ)-1/2)*r = 0 ↔ _
    rw [mul_eq_zero,or_iff_left hr.ne',sub_eq_zero]
    constructor
    · exact fun h => Subtype.ext h
    · intro h
      rw [h]
      rfl
  · have hhalf : v half = e x.val := Prod.ext rfl (by simp [v,h0,half])
    change e.symm (v half) = _
    rw [hhalf,e.left_inv (F.chart_mem x)]

/-- 在 W 内闭合一条法向短弧。只要求删去 C 后的 W 道路连通，因而还可以
借助 W 的选取避开其他曲线或一组有限的额外障碍。 -/
theorem dual_in (x : C) {W : Set X} (hw : W ∈ 𝓝 x.val) (hconn : IsPathConnected (W \ C)) :
    ∃ (a : X) (p : Path a a), (∀ t, p t ∈ W) ∧ C ∩ Set.range p = {x.val} ∧
      (∀ t : I, p t ∈ C ↔ (t:ℝ) = 1/4) ∧
      (F.sides hC).parity (loopClass F₂ p) = 1 := by
  obtain ⟨a,b,p,hp,ha,hb,hcross,hx⟩ := F.normal_arc x hw
  have ha' : a ∈ W \ C := by
    rw [← p.source]
    exact ⟨(hp 0).1, fun h => (show (0 : I) ≠ half by norm_num [Subtype.ext_iff,half]) ((hcross 0).mp h)⟩
  have hb' : b ∈ W \ C := by
    rw [← p.target]
    exact ⟨(hp 1).1, fun h => (show (1 : I) ≠ half by norm_num [Subtype.ext_iff,half]) ((hcross 1).mp h)⟩
  obtain ⟨q,hq⟩ := hconn.joinedIn _ hb' _ ha'
  refine ⟨_,p.trans q, ?_, ?_, ?_, ?_⟩
  · intro t
    have h : p.trans q t ∈ Set.range (p.trans q) := ⟨t,rfl⟩
    rw [Path.trans_range] at h
    rcases h with ⟨u,hu⟩ | ⟨u,hu⟩
    · exact hu ▸ (hp u).1
    exact hu ▸ (hq u).1
  · rw [Path.trans_range]
    apply Set.Subset.antisymm
    · rintro _ ⟨hy, ⟨u,rfl⟩ | ⟨u,rfl⟩⟩
      · exact ((hcross u).mp hy) ▸ hx
      exact ((hq u).2 hy).elim
    exact Set.singleton_subset_iff.mpr ⟨x.property, Or.inl ⟨half,hx⟩⟩
  · intro t
    rw [Path.trans_apply]
    split
    next h =>
      rw [hcross, Subtype.ext_iff]
      change 2 * (t:ℝ) = 1/2 ↔ _
      constructor <;> intro h' <;> linarith
    next h =>
      constructor
      · intro h'
        exact (hq _ |>.2 h').elim
      · intro h'
        linarith
  rw [(F.sides hC).close_arc p q (some x) (fun t => (hp t).2) (fun t => (hq t).2)]
  change mark (F.chart x b) - mark (F.chart x a) = _
  rw [ha,hb,sub_zero]

/-- 非分离简单圈存在只交一次的对偶闭路。证明没有使用曲面的可定向性。 -/
theorem dual [LocallyPathConnectedSpace X] (x : C) (hconn : IsConnected Cᶜ) :
    ∃ (a : X) (p : Path a a), C ∩ Set.range p = {x.val} ∧
      (∀ t : I, p t ∈ C ↔ (t:ℝ) = 1/4) ∧
      (F.sides hC).parity (loopClass F₂ p) = 1 := by
  have hc := hC.isOpen_compl.isConnected_iff_isPathConnected.mp hconn
  obtain ⟨a,p,_,hp⟩ := F.dual_in hC x (W := univ) univ_mem
    (by rwa [show (univ : Set X) \ C = Cᶜ by ext; simp])
  exact ⟨a,p,hp⟩

end LocallyFlat


/-! ## 对称性来自一次共同的横截移动 -/

/-- 无需预先选光滑结构的嵌入闭路。 -/
structure FlatLoop (X : Type*) [TopologicalSpace X] where
  base : X
  path : Path base base
  simple : InjOn path (Iio 1)
  flat : LocallyFlat (Set.range path)

namespace FlatLoop

variable [T2Space X] (c d : FlatLoop X)

def carrier : Set X := Set.range c.path

theorem closed : IsClosed c.carrier := (isCompact_range c.path.continuous).isClosed

def sides := c.flat.sides c.closed

def cls := loopClass F₂ c.path

def value : H1 F₂ X →ₗ[F₂] F₂ := c.sides.parity

def TwoSided : Prop :=
  ∃ H : C(I × I,X), (∀ s, H (s,0) = c.path s) ∧ (∀ s, H (s,1) ∉ c.carrier) ∧
    ∀ t, H (0,t) = H (1,t)

theorem self_zero (h : c.TwoSided) : c.value c.cls = 0 := by
  obtain ⟨H,hb,ho,hc⟩ := h
  exact c.sides.two_sided c.path H hb ho hc

/-- 对同一对曲线，选择与恒等映射同伦的同胚 e，将 d 推成横截于 c。
反向比较只用逆像 e⁻¹(c) 与 d。两次计数的几何点集由 e 双射，
不需要假设交点数对任意扰动不变。 -/
def Movable : Prop :=
  ∃ (e : X ≃ₜ X) (H : C(I × X,X)), (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = e x) ∧
    (∀ j, j < 1 → e (d.path j) ∈ c.carrier → c.sides.Crosses (d.path.map e.continuous) j) ∧
    (∀ j, j < 1 → e.symm (c.path j) ∈ d.carrier →
      d.sides.Crosses (c.path.map e.symm.continuous) j)

theorem movable_of_crossing
    (h : ∀ j, j < 1 → d.path j ∈ c.carrier → c.sides.Crosses d.path j)
    (k : ∀ j, j < 1 → c.path j ∈ d.carrier → d.sides.Crosses c.path j) :
    c.Movable d :=
  ⟨Homeomorph.refl X, ⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ => rfl,h,k⟩

theorem movable_of_disjoint (h : Disjoint c.carrier d.carrier) : c.Movable d :=
  c.movable_of_crossing d (fun j _ hj => (Set.disjoint_left.mp h hj ⟨j,rfl⟩).elim)
    (fun j _ hj => (Set.disjoint_left.mp h ⟨j,rfl⟩ hj).elim)

theorem exchange (h : c.Movable d) : c.value d.cls = d.value c.cls := by
  obtain ⟨e,H,h₀,h₁,hcd,hdc⟩ := h
  let p := d.path.map e.continuous
  let q := c.path.map e.symm.continuous
  have hp : d.cls = loopClass F₂ p := by
    apply free_homotopy F₂ (p := d.path) (q := p)
      (⟨fun z => H (z.1,d.path z.2), by fun_prop⟩ : C(I × I,X))
    · exact fun _ => h₀ _
    · exact fun _ => h₁ _
    intro t
    change H (t,d.path 0) = H (t,d.path 1)
    rw [d.path.source,d.path.target]
  have hq : c.cls = loopClass F₂ q := by
    symm
    apply free_homotopy F₂ (p := q) (q := c.path)
      (⟨fun z => H (z.1,e.symm (c.path z.2)), by fun_prop⟩ : C(I × I,X))
    · exact fun _ => h₀ _
    · exact fun _ => (h₁ _).trans (e.apply_symm_apply _)
    intro t
    change H (t,e.symm (c.path 0)) = H (t,e.symm (c.path 1))
    rw [c.path.source,c.path.target]
  have ip : InjOn p (Iio 1) :=
    fun _ hu _ hv h => d.simple hu hv (e.injective h)
  have iq : InjOn q (Iio 1) :=
    fun _ hu _ hv h => c.simple hu hv (e.symm.injective h)
  have he : c.carrier ∩ Set.range p = e '' (d.carrier ∩ Set.range q) := by
    ext x
    constructor
    · rintro ⟨⟨t,ht⟩,u,rfl⟩
      refine ⟨d.path u, ⟨⟨u,rfl⟩, t, ?_⟩, rfl⟩
      change e.symm (c.path t) = d.path u
      change c.path t = e (d.path u) at ht
      rw [ht,e.symm_apply_apply]
    rintro ⟨y,⟨⟨u,rfl⟩,t,ht⟩,rfl⟩
    refine ⟨⟨t,?_⟩,u,rfl⟩
    change e.symm (c.path t) = d.path u at ht
    rw [← ht,e.apply_symm_apply]
  rw [hp,hq, value, value, c.sides.parity_image p c.closed ip hcd,
    d.sides.parity_image q d.closed iq hdc]
  change ((c.carrier ∩ Set.range p).ncard : F₂) = (d.carrier ∩ Set.range q).ncard
  rw [he,e.injective.injOn.ncard_image]

theorem disjoint_zero (h : Disjoint c.carrier d.carrier) : c.value d.cls = 0 :=
  c.sides.disjoint_zero _ (fun t ht => Set.disjoint_left.mp h ht ⟨t,rfl⟩)

end FlatLoop


/-! ## 从任意简单圈分解下降到整个奇异同调群 -/

/-- 不指定基，不要求各圈同调独立，也不预设分解唯一。 -/
structure Resolution [T2Space X] (A : Set (FlatLoop X)) (z : H1 F₂ X) where
  n : ℕ
  loop : Fin n → FlatLoop X
  mem : ∀ i, loop i ∈ A
  sum : ∑ i, (loop i).cls = z

namespace Resolution

variable [T2Space X] {A : Set (FlatLoop X)} {z : H1 F₂ X}

def empty (A : Set (FlatLoop X)) : Resolution A 0 :=
  ⟨0,Fin.elim0,by simp,by simp⟩

def single (c : FlatLoop X) (hc : c ∈ A) : Resolution A c.cls :=
  ⟨1,fun _ => c,fun _ => hc,by simp⟩

def row (r : Resolution A z) : H1 F₂ X →ₗ[F₂] F₂ :=
  ∑ i, (r.loop i).value

/-- 将一个简单测试圈与分解的各项分别作同一次横截移动。
几何计数的对称性将整条线性泛函从分解的一侧搬到另一侧。 -/
theorem test (r : Resolution A z) (d : FlatLoop X)
    (hd : ∀ c ∈ A, c ≠ d → d.Movable c) : r.row d.cls = d.value z := by
  refine Eq.trans ?_ (congrArg d.value r.sum)
  rw [row,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : r.loop i = d
  · rw [he]
  exact (d.exchange _ (hd _ (r.mem i) he)).symm

/-- 一条可探测的分支只需有一个普通点，且整个支撑的补集连通。
允许分解中存在公共顶点。 -/
def Exposed (r : Resolution A z) : Prop :=
  IsConnected (⋃ i, (r.loop i).carrier)ᶜ ∧
    ∃ i, ∃ x ∈ (r.loop i).carrier, ∀ j, j ≠ i → x ∉ (r.loop j).carrier

/-- 为整个多圈和构造探测闭路。它与指定分支只交一次，并避开其余全部分支。 -/
theorem witness [LocallyPathConnectedSpace X] (r : Resolution A z) (he : r.Exposed) :
    ∃ (a : X) (p : Path a a), r.row (loopClass F₂ p) = 1 := by
  obtain ⟨hc,i,x,hx,hx'⟩ := he
  let K := ⋃ j : {j : Fin r.n // j ≠ i}, (r.loop j.val).carrier
  have hk : IsClosed K := isClosed_iUnion_of_finite (fun j => (r.loop j.val).closed)
  have hw : Kᶜ ∈ 𝓝 x := hk.isOpen_compl.mem_nhds (by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hx' j.val j.property hj)
  have hs : Kᶜ \ (r.loop i).carrier = (⋃ j, (r.loop j).carrier)ᶜ := by
    ext y
    constructor
    · rintro ⟨hy,hyi⟩ h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases hij : j = i
      · exact hyi (hij ▸ hj)
      exact hy (mem_iUnion.mpr ⟨⟨j,hij⟩,hj⟩)
    intro h
    refine ⟨?_,fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)⟩
    intro he
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    exact h (mem_iUnion.mpr ⟨j.val,hj⟩)
  have hconn : IsPathConnected (Kᶜ \ (r.loop i).carrier) := by
    rw [hs]
    exact (isClosed_iUnion_of_finite (fun j => (r.loop j).closed)).isOpen_compl
      |>.isConnected_iff_isPathConnected.mp hc
  obtain ⟨a,p,hp,_,_,h₁⟩ := (r.loop i).flat.dual_in (r.loop i).closed ⟨x,hx⟩ hw hconn
  refine ⟨a,p,?_⟩
  rw [row,LinearMap.sum_apply,Finset.sum_eq_single i]
  · exact h₁
  · intro j _ hj
    exact (r.loop j).sides.disjoint_zero _ fun t ht =>
      hp t (mem_iUnion.mpr ⟨⟨j,hj⟩,ht⟩)
  simp


/-- 两组分解的总配对对称。由此得到与分解选择无关的结论。 -/
theorem interchange {w : H1 F₂ X} (r : Resolution A z) (s : Resolution A w)
    (h : ∀ d ∈ A, ∀ c ∈ A, c ≠ d → d.Movable c) : r.row w = s.row z := by
  refine (congrArg r.row s.sum.symm).trans ?_
  rw [map_sum]
  conv_rhs => unfold row; rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => r.test (s.loop i) (h _ (s.mem i))

end Resolution

/-- 曲线族只负责表示同调类和允许成对横截移动。此时尚未使用
可定向性、非退化性或补集连通性。 -/
structure LoopSystem (X : Type*) [TopologicalSpace X] [T2Space X] where
  curves : Set (FlatLoop X)
  resolves : ∀ z : H1 F₂ X, Nonempty (Resolution curves z)
  move : ∀ d ∈ curves, ∀ c ∈ curves, c ≠ d → d.Movable c

namespace LoopSystem

variable [T2Space X] (D : LoopSystem X)

def resolve (z : H1 F₂ X) := Classical.choice (D.resolves z)

theorem swap (z w : H1 F₂ X) : (D.resolve z).row w = (D.resolve w).row z :=
  (D.resolve z).interchange _ D.move

/-- 先在第二变量上有线性泛函，再由对称性得到第一变量的线性。 -/
def form : LinearMap.BilinForm F₂ (H1 F₂ X) where
  toFun z := (D.resolve z).row
  map_add' z w := by
    apply LinearMap.ext
    intro u
    change (D.resolve (z+w)).row u = (D.resolve z).row u + (D.resolve w).row u
    rw [D.swap (z+w), D.swap z u, D.swap w u,map_add]
  map_smul' a z := by
    apply LinearMap.ext
    intro u
    change (D.resolve (a • z)).row u = a • (D.resolve z).row u
    rw [D.swap (a • z), D.swap z u,map_smul]

theorem symmetric (z w : H1 F₂ X) : D.form z w = D.form w z := D.swap _ _

theorem any_resolution {z : H1 F₂ X} (r : Resolution D.curves z) :
    D.form z = r.row := by
  apply LinearMap.ext
  intro w
  exact (D.swap z w).trans (r.interchange (D.resolve w) D.move).symm

/-- 还可以测试曲线族之外的简单闭路，例如最后选出的短测地线。 -/
theorem test (d : FlatLoop X) (hd : ∀ c ∈ D.curves, c ≠ d → d.Movable c) :
    D.form d.cls = d.value := by
  apply LinearMap.ext
  intro z
  exact (D.swap d.cls z).trans ((D.resolve z).test d hd)

theorem row {d : FlatLoop X} (hd : d ∈ D.curves) : D.form d.cls = d.value :=
  D.test d (D.move _ hd)

/-- 有非零自交的单侧圈时，仍得到对称型，但不能将它交替化。 -/
theorem self_one {d : FlatLoop X} (hd : d ∈ D.curves)
    (H : C(I × I,X)) (hb : ∀ s, H (s,0) = d.path s)
    (ho : ∀ s t, 0 < t → H (s,t) ∉ d.carrier) {i : Option (↥(Set.range d.path))}
    (hi : d.base ∈ d.sides.U i)
    (hf : ∀ᶠ t in 𝓝[>] (0:I), d.sides.side i (H (0,t)) ≠ d.sides.side i (H (1,t))) :
    D.form d.cls d.cls = 1 := by
  rw [D.row hd]
  exact d.sides.one_sided d.path H hb ho hi hf

/-- 每个生成圈可双侧推离时，自交项为零，其余交叉项两两抵消。 -/
theorem alternating (h : ∀ c ∈ D.curves, c.TwoSided) (z : H1 F₂ X) : D.form z z = 0 := by
  let r := D.resolve z
  have hh (s : Finset (Fin r.n)) :
      D.form (∑ i ∈ s, (r.loop i).cls) (∑ i ∈ s, (r.loop i).cls) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := ∑ j ∈ s, (r.loop j).cls
      let x := (r.loop i).cls
      have hx : D.form x x = 0 := by
        unfold x
        rw [D.row (r.mem i)]
        exact (r.loop i).self_zero (h _ (r.mem i))
      rw [Finset.sum_insert hi]
      change D.form (x+y) (x+y) = 0
      rw [map_add D.form, LinearMap.add_apply, map_add, map_add, hx, D.symmetric y x,
        show D.form y y = 0 from ih,zero_add,add_zero,CharTwo.add_self_eq_zero]
  have he := hh Finset.univ
  rwa [r.sum] at he

/-- 非零类有一组支撑补集连通且有普通点的简单圈分解即可。
不要求选出的分解与定义 form 时的选择相同。 -/
def Detectable : Prop :=
  ∀ z : H1 F₂ X, z ≠ 0 → ∃ r : Resolution D.curves z, r.Exposed

theorem nonsingular [LocallyPathConnectedSpace X] (h : D.Detectable) :
    D.form.Nondegenerate := by
  have hl (z : H1 F₂ X) (hz : ∀ w, D.form z w = 0) : z = 0 := by
    by_contra hn
    obtain ⟨r,he⟩ := h z hn
    obtain ⟨a,p,hp⟩ := r.witness he
    have h₀ := hz (loopClass F₂ p)
    rw [D.any_resolution r,hp] at h₀
    exact one_ne_zero h₀
  exact ⟨hl,fun z hz => hl z (fun w => (D.symmetric _ _).trans (hz w))⟩

end LoopSystem


namespace Resolution

variable [T2Space X] {A : Set (FlatLoop X)}

theorem exposed_single (c : FlatLoop X) (hc : c ∈ A) (h : IsConnected c.carrierᶜ) :
    (Resolution.single c hc).Exposed := by
  constructor
  · simpa only [single,iUnion_const] using h
  refine ⟨(0 : Fin 1),c.base,⟨0,c.path.source⟩,?_⟩
  intro j hj
  exact (hj (Subsingleton.elim (α := Fin 1) _ _)).elim

end Resolution

namespace LoopSystem

variable [T2Space X]

/-- 若非零类各自已有一个非分离单圈代表，无须先证明它们构成基。 -/
def SingleReps (A : Set (FlatLoop X)) : Prop :=
  ∀ z : H1 F₂ X, z ≠ 0 → ∃ c ∈ A, c.cls = z ∧ IsConnected c.carrierᶜ

theorem single_resolution {A : Set (FlatLoop X)} (h : SingleReps A)
    (z : H1 F₂ X) (hz : z ≠ 0) : ∃ r : Resolution A z, r.Exposed := by
  obtain ⟨c,hc,rfl,hs⟩ := h z hz
  exact ⟨Resolution.single c hc,Resolution.exposed_single c hc hs⟩

/-- 有上述可探测分解即可同时构造生成族和非退化性证据。 -/
def of_resolution (A : Set (FlatLoop X))
    (h : ∀ z : H1 F₂ X, z ≠ 0 → ∃ r : Resolution A z, r.Exposed)
    (hm : ∀ d ∈ A, ∀ c ∈ A, c ≠ d → d.Movable c) : LoopSystem X where
  curves := A
  resolves z := by
    by_cases hz : z = 0
    · subst z
      exact ⟨Resolution.empty A⟩
    exact ⟨(h z hz).choose⟩
  move := hm

end LoopSystem

section Pair

variable {Y : Type*} [MetricSpace Y]

def FlatLoop.ofGeodesic (c : ClosedGeodesic Y) (hc : Pair.Simple c)
    (hf : LocallyFlat (Pair.Trace c)) : FlatLoop Y where
  base := c.base
  path := c.path
  simple := fun _ hu _ hv h => hc ⟨bot_le,hu⟩ ⟨bot_le,hv⟩ h
  flat := hf

/-- 对接几何相交对定理。对外部测地线只需相对于生成圈族可横截移动。
非退化性由实际对偶闭路给出，交替性由双侧推离给出。 -/
def LoopSystem.pairing [LocallyPathConnectedSpace Y] (D : LoopSystem Y)
    (h : D.Detectable) (hor : ∀ c ∈ D.curves, c.TwoSided)
    (hg : ∀ c : ClosedGeodesic Y, ∀ hc : Pair.Simple c,
      ∃ hf : LocallyFlat (Pair.Trace c), ∀ d ∈ D.curves,
        d ≠ FlatLoop.ofGeodesic c hc hf → (FlatLoop.ofGeodesic c hc hf).Movable d) :
    Pair.Intersection Y where
  form := D.form
  nonsingular := D.nonsingular h
  alternating := D.alternating hor
  disjoint_zero := by
    intro c d hc hd hcd
    obtain ⟨fc,hm⟩ := hg c hc
    obtain ⟨fd,_⟩ := hg d hd
    let a := FlatLoop.ofGeodesic c hc fc
    let b := FlatLoop.ofGeodesic d hd fd
    change D.form a.cls b.cls = 0
    rw [D.test a hm]
    exact a.disjoint_zero b hcd

/-- 特例入口。不输入任何基、秩、交矩阵或对偶曲线。 -/
def pairing_of_nonseparating [LocallyPathConnectedSpace Y]
    (h : LoopSystem.SingleReps (Set.univ : Set (FlatLoop Y)))
    (hm : ∀ c d : FlatLoop Y, d ≠ c → c.Movable d)
    (hor : ∀ c : FlatLoop Y, c.TwoSided)
    (hg : ∀ c : ClosedGeodesic Y, Pair.Simple c → LocallyFlat (Pair.Trace c)) :
    Pair.Intersection Y :=
  (LoopSystem.of_resolution _ (LoopSystem.single_resolution h) (fun d _ c _ => hm d c)).pairing
    (LoopSystem.single_resolution h) (fun c _ => hor c)
    (fun c hc => ⟨hg c hc, fun d _ => hm _ d⟩)

end Pair

end BKP.Intersection
