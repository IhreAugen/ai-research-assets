module

public import BKP.IntersectionTransport

/-!
# 任意开集的模二同调由光滑简单闭路生成

开集不必连通，也不要求其自身的距离内在。先在每个可求长路径分量内选基点，
对所有可求长路径同时构造原函数。局部比较再将端点差公式推广到一般奇异边。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Topology
open scoped Topology

open scoped Bundle ContDiff ENNReal

namespace Rectifiable

variable {X V : Type*} [MetricSpace X] [AddCommGroup V] [Module F₂ V]


/-- 按有限长度可达性分组；即使开集断开也能独立选取同一个分量基点。 -/
def sources (x : X) : Set X := {a | ∃ p : Path a x, p.length ≠ ⊤}

theorem nonempty (x : X) : (sources x).Nonempty := ⟨x,Path.refl x,by simp⟩

theorem same {x y : X} (p : Path x y) (hp : p.length ≠ ⊤) : sources x = sources y := by
  ext a
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q.trans p,by rw [Path.length_trans]; exact ENNReal.add_ne_top.mpr ⟨hq,hp⟩⟩
  rintro ⟨q,hq⟩
  exact ⟨q.trans p.symm,by rw [Path.length_trans,Path.length_symm]; exact ENNReal.add_ne_top.mpr ⟨hq,hp⟩⟩

theorem primitive (E : ChainsMod F₂ X →ₗ[F₂] V)
    (hn : ∀ {x : X} (p : Path x x), p.length ≠ ⊤ → E (edge F₂ p.toContinuousMap) = 0) :
    ∃ g : X → V, ∀ {x y : X} (p : Path x y), p.length ≠ ⊤ →
      E (edge F₂ p.toContinuousMap) = g y - g x := by
  classical
  let b := fun x : X => (nonempty x).some
  have hb (x) : ∃ p : Path (b x) x, p.length ≠ ⊤ := (nonempty x).some_mem
  choose q hq using hb
  refine ⟨fun x => E (edge F₂ (q x).toContinuousMap),?_⟩
  intro x y p hp
  have h₀ : b x = b y := by
    unfold b
    congr 1
    exact same p hp
  let w := (q y).cast h₀ rfl
  have hf : (((q x).trans p).trans w.symm).length ≠ ⊤ := by
    rw [Path.length_trans,Path.length_trans,Path.length_symm]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hq _,hp⟩,hq y⟩
  have he := hn _ hf
  rw [Singular.join,Singular.join,Singular.reverse,map_add,map_add,map_neg,← sub_eq_add_neg,
    sub_eq_zero] at he
  exact eq_sub_of_add_eq' he

/-- 开集上一点附近，任意边都与同端点可求长边相等。 -/
def LocallyRectifiable (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ W ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ W) →
    ∃ q : Path a b, q.length ≠ ⊤ ∧ edge F₂ q.toContinuousMap = edge F₂ p.toContinuousMap

theorem zero_of_loops (h : LocallyRectifiable X) (L : H1 F₂ X →ₗ[F₂] V)
    (hn : ∀ {x : X} (p : Path x x), p.length ≠ ⊤ → L (loopClass F₂ p) = 0) : L = 0 := by
  obtain ⟨E,hE⟩ := LinearMap.exists_extend L
  have he {x : X} (p : Path x x) (hp : p.length ≠ ⊤) :
      E (edge F₂ p.toContinuousMap) = 0 := by
    have hh := hn p hp
    rw [← hE] at hh
    exact hh
  obtain ⟨g,hg⟩ := primitive E he
  apply LinearMap.ext
  intro u
  rw [← hE]
  refine Germ.zero_on_cycles E g ?_ u
  intro x
  obtain ⟨W,hW,hw⟩ := h x
  refine ⟨W,hW,?_⟩
  intro a b p hp
  obtain ⟨q,hq,he⟩ := hw p hp
  rw [← he,hg q hq]

open Metric

theorem local_null [ChartedSpace Plane X] (x : X) :
    ∃ W ∈ 𝓝 x, ∀ {a : X} (p : Path a a), (∀ t, p t ∈ W) → loopClass F₂ p = 0 := by
  let e := chartAt Plane x
  have hx : x ∈ e.source := mem_chart_source Plane x
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r,
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx,mem_ball_self hr⟩,?_⟩
  exact fun p hp => vanish_in_chart F₂ e (convex_ball _ _) hs p hp

/-- 先在子空间取可收缩坐标盘，再在环境中缩小球以保证连接路径不离开开集。 -/
theorem on_open [ChartedSpace Plane X] (hi : Intrinsic X) {U : Set X} (hu : IsOpen U) :
    LocallyRectifiable (↥U) := by
  let _ : ChartedSpace Plane (↥U) :=
    TopologicalSpace.Opens.instChartedSpace (H := Plane) (⟨U,hu⟩ : TopologicalSpace.Opens X)
  intro x
  obtain ⟨W,hw,hW⟩ := local_null x
  have him : Subtype.val '' W ∈ 𝓝 x.val := hu.isOpenMap_subtypeVal.image_mem_nhds hw
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp him
  refine ⟨W ∩ ball x (r/4),inter_mem hw (ball_mem_nhds _ (by positivity)),?_⟩
  intro a b p hp
  have ha : dist a.val x.val < r/4 := by
    have he := (hp 0).2
    rw [p.source] at he
    exact he
  have hb : dist b.val x.val < r/4 := by
    have he := (hp 1).2
    rw [p.target] at he
    exact he
  obtain ⟨q,hq⟩ := hi.path_lt (show dist a.val b.val < r/2 by
    linarith [dist_triangle_right a.val b.val x.val])
  have hv (t : I) : q t ∈ Subtype.val '' W :=
    hsub (show dist (q t) x.val < r by
      linarith [Represent.in_ball_of_length_lt hq t,dist_triangle (q t) a.val x.val])
  have hm (t : I) : q t ∈ U := by
    obtain ⟨y,_,he⟩ := hv t
    exact he ▸ y.property
  let Q : Path a b := ⟨⟨fun t => ⟨q t,hm t⟩, q.continuous.subtype_mk hm⟩,
    Subtype.ext q.source,Subtype.ext q.target⟩
  have hQ (t : I) : Q t ∈ W := by
    obtain ⟨y,hy,he⟩ := hv t
    exact (show y = Q t from Subtype.ext he) ▸ hy
  refine ⟨Q,(hq.trans ENNReal.ofReal_lt_top).ne,?_⟩
  have hz := congrArg Subtype.val (hW (Q.trans p.symm) (by
    intro t
    rw [Path.trans_apply]
    split
    · exact hQ _
    · exact (hp _).1))
  change edge F₂ (Q.trans p.symm).toContinuousMap = 0 at hz
  rw [Singular.join,Singular.reverse,← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

end Rectifiable

local notation "J" => 𝓘(ℝ, Plane)
variable {M W : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] [CompactSpace M]
  {U : Set M} [AddCommGroup W] [Module F₂ W]

/-- 在任意开集的所有光滑单圈上为零，便在整个一维同调上为零。 -/
theorem zero_on_simple (hu : IsOpen U) (L : H1 F₂ ↥U →ₗ[F₂] W)
    (h : ∀ c : Rounding.SmoothSimple (Subtype.val : ↥U → M), L (loopClass F₂ c.path) = 0) :
    L = 0 := by
  apply Rectifiable.zero_of_loops (Rectifiable.on_open riemannian_intrinsic hu)
  intro x p hp
  obtain ⟨n,c,he,_⟩ := Rounding.surface_simple_loops (Diagonal.diagonal_smooth M) hu p hp
    (show (0:ℝ) < 1 by norm_num)
  rw [← he,map_sum]
  exact Finset.sum_eq_zero fun i _ => h (c i)

theorem ext_on_simple (hu : IsOpen U) (L R : H1 F₂ ↥U →ₗ[F₂] W)
    (h : ∀ c : Rounding.SmoothSimple (Subtype.val : ↥U → M),
      L (loopClass F₂ c.path) = R (loopClass F₂ c.path)) :
    L = R := by
  apply sub_eq_zero.mp
  exact zero_on_simple hu (L-R) fun c => sub_eq_zero.mpr (h c)

theorem span_simple (hu : IsOpen U) :
    Submodule.span F₂ (Set.range (fun c : Rounding.SmoothSimple (Subtype.val : ↥U → M) =>
      loopClass F₂ c.path)) = ⊤ := by
  let S := Submodule.span F₂ (Set.range (fun c : Rounding.SmoothSimple (Subtype.val : ↥U → M) =>
    loopClass F₂ c.path))
  have h : S.mkQ = 0 := zero_on_simple hu S.mkQ (fun c =>
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨c,rfl⟩))
  apply top_unique
  intro x _
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact DFunLike.congr_fun h x

end BKP.Intersection
