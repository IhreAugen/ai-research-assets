module

public import BKP.IntersectionExchange

/-!
# 由简单多边形构造模二交形式

交换定理使各个图支撑分解定义的泛函相同。非退化性来自穿过首圈一次的闭路，
只在交替性这一步才需要排除单侧自交。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


open GraphResolution

variable {X : Type*} [MetricSpace X]

/-- 由局部径向图和全局有限图分解构造奇异同调上的交数。 -/
structure PolygonData (X : Type*) [MetricSpace X] where
  charts : ∀ x : X, Nonempty (RayChart x)
  resolve : GeometricResolution X

namespace PolygonData

variable (D : PolygonData X)

include D in
theorem flat : FlatPolygons X := flatPolygons_of_rayCharts D.charts

include D in
theorem exposed_at (z : H1 F₂ X) (hz : z ≠ 0) :
    ∃ r : Resolution (polygons X) z, r.Exposed := exposed D.resolve D.flat z hz

open Classical in
def resolution (z : H1 F₂ X) : Resolution (polygons X) z :=
  if h : z = 0 then h.symm ▸ Resolution.empty _ else (D.exposed_at z h).choose

include D in
/-- 一个任意简单多边形测试圈可以与任意分解逐项交换。 -/
theorem test {z : H1 F₂ X} (r : Resolution (polygons X) z) (d : FlatLoop X)
    (hd : Polygonal d.path) : r.row d.cls = d.value z := by
  refine Eq.trans ?_ (congrArg d.value r.sum)
  rw [Resolution.row,LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (r.loop i).exchange_polygons d D.charts (r.mem i) hd

include D in
theorem interchange {z w : H1 F₂ X} (r : Resolution (polygons X) z)
    (s : Resolution (polygons X) w) : r.row w = s.row z := by
  refine (congrArg r.row s.sum.symm).trans ?_
  rw [map_sum]
  conv_rhs => unfold Resolution.row; rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => D.test r _ (s.mem i)

theorem swap (z w : H1 F₂ X) : (D.resolution z).row w = (D.resolution w).row z :=
  D.interchange _ _

/-- 右变量的线性来自奇异链上的共链构造，左变量的线性由几何交换推出。 -/
def form : LinearMap.BilinForm F₂ (H1 F₂ X) where
  toFun z := (D.resolution z).row
  map_add' z w := by
    apply LinearMap.ext
    intro u
    change (D.resolution (z+w)).row u = (D.resolution z).row u + (D.resolution w).row u
    rw [D.swap (z+w),D.swap z u,D.swap w u,map_add]
  map_smul' a z := by
    apply LinearMap.ext
    intro u
    change (D.resolution (a • z)).row u = a • (D.resolution z).row u
    rw [D.swap (a • z),D.swap z u,map_smul]

theorem symmetric (z w : H1 F₂ X) : D.form z w = D.form w z := D.swap _ _

theorem any_resolution {z : H1 F₂ X} (r : Resolution (polygons X) z) :
    D.form z = r.row := by
  apply LinearMap.ext
  intro w
  exact (D.swap z w).trans (D.interchange r (D.resolution w)).symm

theorem row (c : FlatLoop X) (hc : Polygonal c.path) : D.form c.cls = c.value := by
  apply LinearMap.ext
  intro z
  exact (D.swap c.cls z).trans (D.test (D.resolution z) c hc)

/-- 第一条圈取实际的横截交点计数泛函。第二条圈不要求是多边形。 -/
theorem transverse (c d : FlatLoop X) (hc : Polygonal c.path)
    (h : ∀ t, t < 1 → d.path t ∈ c.carrier → c.sides.Crosses d.path t) :
    D.form c.cls d.cls = (c.carrier ∩ d.carrier).ncard := by
  rw [D.row c hc]
  exact c.sides.parity_image d.path c.closed d.simple h

theorem disjoint (c d : FlatLoop X) (hc : Polygonal c.path)
    (h : Disjoint c.carrier d.carrier) : D.form c.cls d.cls = 0 := by
  rw [D.row c hc]
  exact c.disjoint_zero d h

theorem nonsingular [LocallyPathConnectedSpace X] : D.form.Nondegenerate := by
  have hl (z : H1 F₂ X) (hz : ∀ w, D.form z w = 0) : z = 0 := by
    by_contra hn
    obtain ⟨r,he⟩ := D.exposed_at z hn
    obtain ⟨a,p,hp⟩ := r.witness he
    have h₀ := hz (loopClass F₂ p)
    rw [D.any_resolution r,hp] at h₀
    exact one_ne_zero h₀
  exact ⟨hl,fun z hz => hl z (fun w => (D.symmetric _ _).trans (hz w))⟩

theorem self_one (c : FlatLoop X) (hc : Polygonal c.path)
    (H : C(I × I,X)) (hb : ∀ s, H (s,0) = c.path s)
    (ho : ∀ s t, 0 < t → H (s,t) ∉ c.carrier) {i : c.Index}
    (hi : c.base ∈ c.sides.U i)
    (hf : ∀ᶠ t in 𝓝[>] (0:I), c.sides.side i (H (0,t)) ≠ c.sides.side i (H (1,t))) :
    D.form c.cls c.cls = 1 := by
  rw [D.row c hc]
  exact c.sides.one_sided c.path H hb ho hi hf

/-- 特征二下，自交函数可加。以后只需在任何一组几何生成元上验证自交零。 -/
theorem self_add (z w : H1 F₂ X) :
    D.form (z+w) (z+w) = D.form z z + D.form w w := by
  rw [map_add D.form,LinearMap.add_apply,map_add,map_add,D.symmetric w z]
  have H : ∀ a b c : F₂, a+b+(b+c) = a+c := by decide
  exact H _ _ _

def selfMap : H1 F₂ X →ₗ[F₂] F₂ where
  toFun z := D.form z z
  map_add' := D.self_add
  map_smul' a z := by
    change D.form (a • z) (a • z) = a • D.form z z
    rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) a with rfl|rfl <;> simp

theorem alternating (h : ∀ c ∈ polygons X, c.TwoSided) (z : H1 F₂ X) :
    D.form z z = 0 := by
  let r := D.resolution z
  change D.selfMap z = 0
  calc
    D.selfMap z = D.selfMap (∑ i, (r.loop i).cls) := congrArg D.selfMap r.sum.symm
    _ = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      change D.form (r.loop i).cls (r.loop i).cls = _
      rw [D.row _ (r.mem i)]
      exact (r.loop i).self_zero (h _ (r.mem i))

include D in
theorem geodesic_flat (c : ClosedGeodesic X) (hc : Pair.Simple c) :
    LocallyFlat (Pair.Trace c) :=
  D.flat ⟨c.base,c.path,hc,geodesic_polygonal c⟩

theorem geodesic_row (c : ClosedGeodesic X) (hc : Pair.Simple c) :
    D.form (Pair.Cls c) = (FlatLoop.ofGeodesic c hc (D.geodesic_flat c hc)).value :=
  D.row (FlatLoop.ofGeodesic c hc (D.geodesic_flat c hc)) (geodesic_polygonal c)

theorem geodesic_disjoint (c d : ClosedGeodesic X) (hc : Pair.Simple c) (hd : Pair.Simple d)
    (h : Disjoint (Pair.Trace c) (Pair.Trace d)) : D.form (Pair.Cls c) (Pair.Cls d) = 0 :=
  D.disjoint (FlatLoop.ofGeodesic c hc (D.geodesic_flat c hc))
    (FlatLoop.ofGeodesic d hd (D.geodesic_flat d hd)) (geodesic_polygonal c) h

def pairing [LocallyPathConnectedSpace X] (h : ∀ c ∈ polygons X, c.TwoSided) :
    Pair.Intersection X :=
  ⟨D.form,D.nonsingular,D.alternating h,D.geodesic_disjoint⟩

end PolygonData


namespace PolygonData

variable (D : PolygonData X)

/-- 在一组简单闭测地线基上验证自交即足够。 -/
theorem self_zero_of_basis {ι : Type*} (B : Module.Basis ι F₂ (H1 F₂ X))
    (c : ι → ClosedGeodesic X) (hb : ∀ i, Pair.Cls (c i) = B i)
    (hs : ∀ i, Pair.Simple (c i))
    (hz : ∀ (γ : ClosedGeodesic X) (hγ : Pair.Simple γ),
      (FlatLoop.ofGeodesic γ hγ (D.geodesic_flat γ hγ)).value (Pair.Cls γ) = 0)
    (z : H1 F₂ X) : D.form z z = 0 := by
  have hm : D.selfMap = 0 := by
    apply B.ext
    intro i
    change D.form (B i) (B i) = 0
    rw [← hb i,D.geodesic_row (c i) (hs i)]
    exact hz (c i) (hs i)
  change D.selfMap z = 0
  rw [hm,LinearMap.zero_apply]

end PolygonData

section Surface

open scoped Bundle ContDiff
open Manifold Bundle

local notation "J₀" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]

theorem surfaceData (h : Pair.DiagonalC2 M) (r : GeometricResolution M) : PolygonData M :=
  ⟨rayCharts_of_diagonal h,r⟩

/-- 在真实黎曼曲面上，只要具备有限图分解，便有非退化的对称交形式。
即使不可定向，配对仍成立。 -/
theorem surface_nonsingular (h : Pair.DiagonalC2 M) (r : GeometricResolution M) :
    (surfaceData h r).form.Nondegenerate := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  exact (surfaceData h r).nonsingular

/-- 已去除横截移动假设。最后一项只要求每条简单多边形可作闭合推离。 -/
def surfacePairing (h : Pair.DiagonalC2 M) (r : GeometricResolution M)
    (hor : ∀ c ∈ polygons M, c.TwoSided) : Pair.Intersection M := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Plane M
  exact (surfaceData h r).pairing hor

end Surface

end BKP.Intersection
