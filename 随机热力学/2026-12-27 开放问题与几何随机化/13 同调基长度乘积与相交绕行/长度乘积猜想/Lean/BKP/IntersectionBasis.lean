module

public import BKP.IntersectionOrient

/-!
# 用简单基确定实际同调交数

不预设有限图分解。几何交换定理在基上给出对称型，且每条简单测地线的
整行都由其像的侧别泛函给出。非退化性只需由闭路实现对偶基上面的取值。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Segments Singular Manifold Bundle
open scoped Topology

open scoped Bundle ContDiff
open GraphResolution

local notation "J₀" => 𝓘(ℝ, Plane)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J₀ ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]


namespace GeodesicBasis

variable (B : GeodesicBasis M)

/-- 沿每个基圈选择一套局部侧别。 -/
def flat (i : Fin B.n) : FlatLoop M :=
  FlatLoop.ofGeodesic (B.loop i) (B.simple i)
    (geodesic_flat (Diagonal.diagonal_C2 M) _ (B.simple i))

theorem flat_cls (i : Fin B.n) : (B.flat i).cls = B.basis i := B.cls i

theorem polygon (i : Fin B.n) : Polygonal (B.flat i).path := geodesic_polygonal (B.loop i)

/-- 用基圈的侧别泛函作行。基上交换成立，随后由双线性推广到任意类。 -/
def form : LinearMap.BilinForm F₂ (H1 F₂ M) :=
  B.basis.constr F₂ (fun i => (B.flat i).value)

theorem on_basis (i : Fin B.n) : B.form (B.basis i) = (B.flat i).value :=
  B.basis.constr_basis F₂ _ _

theorem symmetric (z w : H1 F₂ M) : B.form z w = B.form w z := by
  have he : B.form = B.form.flip := by
    apply B.basis.ext
    intro i
    apply B.basis.ext
    intro j
    change B.form (B.basis i) (B.basis j) = B.form (B.basis j) (B.basis i)
    rw [B.on_basis,B.on_basis,← B.flat_cls i,← B.flat_cls j]
    exact (B.flat i).exchange_polygons (B.flat j)
      (rayCharts_of_diagonal (Diagonal.diagonal_C2 M)) (B.polygon i) (B.polygon j)
  exact congrArg (fun a : LinearMap.BilinForm F₂ (H1 F₂ M) => a z w) he

theorem row (c : FlatLoop M) (hc : Polygonal c.path) : B.form c.cls = c.value := by
  apply B.basis.ext
  intro i
  rw [B.symmetric,B.on_basis,← B.flat_cls i]
  exact (B.flat i).exchange_polygons c
    (rayCharts_of_diagonal (Diagonal.diagonal_C2 M)) (B.polygon i) hc

theorem disjoint (c d : ClosedGeodesic M) (hc : Pair.Simple c) (hd : Pair.Simple d)
    (h : Disjoint (Pair.Trace c) (Pair.Trace d)) : B.form (Pair.Cls c) (Pair.Cls d) = 0 := by
  let a := FlatLoop.ofGeodesic c hc (geodesic_flat (Diagonal.diagonal_C2 M) c hc)
  let b := FlatLoop.ofGeodesic d hd (geodesic_flat (Diagonal.diagonal_C2 M) d hd)
  change B.form a.cls b.cls = 0
  rw [B.row a (geodesic_polygonal c)]
  exact a.disjoint_zero b h

/-- 构造与表示基无关。 -/
theorem unique (D : GeodesicBasis M) : B.form = D.form := by
  apply B.basis.ext
  intro i
  rw [B.on_basis,← B.flat_cls i,D.row (B.flat i) (B.polygon i)]

def selfMap : H1 F₂ M →ₗ[F₂] F₂ where
  toFun z := B.form z z
  map_add' z w := by
    rw [map_add B.form,LinearMap.add_apply,map_add,map_add,B.symmetric w z]
    exact (show ∀ a b c : F₂, a+b+(b+c) = a+c by decide) _ _ _
  map_smul' a z := by
    change B.form (a • z) (a • z) = a • B.form z z
    rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) a with rfl|rfl <;> simp

theorem alternating (ho : SurfaceOrientable M)
    (bands : ∀ c : Seam.Loop M, Nonempty (Tube.Band c)) (z : H1 F₂ M) :
    B.form z z = 0 := by
  have he : B.selfMap = 0 := by
    apply B.basis.ext
    intro i
    change B.form (B.basis i) (B.basis i) = 0
    rw [B.on_basis,← B.flat_cls i]
    obtain ⟨T⟩ := bands (geodesicLoop (B.loop i) (B.simple i))
    exact AreaForm.band_parity T ho (B.flat i).sides
  change B.selfMap z = 0
  rw [he,LinearMap.zero_apply]

/-- 一个闭路和只要在基圈上给定所需交数，它就表示相应的同调泛函。 -/
theorem realizes {z : H1 F₂ M} {L : H1 F₂ M →ₗ[F₂] F₂}
    (h : ∀ i, (B.flat i).value z = L (B.basis i)) : B.form z = L := by
  apply B.basis.ext
  intro i
  rw [B.symmetric,B.on_basis,h]

theorem nonsingular_of_surjective (h : Function.Surjective B.form) :
    B.form.Nondegenerate := by
  have hr (z : H1 F₂ M) (hz : ∀ w, B.form w z = 0) : z = 0 := by
    apply B.basis.repr.injective
    ext i
    obtain ⟨w,hw⟩ := h (B.basis.coord i)
    have he := hz w
    rw [hw] at he
    rw [map_zero,zero_apply]
    exact he
  exact ⟨fun z hz => hr z (fun w => (B.symmetric w z).trans (hz w)),hr⟩

end GeodesicBasis

end BKP.Intersection
