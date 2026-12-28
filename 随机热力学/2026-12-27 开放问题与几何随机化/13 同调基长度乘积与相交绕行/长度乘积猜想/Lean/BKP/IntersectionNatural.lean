module

public import BKP.IntersectionSpan
public import BKP.SeamFlat

/-!
# 共同开集上的交数自然性

将第一变量分解为光滑简单圈。第二变量可以是任意同调类。
开嵌入逐点可微即可，不需要逆映射可微，也不需要保距。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Topology
open scoped Topology

open scoped ContDiff Bundle


namespace LocallyFlat

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- 同一条曲线在两个环境中的局部平直化，只需开嵌入。 -/
theorem transport {C : Set X} {D : Set Y} {F : Set Z}
    (flat : LocallyFlat D) {f : X → Y} {g : X → Z}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (he : ∀ x, x ∈ C ↔ f x ∈ D) (he' : g '' C = F) : LocallyFlat F := by
  subst F
  rintro _ ⟨x,hx,rfl⟩
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨e,hs,hu⟩ := flat _ ((he x).mp hx)
  let r := hg.toOpenPartialHomeomorph g
  let s := hf.toOpenPartialHomeomorph f
  have hm (z) : z ∈ r.source := mem_univ z
  refine ⟨r.symm.trans (s.trans e),⟨r.map_source (hm x),?_⟩,?_⟩
  · change r.symm (r x) ∈ (s.trans e).source
    rw [r.left_inv (hm x)]
    exact ⟨mem_univ x,hs⟩
  intro z hz
  have h0 : f (r.symm z) ∈ e.source := hz.2.2
  change z ∈ g '' C ↔ (e (f (r.symm z))).2 = 0
  rw [← hu _ h0,← he]
  constructor
  · rintro ⟨w,hw,rfl⟩
    change r.symm (r w) ∈ C
    rwa [r.left_inv (hm w)]
  exact fun h => ⟨r.symm z,h,r.right_inv hz.1⟩

end LocallyFlat

local notation "J" => 𝓘(ℝ, Plane)
local notation "L₁" => 𝓘(ℝ, ℝ)
variable {M Y : Type*} [MetricSpace M] [ChartedSpace Plane M] [MetricSpace Y]
  [ChartedSpace Plane Y] {U : Set M}

/-- 开集上的逐点可微性用局部延拓表述，无需固定子类型上的流形实例。 -/
def DiffOpen (j : C(↥U,Y)) : Prop :=
  ∀ x : ↥U, ∃ f : M → Y, MDifferentiableAt J J f x.val ∧
    ∀ᶠ z in 𝓝 x, f z.val = j z

theorem diffOpen_of_on {f : M → Y} (hu : IsOpen U) (hf : MDifferentiableOn J J f U)
    {j : C(↥U,Y)} (hj : ∀ x, j x = f x.val) : DiffOpen j :=
  fun x => ⟨f,hf.mdifferentiableAt (hu.mem_nhds x.property),
    Eventually.of_forall fun z => (hj z).symm⟩

variable [IsManifold J ∞ M]

/-- 逐点可微的开嵌入将光滑简单圈送到测试圈。 -/
def TestLoop.onOpen (c : Rounding.SmoothSimple (Subtype.val : ↥U → M))
    (j : C(↥U,Y)) (hj : IsOpenEmbedding j) (hd : DiffOpen j) : TestLoop Y where
  base := j c.base
  path := c.path.map j.continuous
  simple := fun _ h _ h' e => c.simple ⟨bot_le,h⟩ ⟨bot_le,h'⟩ (hj.injective e)
  diff t := by
    obtain ⟨f,hf,he⟩ := hd (Rounding.run c.path t)
    have hg := (c.contMDiff continuous_subtypeVal t).mdifferentiableAt (by simp)
    apply (hf.comp t hg).congr_of_eventuallyEq
    filter_upwards [(Rounding.run_continuous c.path).continuousAt.eventually he] with u hu
    exact hu.symm

theorem preimage_range {X Y Z : Type*} {f : X → Y} (hf : Function.Injective f)
    (c : Z → X) (x : X) : x ∈ Set.range c ↔ f x ∈ Set.range (fun t => f (c t)) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩
  rintro ⟨t,h⟩
  exact ⟨t,hf h⟩

variable [CompactSpace M] [Nonempty M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace Y] [Nonempty Y] [IsManifold J ∞ Y]
  [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun y : Y => TangentSpace J y)]
  [IsRiemannianManifold J Y]

/-- 共同开集上交数只依赖内点。开集可以断开，也允许单侧圈。 -/
theorem surfaceForm_natural (hu : IsOpen U) (j : C(↥U,Y))
    (hj : IsOpenEmbedding j) (hd : DiffOpen j) (u v : H1 F₂ ↥U) :
    surfaceForm M (induced F₂ (Seam.into U) u) (induced F₂ (Seam.into U) v) =
    surfaceForm Y (induced F₂ j u) (induced F₂ j v) := by
  let f := Seam.into U
  let A := (surfaceForm M).flip (induced F₂ f v) |>.comp (induced F₂ f)
  let B := (surfaceForm Y).flip (induced F₂ j v) |>.comp (induced F₂ j)
  suffices h : A = B from DFunLike.congr_fun h u
  apply ext_on_simple hu
  intro c
  let m := Seam.liftLoop c
  let y := TestLoop.onOpen c j hj hd
  have hf : IsOpenEmbedding f := hu.isOpenEmbedding_subtypeVal
  have hm : ∀ z, z ∈ Set.range c.path ↔ f z ∈ Seam.carrier m :=
    preimage_range hf.injective c.path
  have hy : ∀ z, z ∈ Set.range c.path ↔ j z ∈ Set.range y.path :=
    preimage_range hj.injective c.path
  have him : j '' Set.range c.path = Set.range y.path := (Set.range_comp j c.path).symm
  have hm' := Seam.flat m
  have hy' := hm'.transport hf hj hm him
  let S := hm'.sides (isCompact_range m.path.continuous).isClosed
  let T := hy'.sides (isCompact_range y.path.continuous).isClosed
  change surfaceForm M (induced F₂ f (loopClass F₂ c.path)) _ =
    surfaceForm Y (induced F₂ j (loopClass F₂ c.path)) _
  rw [induced_loop,induced_loop]
  change surfaceForm M (Seam.cls m) _ = surfaceForm Y y.cls _
  rw [surfaceForm_seam m S,surfaceForm_test y T]
  exact Sides.transported S T f j hf hj hm hy v

end BKP.Intersection
