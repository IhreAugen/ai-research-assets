module

public import BKP.IntersectionSupported

/-!
# 拓扑开嵌入下的交数自然性

不要求开嵌入或逆映射可微。第一变量取源曲面的光滑单圈，第二变量取目标曲面的光滑单圈。
任一边的配对非零时，另一边相应的曲线类和侧别泛函均非零，由余维一唯一性识别。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Topology
open scoped Topology

open scoped ContDiff Bundle


local notation "J" => 𝓘(ℝ, Plane)
variable {M Y : Type*} [MetricSpace M] [ChartedSpace Plane M] [IsManifold J ∞ M]
  [CompactSpace M] [Nonempty M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] {U : Set M}

section Transfer
variable [TopologicalSpace Y] [T2Space Y]

/-- 在源面上由光滑单圈读出的交数，可由目标空间上的局部侧别计算。 -/
theorem open_sides (hu : IsOpen U) (j : C(↥U,Y)) (hj : IsOpenEmbedding j)
    (c : Rounding.SmoothSimple (Subtype.val : ↥U → M)) :
    ∃ T : Sides (Set.range (c.path.map j.continuous))
      (Option ↥(Set.range (c.path.map j.continuous))), ∀ v : H1 F₂ ↥U,
    surfaceForm M (induced F₂ (Seam.into U) (loopClass F₂ c.path))
      (induced F₂ (Seam.into U) v) = T.parity (induced F₂ j v) := by
  let f := Seam.into U
  let m := Seam.liftLoop c
  let p := c.path.map j.continuous
  have hf : IsOpenEmbedding f := hu.isOpenEmbedding_subtypeVal
  have hm : ∀ z, z ∈ Set.range c.path ↔ f z ∈ Seam.carrier m :=
    preimage_range hf.injective c.path
  have hy : ∀ z, z ∈ Set.range c.path ↔ j z ∈ Set.range p :=
    preimage_range hj.injective c.path
  have him : j '' Set.range c.path = Set.range p := (Set.range_comp j c.path).symm
  have hm' := Seam.flat m
  have hy' := hm'.transport hf hj hm him
  let S := hm'.sides (isCompact_range m.path.continuous).isClosed
  let T := hy'.sides (isCompact_range p.continuous).isClosed
  refine ⟨T,?_⟩
  intro v
  rw [induced_loop]
  change surfaceForm M (Seam.cls m) _ = _
  rw [surfaceForm_seam m S]
  exact Sides.transported S T f j hf hj hm hy v

/-- 在任一包含此开域的 Hausdorff 空间中消失的类，与开域中任意类配对为零。 -/
theorem open_radical (hu : IsOpen U) (j : C(↥U,Y)) (hj : IsOpenEmbedding j)
    (u v : H1 F₂ ↥U) (hv : induced F₂ j v = 0) :
    surfaceForm M (induced F₂ (Seam.into U) u) (induced F₂ (Seam.into U) v) = 0 := by
  let f := Seam.into U
  let A := (surfaceForm M).flip (induced F₂ f v) |>.comp (induced F₂ f)
  suffices h : A = 0 from DFunLike.congr_fun h u
  apply zero_on_simple hu
  intro c
  obtain ⟨T,hT⟩ := open_sides hu j hj c
  exact (hT v).trans (by rw [hv,map_zero])

end Transfer

variable [MetricSpace Y] [ChartedSpace Plane Y] [CompactSpace Y] [Nonempty Y]
  [IsManifold J ∞ Y] [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun y : Y => TangentSpace J y)]
  [IsRiemannianManifold J Y]

/-- 若一边已知非零，只须该边的第一个变量由光滑简单圈给出。 -/
theorem open_nonzero (hu : IsOpen U) (j : C(↥U,Y)) (hj : IsOpenEmbedding j)
    (c : Rounding.SmoothSimple (Subtype.val : ↥U → M)) (v : H1 F₂ ↥U)
    (hn : surfaceForm M (induced F₂ (Seam.into U) (loopClass F₂ c.path))
      (induced F₂ (Seam.into U) v) ≠ 0) :
    surfaceForm M (induced F₂ (Seam.into U) (loopClass F₂ c.path))
      (induced F₂ (Seam.into U) v) =
    surfaceForm Y (induced F₂ j (loopClass F₂ c.path)) (induced F₂ j v) := by
  obtain ⟨T,hT⟩ := open_sides hu j hj c
  have ht : T.parity ≠ 0 := fun h => hn ((hT v).trans (by rw [h]; rfl))
  have hc : induced F₂ j (loopClass F₂ c.path) ≠ 0 := by
    intro he
    apply hn
    rw [surfaceForm_symmetric]
    exact open_radical hu j hj _ _ he
  rw [induced_loop] at hc
  rw [hT,induced_loop,surfaceForm_supported _ T hc ht]

theorem mixed_open {V : Set Y} (hu : IsOpen U) (hv : IsOpen V)
    (e : ↥U ≃ₜ ↥V) (u : H1 F₂ ↥U) (v : H1 F₂ ↥V) :
    surfaceForm M (induced F₂ (Seam.into U) u)
      (induced F₂ ((Seam.into U).comp ⟨e.symm,e.symm.continuous⟩) v) =
    surfaceForm Y (induced F₂ ((Seam.into V).comp ⟨e,e.continuous⟩) u)
      (induced F₂ (Seam.into V) v) := by
  let p : C(↥U,↥V) := ⟨e,e.continuous⟩
  let q : C(↥V,↥U) := ⟨e.symm,e.symm.continuous⟩
  let f := Seam.into U
  let g := Seam.into V
  let j := g.comp p
  let k := f.comp q
  have hj : IsOpenEmbedding j := hv.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hk : IsOpenEmbedding k := hu.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hp : k.comp p = f := ContinuousMap.ext fun x =>
    congrArg f (e.symm_apply_apply x)
  have hq : j.comp q = g := ContinuousMap.ext fun x =>
    congrArg g (e.apply_symm_apply x)
  let A := ((surfaceForm M).flip (induced F₂ k v)).comp (induced F₂ f)
  let B := ((surfaceForm Y).flip (induced F₂ g v)).comp (induced F₂ j)
  suffices h : A = B from DFunLike.congr_fun h u
  apply ext_on_simple hu
  intro c
  let x := loopClass F₂ c.path
  let C := (surfaceForm M (induced F₂ f x)).comp (induced F₂ k)
  let D := (surfaceForm Y (induced F₂ j x)).comp (induced F₂ g)
  suffices h : C = D from DFunLike.congr_fun h v
  apply ext_on_simple hv
  intro d
  let y := loopClass F₂ d.path
  change surfaceForm M (induced F₂ f x) (induced F₂ k y) =
    surfaceForm Y (induced F₂ j x) (induced F₂ g y)
  by_cases ha : surfaceForm M (induced F₂ f x) (induced F₂ k y) = 0
  · by_cases hb : surfaceForm Y (induced F₂ j x) (induced F₂ g y) = 0
    · exact ha.trans hb.symm
    rw [surfaceForm_symmetric] at hb
    rw [show j = g.comp p from rfl,induced_comp F₂ g p] at hb
    have h := open_nonzero hv k hk d (induced F₂ p x) hb
    rw [← induced_comp F₂ k p,hp,surfaceForm_symmetric,surfaceForm_symmetric (M := M)] at h
    rw [show j = g.comp p from rfl,induced_comp F₂ g p]
    exact h.symm
  rw [show k = f.comp q from rfl,induced_comp F₂ f q] at ha
  have h := open_nonzero hu j hj c (induced F₂ q y) ha
  rw [← induced_comp F₂ j q,hq] at h
  rw [show k = f.comp q from rfl,induced_comp F₂ f q]
  exact h

/-- 开嵌入的同调映射保持环境交数。没有可微、保距、连通或可定向假设。 -/
theorem surfaceForm_open (hu : IsOpen U) (j : C(↥U,Y)) (hj : IsOpenEmbedding j)
    (u v : H1 F₂ ↥U) :
    surfaceForm M (induced F₂ (Seam.into U) u) (induced F₂ (Seam.into U) v) =
    surfaceForm Y (induced F₂ j u) (induced F₂ j v) := by
  let V := Set.range j
  let e : ↥U ≃ₜ ↥V := hj.isEmbedding.toHomeomorph
  let p : C(↥U,↥V) := ⟨e,e.continuous⟩
  let q : C(↥V,↥U) := ⟨e.symm,e.symm.continuous⟩
  have he : ((Seam.into U).comp q).comp p = Seam.into U :=
    ContinuousMap.ext fun x => congrArg (Seam.into U) (e.symm_apply_apply x)
  have h := mixed_open hu hj.isOpen_range e u (induced F₂ p v)
  rw [← induced_comp,he,← induced_comp] at h
  exact h

end BKP.Intersection
