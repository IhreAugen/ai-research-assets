module

public import BKP.IntersectionNatural

/-!
# 支撑在单条曲线上的泛函

对连续闭路不要求光滑性。它与所有可避开其像的类交数为零。
若像有局部侧标记且两个泛函均非零，开补集的余维界迫使它们相等。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Topology Module
open scoped Topology

open scoped ContDiff Bundle


section Linear
variable {V : Type*} [AddCommGroup V] [Module F₂ V] [Module.Finite F₂ V]

/-- 余维至多一的子空间至多有一个非零模二零化泛函。 -/
theorem unique_supported (W : Submodule F₂ V) (hW : finrank F₂ V ≤ finrank F₂ W + 1)
    (L R : V →ₗ[F₂] F₂) (hl : L ≠ 0) (hr : R ≠ 0)
    (hl' : W ≤ LinearMap.ker L) (hr' : W ≤ LinearMap.ker R) : L = R := by
  have eq (F : V →ₗ[F₂] F₂) (hf : F ≠ 0) (hk : W ≤ LinearMap.ker F) :
      W = LinearMap.ker F := by
    refine Submodule.eq_of_le_of_finrank_le hk ?_
    have h := F.finrank_range_add_finrank_ker
    have hpos : 0 < finrank F₂ (LinearMap.range F) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (by
        rwa [Ne,LinearMap.range_eq_bot]))
    omega
  have he := (eq _ hl hl').symm.trans (eq _ hr hr')
  ext x
  have hx : L x = 0 ↔ R x = 0 := by rw [← LinearMap.mem_ker,he,LinearMap.mem_ker]
  exact (show ∀ a b : F₂, (a = 0 ↔ b = 0) → a = b by decide) _ _ hx

end Linear

local notation "J" => 𝓘(ℝ, Plane)
variable {M ι : Type*} [MetricSpace M] [ChartedSpace Plane M] [CompactSpace M]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M] {U C : Set M}

/-- 任何避开支撑的开域上，侧标记给出的泛函均为零。 -/
theorem Sides.away (S : Sides C ι) (hu : IsOpen U) (ha : Disjoint C U)
    (u : H1 F₂ ↥U) : S.parity (induced F₂ (Seam.into U) u) = 0 := by
  let L := S.parity.comp (induced F₂ (Seam.into U))
  suffices h : L = 0 from DFunLike.congr_fun h u
  apply zero_on_simple hu
  intro c
  rw [LinearMap.comp_apply,induced_loop]
  exact S.disjoint_zero _ (fun t hv => disjoint_left.mp ha hv (c.path t).property)

variable [Nonempty M]

/-- 连续闭路可以非常不规则。只需在开补集内把另一个循环分解成光滑单圈。 -/
theorem surfaceForm_away {x : M} (p : Path x x) (hu : IsOpen U)
    (ha : Disjoint (Set.range p) U) (u : H1 F₂ ↥U) :
    surfaceForm M (loopClass F₂ p) (induced F₂ (Seam.into U) u) = 0 := by
  let L := (surfaceForm M (loopClass F₂ p)).comp (induced F₂ (Seam.into U))
  suffices h : L = 0 from DFunLike.congr_fun h u
  apply zero_on_simple hu
  intro c
  let m := Seam.liftLoop c
  let S := (Seam.flat m).sides (isCompact_range m.path.continuous).isClosed
  rw [LinearMap.comp_apply,induced_loop,surfaceForm_symmetric]
  change surfaceForm M (Seam.cls m) _ = 0
  rw [surfaceForm_seam m S]
  apply S.disjoint_zero
  rintro t ⟨s,he⟩
  apply disjoint_left.mp ha (mem_range_self t)
  rw [← he]
  exact (c.path s).property

/-- 闭路类及侧别泛函都非零时，它们给出的两种交数完全相同。
证明只用闭路连续、像连通和局部侧别，不需要正则参数。 -/
theorem surfaceForm_supported {x : M} (p : Path x x) (S : Sides (Set.range p) ι)
    (hp : loopClass F₂ p ≠ 0) (hs : S.parity ≠ 0) :
    surfaceForm M (loopClass F₂ p) = S.parity := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  have hc := (isCompact_range p.continuous).isClosed
  have h := Germ.codim_bound hc S (fun _ : Unit => Set.range p)
    (fun _ => isConnected_range p.continuous) (by
      ext z
      exact ⟨fun hz => mem_iUnion.mpr ⟨(),hz⟩, fun hz => (mem_iUnion.mp hz).choose_spec⟩)
  rw [Fintype.card_unit] at h
  refine unique_supported _ h _ _ ?_ hs ?_ ?_
  · intro he
    apply hp
    have hn : loopClass F₂ p ∈ LinearMap.ker (surfaceForm M) := LinearMap.mem_ker.mpr he
    rwa [surfaceForm_nondegenerate.ker_eq_bot,Submodule.mem_bot] at hn
  · rintro _ ⟨u,rfl⟩
    exact LinearMap.mem_ker.mpr (surfaceForm_away p hc.isOpen_compl disjoint_compl_right u)
  rintro _ ⟨u,rfl⟩
  exact LinearMap.mem_ker.mpr (S.away hc.isOpen_compl disjoint_compl_right u)

end BKP.Intersection
