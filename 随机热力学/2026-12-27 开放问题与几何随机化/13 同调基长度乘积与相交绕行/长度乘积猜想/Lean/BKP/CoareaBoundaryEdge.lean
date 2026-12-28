module

public import BKP.CoareaMotionProjection
public import BKP.Induced

/-!
# 同一条嵌入弧的不同参数化

同一条源弧在两份边界分解中出现时，投影之后未必仍单射。
在投影前比较参数化，再对投影后的奇异边使用固定端点同伦，
可得两条投影边在模二链商中相等。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Singular BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Topology Classical

namespace BKP.Coarea.Contour

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace S]

/-- 模二系数下，两种方向的同一轨迹有相同贡献。 -/
theorem edge_reparam (a b : C(I,S)) (u : I → I) (hu : Continuous u)
    (h₀ : u 0 = 0) (h₁ : u 1 = 1) (he : ∀ t, a t = b (u t)) :
    edge 𝔽 a = edge 𝔽 b := by
  let H : C(I × I,S) := ⟨fun p ↦ b (Icc.convexComb (u p.2) p.2 p.1),by fun_prop⟩
  let A : C(Triangle,S) := ⟨fun z ↦ H z.val,by fun_prop⟩
  let B : C(Triangle,S) := ⟨fun z ↦ H (z.val.2,z.val.1),by fun_prop⟩
  have hA : A.comp front = a := by
    ext t
    change b (Icc.convexComb (u t) t 0) = _
    simp [he]
  have hB : B.comp back = b := by
    ext t
    change b (Icc.convexComb (u t) t 1) = _
    simp
  have hL : B.comp front = ContinuousMap.const I (b 0) := by
    ext t
    change b (Icc.convexComb (u 0) 0 t) = _
    simp [h₀]
  have hR : A.comp back = ContinuousMap.const I (b 1) := by
    ext t
    change b (Icc.convexComb (u 1) 1 t) = _
    simp [h₁]
  have hh := (triangle 𝔽 A).trans (triangle 𝔽 B).symm
  rwa [hA,hB,hL,hR,constant_edge,constant_edge,add_zero,zero_add] at hh

/-- 弧的端点落在标记集中，且所有内部点避开它。 -/
structure Clean (D : Set M) (a : C(I,M)) : Prop where
  injective : Injective a
  left : a 0 ∈ D
  right : a 1 ∈ D
  inside : ∀ t ∈ Ioo (0:I) 1, a t ∉ D

variable {D : Set M} {a b : C(I,M)} {ρ : M → S}

omit [T2Space M] in
theorem Clean.ends (h : Clean D a) {t : I} (ht : a t ∈ D) : t = 0 ∨ t = 1 := by
  by_cases he : t = 0
  · exact Or.inl he
  by_cases hf : t = 1
  · exact Or.inr hf
  exact (h.inside t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm he),
    lt_of_le_of_ne (unitInterval.le_one t) hf⟩ ht).elim

theorem Clean.edge_eq (ha : Clean D a) (hb : Clean D b)
    (he : range a = range b) (p q : C(I,S)) (hp : ∀ s, p s = ρ (a s))
    (hq : ∀ s, q s = ρ (b s)) : edge 𝔽 p = edge 𝔽 q := by
  let u := invFun b ∘ a
  have hr (t : I) : a t ∈ range b := he ▸ mem_range_self t
  have hi (t : I) : b (u t) = a t := invFun_eq (hr t)
  have hu : Continuous u := by
    rw [(b.continuous.isClosedEmbedding hb.injective).isEmbedding.continuous_iff]
    exact a.continuous.congr (fun t ↦ (hi t).symm)
  have h₀ := hb.ends (show b (u 0) ∈ D by rw [hi]; exact ha.left)
  have h₁ := hb.ends (show b (u 1) ∈ D by rw [hi]; exact ha.right)
  have hne : u 0 ≠ u 1 := fun h ↦ zero_ne_one
    (ha.injective ((hi 0).symm.trans ((congrArg b h).trans (hi 1))))
  have h (t) : p t = q (u t) := by rw [hp,hq,hi]
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · exact edge_reparam p q u hu h₀ h₁ h
  · apply Eq.trans _ (Matches.edge_eq (g := q) (Or.inr rfl))
    apply edge_reparam p _ (unitInterval.symm ∘ u) (by fun_prop)
    · simp [h₀]
    · simp [h₁]
    · intro t
      change p t = q (unitInterval.symm (unitInterval.symm (u t)))
      simpa using h t
  · exact (hne (h₀.trans h₁.symm)).elim

end BKP.Coarea.Contour
