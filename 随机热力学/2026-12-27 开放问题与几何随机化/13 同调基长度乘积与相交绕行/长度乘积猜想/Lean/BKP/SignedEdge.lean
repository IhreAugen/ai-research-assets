module
public import BKP.SignedEdgeScalar
public import BKP.SignedEdgeJump

/-!
# 图的一条有向边的对偶类

可定向闭曲面上一条光滑单圈，沿图恰在指定开边上穿过一次。穿越仅由
局部零集与函数异号表达。取圈的适当方向，则它同任意图圈的交数恰是该边的
整数系数。直接对链做线性运算，不局限于简单圈，也不需要横截闭路的参数化。
-/

@[expose] public noncomputable section
open Set MeasureTheory Manifold Bundle Filter Function unitInterval
open BKP.Coarea BKP.Tube BKP.Singular
open scoped Real ENNReal NNReal Topology ContDiff Bundle Classical
open BKP.Intersection
open BKP.Segments BKP.Rounding BKP.Graph
namespace BKP.CoreIntegral.Drawing

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
local notation "L₁" => 𝓘(ℝ, ℝ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 95000

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]

variable [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [CompactSpace M] [Nonempty M]

variable {A E : Type*} (D : Drawing M A E) [Fintype E] [DecidableEq A] [DecidableEq E]
  (V : SignedVolume M) (e : E) (s : I) (hs : s ∈ Ioo (0:I) 1)
  (c : Seam.Loop M) (f : M → ℝ)
  (hf : ∀ᶠ y in 𝓝 (D.path e s), ContinuousAt f y)
  (ha : ∀ᶠ t in 𝓝 s, (t < s → f (D.path e t) < 0) ∧ (s < t → 0 < f (D.path e t)))
  (hg : ∀ᶠ y in 𝓝 (D.path e s), y ∈ Seam.carrier c ↔ f y = 0)
  (h₀ : ∀ t, D.path e t ∈ Seam.carrier c → t = s)
  (hn : ∀ i, i ≠ e → ∀ t, D.path i t ∉ Seam.carrier c)

include hs hf ha hg h₀ hn

omit [DecidableEq A] [DecidableEq E] in
theorem signed_coefficient :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ (z : E → ℤ) (u : H1 ℤ M),
      u.val = D.graph.pathMap ℤ D.pos D.path z →
      V.form u (loopClass ℤ c.path) = -(z e * m) := by
  obtain ⟨S,_⟩ := one_system c
  let i : ↥({c} : Finset (Seam.Loop M)) := ⟨c,Finset.mem_singleton_self _⟩
  have hi := AreaForm.band_sign (S.band i) V.orientable
  let B := Ribbon.ofSystem S i hi
  have hex : range (B.loop B.center_lt) = Seam.carrier c := by
    change range (B.loop B.center_lt).toContinuousMap = range c.path.toContinuousMap
    rw [Ribbon.ofSystem_loop]
  have hg' : ∀ᶠ y in 𝓝 (D.path e s), y ∈ range (B.loop B.center_lt) ↔ f y = 0 := by
    rwa [hex]
  let T := B.potential B.center_lt (B.face V)
  refine ⟨T.integral (D.path e).toContinuousMap,
    B.abs_hit V (D.path e) s hs hf ha hg' (by rwa [hex]),?_⟩
  intro z u h
  have hr : V.form u (loopClass ℤ c.path) = -T.onChains u.val := by
    change V.form u (loopClass ℤ i.val.path) = _
    rw [← Ribbon.ofSystem_cls S i hi,V.right]
    rfl
  rw [hr,h,Multi.pathMap_apply,map_sum,Finset.sum_eq_single e]
  · rw [map_smul,Potential.eval_edge,smul_eq_mul]
  · intro j _ hj
    rw [map_smul,Potential.eval_edge,B.no_hit (D.path j) (by rw [hex]; exact hn j hj),smul_zero]
  simp

omit [DecidableEq A] [DecidableEq E] in
/-- 与该单圈的交数取适当符号后，恢复任何整图链的指定系数。 -/
theorem signed_coordinate :
    ∃ δ : H1 ℤ M, (δ = loopClass ℤ c.path ∨ δ = -loopClass ℤ c.path) ∧
      ∀ (z : E → ℤ) (u : H1 ℤ M),
        u.val = D.graph.pathMap ℤ D.pos D.path z → V.form u δ = z e := by
  obtain ⟨m,hm,h⟩ := D.signed_coefficient V e s hs c f hf ha hg h₀ hn
  rcases hm with hm|hm
  · exact ⟨_,.inr rfl,fun z u hu => by rw [map_neg,h z u hu,hm,mul_one,neg_neg]⟩
  exact ⟨_,.inl rfl,fun z u hu => by rw [h z u hu,hm,mul_neg_one,neg_neg]⟩

omit [DecidableEq E] in
theorem crosses_of_seam : ∃ δ : H1 ℤ M, D.Crosses V.form e δ := by
  obtain ⟨δ,_,h⟩ := D.signed_coordinate V e s hs c f hf ha hg h₀ hn
  exact ⟨δ,fun z _ _ _ _ γ hγ => h z (loopClass ℤ γ) hγ⟩

omit [DecidableEq E] in
theorem crosses_path : ∃ p : Path c.base c.base,
    (p = c.path ∨ p = c.path.symm) ∧ D.Crosses V.form e (loopClass ℤ p) := by
  obtain ⟨δ,hδ,h⟩ := D.signed_coordinate V e s hs c f hf ha hg h₀ hn
  have hc : D.Crosses V.form e δ := fun z _ _ _ _ γ hγ => h z (loopClass ℤ γ) hγ
  rcases hδ with rfl|rfl
  · exact ⟨_,.inl rfl,hc⟩
  have he : loopClass ℤ c.path.symm = -loopClass ℤ c.path :=
    Subtype.ext (Singular.reverse ℤ c.path)
  exact ⟨_,.inr rfl,he.symm ▸ hc⟩

end BKP.CoreIntegral.Drawing
