module

public import BKP.CoareaGradient
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# 平面上正则标量函数的局部坐标

若第一方向导数非零，就保留第二坐标，反之保留第一坐标。
非零微分保证至少一种选择的导数可逆。逆函数定理先在中心给出局部逆，
再限制开邻域，保证正反两个方向在各自的整个定义域上都是 C¹。
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace BKP.Coarea

theorem covector_split (L : Point →L[ℝ] ℝ) (p : Point) :
    L p = p.1 * L (1,0) + p.2 * L (0,1) := by
  have hp : p = p.1 • ((1,0) : Point) + p.2 • ((0,1) : Point) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul]
  rfl

/-- 为非零协向量补上一个坐标方向，成为可逆线性变换。 -/
theorem complement {L : Point →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ B : Point →L[ℝ] ℝ, Function.Injective (L.prod B) := by
  by_cases h : L (1,0) = 0
  · have h' : L (0,1) ≠ 0 := by
      intro h₂
      apply hL
      apply ContinuousLinearMap.ext
      intro p
      rw [covector_split L p, h, h₂]
      simp
    refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ?_⟩
    intro p q hp
    have he : L p = L q := congrArg Prod.fst hp
    have ha : p.1 = q.1 := congrArg Prod.snd hp
    rw [covector_split L p, covector_split L q, ha] at he
    exact Prod.ext ha (mul_right_cancel₀ h' (add_left_cancel he))
  · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
    intro p q hp
    have he : L p = L q := congrArg Prod.fst hp
    have hb' := congrArg Prod.snd hp
    have hb : p.2 = q.2 := hb'
    rw [covector_split L p, covector_split L q, hb] at he
    exact Prod.ext (mul_right_cancel₀ h (add_right_cancel he)) hb

/-- 标量函数在非临界点附近成为实际的第一坐标。 -/
theorem straighten {g : Point → ℝ} {p : Point}
    (hg : ContDiffAt ℝ 1 g p) (hn : fderiv ℝ g p ≠ 0) :
    ∃ d : OpenPartialHomeomorph Point Point, p ∈ d.source ∧
      ContDiffOn ℝ 1 d d.source ∧ ContDiffOn ℝ 1 d.symm d.target ∧
      ∀ q : Point, (d q).1 = g q := by
  obtain ⟨B, hB⟩ := complement hn
  let L := (fderiv ℝ g p).prod B
  have hi : Function.Injective L.toLinearMap := hB
  have hs := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  let F := fun q : Point ↦ (g q, B q)
  have hf : ContDiffAt ℝ 1 F p := hg.prodMk B.contDiff.contDiffAt
  have ha : HasFDerivAt F (A : Point →L[ℝ] Point) p :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt.prodMk B.hasFDerivAt
  let e := hf.toOpenPartialHomeomorph F ha one_ne_zero
  have he : p ∈ e.source := hf.mem_toOpenPartialHomeomorph_source ha one_ne_zero
  have hinv : ContDiffAt ℝ 1 e.symm (F p) := hf.to_localInverse ha one_ne_zero
  let W := {q : Point | ContDiffAt ℝ 1 F q ∧ ContDiffAt ℝ 1 e.symm (F q)}
  have hw : W ∈ 𝓝 p :=
    (hf.eventually (by simp)).and (hf.continuousAt.eventually (hinv.eventually (by simp)))
  refine ⟨e.restr W, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · rw [OpenPartialHomeomorph.restr_source]
    exact ⟨he, mem_interior_iff_mem_nhds.mpr hw⟩
  · intro q hq
    rw [OpenPartialHomeomorph.restr_source] at hq
    exact (show q ∈ W from interior_subset hq.2).1.contDiffWithinAt
  · intro q hq
    rw [OpenPartialHomeomorph.restr_target] at hq
    have hq' : e.symm q ∈ W := interior_subset hq.2
    have hd : ContDiffAt ℝ 1 e.symm (e (e.symm q)) := hq'.2
    rw [e.right_inv hq.1] at hd
    exact hd.contDiffWithinAt

end BKP.Coarea
