module

public import BKP.PaperAssemblyBasepoint
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# 六点例子在标准二维球上的逐个实现

先在复平面中给出三只开圆盘和六个标点，再由一点紧化嵌入标准球面。
-/

@[expose] public noncomputable section

open Set Metric Topology BKP.Lattice
open scoped Classical

namespace BKP.PaperAssembly.Six

abbrev Sphere := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

def chart : ℂ → Sphere := fun z ↦ onePointEquivSphereOfFinrankEq
  (ι := Fin 3) (V := ℂ) (by simp) (z : OnePoint ℂ)

theorem chart_open : IsOpenEmbedding chart :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).isOpenEmbedding.comp
    OnePoint.isOpenEmbedding_coe

def circle (c : ℂ) (r : ℝ) (z : Circle) : Sphere := chart (c + r * (z : ℂ))

theorem embedded (c : ℂ) {r : ℝ} (h : 0 < r) : IsClosedEmbedding (circle c r) := by
  apply Continuous.isClosedEmbedding
  · have he := chart_open.continuous
    unfold circle
    fun_prop
  intro z w he
  exact Subtype.ext (mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast h.ne')
    (add_left_cancel (chart_open.injective he)))

theorem circle_range (c : ℂ) {r : ℝ} (h : 0 < r) :
    range (circle c r) = chart '' sphere c r := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨c + r * (z : ℂ), ?_,rfl⟩
    simp [abs_of_pos h]
  rintro ⟨z,hz,rfl⟩
  rw [mem_sphere,dist_eq_norm] at hz
  let w : Circle := ⟨(z - c) / r, by
    change (z - c) / (r : ℂ) ∈ sphere (0 : ℂ) 1
    simp [hz,abs_of_pos h,h.ne']⟩
  refine ⟨w,congrArg chart ?_⟩
  change c + r * ((z - c) / r) = z
  rw [mul_div_cancel₀ _ (show (r : ℂ) ≠ 0 by exact_mod_cast h.ne')]
  abel

theorem disk_frontier (c : ℂ) {r : ℝ} (h : 0 < r) :
    frontier (chart '' ball c r) = range (circle c r) := by
  have hcl : closure (chart '' ball c r) = chart '' closedBall c r := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall c r).image chart_open.continuous).isClosed) ?_
    rw [← closure_ball c h.ne']
    exact image_closure_subset_closure_image chart_open.continuous
  rw [(chart_open.isOpenMap _ isOpen_ball).frontier_eq,hcl,← image_sdiff chart_open.injective,
    circle_range _ h]
  congr 1
  ext x
  simp [le_antisymm_iff]

def mark (a : Fin 3 × Bool) : ℂ :=
  if a.2 then ![(-2 : ℂ), ⟨0,4⟩, 2] a.1 else ![(-10 : ℂ), 0, 10] a.1

def center : Fin 3 → ℂ := ![⟨-3,3⟩, ⟨3,3⟩, 0]
def radius : Fin 3 → ℝ := ![4,4,3]

theorem positive (i) : 0 < radius i := by fin_cases i <;> norm_num [radius]

set_option maxHeartbeats 700000 in
theorem mark_injective : Function.Injective mark := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> cases b <;> cases d <;> norm_num [mark] at *

set_option maxHeartbeats 700000 in
theorem test (i : Fin 3) (a : Fin 3 × Bool) :
    ((mark a ∈ ball (center i) (radius i)) ↔ a ∈ crossingSets i) ∧
    mark a ∉ sphere (center i) (radius i) := by
  rw [mem_ball,mem_sphere,dist_eq_norm,
    ← sq_lt_sq₀ (norm_nonneg _) (positive i).le,← sq_eq_sq₀ (norm_nonneg _) (positive i).le,
    ← Complex.normSq_eq_norm_sq]
  rcases a with ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [mark,center,radius,Complex.normSq_apply,crossingSets]

/-- 连通开集正好是删去其边界后含有任一内点的那个连通分量。 -/
theorem component {U : Set Sphere} (ho : IsOpen U) (hc : IsConnected U)
    {z : Sphere} (hz : z ∈ U) : connectedComponentIn (frontier U)ᶜ z = U := by
  have hU : U ⊆ (frontier U)ᶜ := by
    intro x hx hy
    exact hy.2 (ho.interior_eq.symm ▸ hx)
  refine Subset.antisymm ?_ (hc.isPreconnected.subset_connectedComponentIn hz hU)
  let C := connectedComponentIn (frontier U)ᶜ z
  have hcov : C ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    have h := connectedComponentIn_subset _ _ hy
    rw [ho.frontier_eq] at h
    by_cases he : y ∈ U
    · exact Or.inl he
    exact Or.inr fun h₁ ↦ h ⟨h₁,he⟩
  intro x hx
  by_contra hn
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  obtain ⟨w,_,hu,hw⟩ := hC U (closure U)ᶜ ho isClosed_closure.isOpen_compl hcov
    ⟨z,mem_connectedComponentIn (hU hz),hz⟩ ⟨x,hx,(hcov hx).resolve_left hn⟩
  exact hw (subset_closure hu)

def disk (i : Fin 3) : Set Sphere := chart '' ball (center i) (radius i)

def loop (i : Fin 3) := circle (center i) (radius i)

/-- 三条简单闭曲线与同一组标点。每个列出的点集恰好在对应的开圆盘内。 -/
theorem realization :
    Function.Injective (chart ∘ mark) ∧
    ∀ i, IsClosedEmbedding (loop i) ∧ IsOpen (disk i) ∧ IsConnected (disk i) ∧
      frontier (disk i) = range (loop i) ∧ (∀ a, chart (mark a) ∉ range (loop i)) ∧
      (chart ∘ mark) ⁻¹' disk i = crossingSets i ∧
      ∃ z, connectedComponentIn (range (loop i))ᶜ z = disk i := by
  refine ⟨chart_open.injective.comp mark_injective,fun i ↦ ?_⟩
  have ho : IsOpen (disk i) := chart_open.isOpenMap _ isOpen_ball
  have hc : IsConnected (disk i) :=
    (isConnected_ball (positive i)).image _ chart_open.continuous.continuousOn
  have hf : frontier (disk i) = range (loop i) := disk_frontier _ (positive i)
  refine ⟨embedded _ (positive i),ho,hc,hf,?_,?_,?_⟩
  · intro a
    unfold loop
    rw [circle_range _ (positive i),chart_open.injective.mem_set_image]
    exact (test i a).2
  · ext a
    rw [mem_preimage,Function.comp_apply,disk,chart_open.injective.mem_set_image]
    exact (test i a).1
  obtain ⟨z,hz⟩ := hc.nonempty
  exact ⟨z,by rw [← hf,component ho hc hz]⟩

end BKP.PaperAssembly.Six
