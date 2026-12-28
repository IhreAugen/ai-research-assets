module

public import BKP.CoareaMotionStable

/-!
# 把象限展成半平面

先作平移与反射，再以 (u,v) ↦ (min u v, u-v) 展平角点。
该变换及其逆均为显式连续函数。这里得到的是拓扑图，
光滑图由横截条件另行保留。图同时识别开集、闭包和边界。
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology Classical

namespace BKP.Coarea.Motion

/-- 符号约定与各条不等式相同，内侧始终为正。 -/
def signShift (upper : Prop) (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun u := if upper then a - u else u - a
  invFun u := if upper then a - u else u + a
  left_inv u := by split <;> simp_all
  right_inv u := by split <;> simp_all
  continuous_toFun := by by_cases h : upper <;> simp [h] <;> fun_prop
  continuous_invFun := by by_cases h : upper <;> simp [h] <;> fun_prop

/-- 两条半轴接成直线。包含象限顶点，故不需要另外删去角点。 -/
def unfoldCorner : Point ≃ₜ Point where
  toFun p := (min p.1 p.2, p.1 - p.2)
  invFun p := (p.1 + max p.2 0, p.1 + max (-p.2) 0)
  left_inv p := by
    ext <;> dsimp only <;> grind
  right_inv p := by
    ext <;> dsimp only <;> grind
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {M : Type*} [TopologicalSpace M] {U : Set M} {x : M}

/-- 局部半平面坐标，横坐标为零的是边界。 -/
structure HalfChart (U : Set M) (x : M) where
  e : OpenPartialHomeomorph M Point
  mem : x ∈ e.source
  zero : (e x).1 = 0
  inside : ∀ y ∈ e.source, y ∈ U ↔ 0 < (e y).1

namespace HalfChart

/-- 从邻域中的不等式得到在整张缩小图上成立的描述。 -/
theorem of_eventually (d : OpenPartialHomeomorph M Point)
    (hx : x ∈ d.source) (hzero : (d x).1 = 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < (d y).1) :
    Nonempty (HalfChart U x) := by
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp he
  exact ⟨⟨d.restrOpen V ho,⟨hx,hm⟩,hzero,fun _ hy ↦ hv hy.2⟩⟩

variable (C : HalfChart U x) {y : M}

theorem in_closure (hy : y ∈ C.e.source) (hn : 0 ≤ (C.e y).1) : y ∈ closure U := by
  rw [mem_closure_iff]
  intro V ho hv
  let W := C.e.target ∩ C.e.symm ⁻¹' V
  have hw : IsOpen W := C.e.symm.isOpen_inter_preimage ho
  have hp : C.e y ∈ W := ⟨C.e.map_source hy,show C.e.symm (C.e y) ∈ V by
    rwa [C.e.left_inv hy]⟩
  have hu : (C.e y).1 ∈ Prod.fst '' W := ⟨_,hp,rfl⟩
  obtain ⟨z,hz,hz'⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds ((isOpenMap_fst W hw).mem_nhds hu)) self_mem_nhdsWithin :
      Prod.fst '' W ∩ Ioi (C.e y).1 ∈ 𝓝[>] (C.e y).1)
  obtain ⟨p,hp,he⟩ := hz
  refine ⟨C.e.symm p,hp.2,(C.inside _ (C.e.map_target hp.1)).mpr ?_⟩
  rw [C.e.right_inv hp.1,he]
  exact hn.trans_lt hz'

theorem closed_side (hy : y ∈ C.e.source) :
    y ∈ closure U ↔ 0 ≤ (C.e y).1 := by
  refine ⟨fun h ↦ ?_, C.in_closure hy⟩
  by_contra! hl
  let V := C.e.source ∩ C.e ⁻¹' {p : Point | p.1 < 0}
  have ho : IsOpen V := C.e.isOpen_inter_preimage (isOpen_lt continuous_fst continuous_const)
  obtain ⟨p,⟨hp,hp'⟩,hu⟩ := mem_closure_iff.mp h V ho ⟨hy,hl⟩
  exact (not_lt.mpr ((C.inside _ hp).mp hu).le) hp'

theorem boundary (ho : IsOpen U) (hy : y ∈ C.e.source) :
    y ∈ frontier U ↔ (C.e y).1 = 0 := by
  rw [ho.frontier_eq,Set.mem_sdiff,C.closed_side hy,C.inside _ hy,not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1,fun h ↦ ⟨h.ge,h.le⟩⟩

theorem outside (hy : y ∈ C.e.source) :
    y ∈ (closure U)ᶜ ↔ (C.e y).1 < 0 := by
  rw [mem_compl_iff,C.closed_side hy,not_le]

include C in
theorem opposite : Nonempty (HalfChart (closure U)ᶜ x) := by
  let r := (signShift True 0).prodCongr (Homeomorph.refl ℝ)
  refine ⟨⟨C.e.transHomeomorph r,C.mem,?_,?_⟩⟩
  · change (signShift True 0) (C.e x).1 = 0
    simp [signShift,C.zero]
  · intro y hy
    change _ ↔ 0 < (signShift True 0) (C.e y).1
    simpa [signShift] using C.outside (y := y) hy

end HalfChart

end BKP.Coarea.Motion
