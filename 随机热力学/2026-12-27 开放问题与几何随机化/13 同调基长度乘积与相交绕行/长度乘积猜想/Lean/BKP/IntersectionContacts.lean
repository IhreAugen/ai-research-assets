module

public import BKP.IntersectionContactsSegment

/-!
# 引理 12 的有限接触逼近

对可局部光滑拉直的闭集，不动端点，把任意有限长路径换为有限接触路径。
保持的是任意系数环的奇异一链模三角边界。既不要求端点避开该集，也不要求曲面连通。
-/

@[expose] public noncomputable section

namespace BKP.Contact

open Set Filter unitInterval Singular Manifold Bundle Metric Coarea
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal


local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M] {F : Set M}

/-- 每个接触点附近有双向 C¹ 坐标，障碍在这些局部坐标中就是横轴。 -/
def Straight (F : Set M) : Prop :=
  ∀ x ∈ F, ∃ C : Coarea.Patch M, x ∈ C.e.target ∧
    ∀ z ∈ C.e.source, C.e z ∈ F ↔ z.2 = 0

theorem Straight.of_local (h : ∀ x ∈ F, ∃ C : Coarea.Patch M, x ∈ C.e.target ∧
    ∀ᶠ y in 𝓝 x, y ∈ F ↔ (C.e.symm y).2 = 0) : Straight F := by
  intro x hx
  obtain ⟨C,hc,hm⟩ := h x hx
  obtain ⟨V,hv,ho,hx⟩ := _root_.mem_nhds_iff.mp hm
  let E := C.e.symm.restrOpen V ho
  let D : Coarea.Patch M := ⟨E.symm,C.forward.mono (fun _ hu => hu.1),
    C.backward.mono (fun _ hu => hu.1)⟩
  refine ⟨D,⟨hc,hx⟩,?_⟩
  intro z hz
  have he : C.e z ∈ F ↔ (C.e.symm (C.e z)).2 = 0 := hv hz.2
  rwa [C.e.left_inv hz.1] at he

/-- 有限个两两不交的闭赤道可以同时处理。 -/
theorem Straight.iUnion {ι : Type*} [Finite ι] {D : ι → Set M}
    (hc : ∀ i, IsClosed (D i)) (hs : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (h : ∀ i, Straight (D i)) : Straight (⋃ i, D i) := by
  apply Straight.of_local
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨C,hx',he⟩ := h i x hi
  let W := ⋃ j : {j // i ≠ j}, D j
  have ho : IsOpen Wᶜ := (isClosed_iUnion_of_finite (fun j : {j // i ≠ j} => hc j.val)).isOpen_compl
  have hx : x ∈ Wᶜ := by
    intro hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact disjoint_left.mp (hs i j.val j.property) hi hj
  refine ⟨C,hx',?_⟩
  filter_upwards [ho.mem_nhds hx,C.e.open_target.mem_nhds hx'] with y hy hy'
  rw [← he _ (C.e.map_target hy'),C.e.right_inv hy']
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    by_cases hij : i = j
    · exact hij ▸ hj
    exact False.elim (hy (mem_iUnion.mpr ⟨⟨j,hij⟩,hj⟩))
  exact fun h => mem_iUnion.mpr ⟨i,h⟩

variable (R : Type*) [CommRing R]
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 以中心张量冻结参数，任意小凸片内坐标距离与环境距离一致比较。 -/
theorem local_piece (hc : IsClosed F) (h : Straight F) (r : ℝ≥0) (hr : 1 < r)
    (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
    ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ V) → Piece R F (ENNReal.ofReal ((r:ℝ)^2)) p := by
  by_cases hx : x ∈ F
  · obtain ⟨C,hx',hF⟩ := h x hx
    let z := C.e.symm x
    have hz : z ∈ C.e.source := C.e.map_target hx'
    obtain ⟨W,ho,hw,hs,hb⟩ := C.pullback.freezing z hz r hr
    obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp ho z hw
    have hu : ball z ρ ⊆ C.e.source := hsub.trans hs
    let L := (C.form z).frameLinear
    refine ⟨C.e '' ball z ρ,C.e.isOpen_image_of_subset_source isOpen_ball hu,
      ⟨z,mem_ball_self hρ,C.e.right_inv hx'⟩,?_⟩
    intro a b p hp
    refine patch_piece R C.e hF isOpen_ball (convex_ball z ρ) hu L r ?_ p (range_subset_iff.mpr hp)
    intro u hv v hv'
    have he := hb u (hsub hv) v (hsub hv')
    rw [← Form.frame_dist (C.tensor.pos z hz)] at he
    exact he
  refine ⟨Fᶜ,hc.isOpen_compl,hx,?_⟩
  intro a b p hp
  apply Piece.away p _ hp
  exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (show (1:ℝ) ≤ r from hr.le))

/-- 保持端点与一链类，长度至多增加 ε，只有有限多个接触时刻。 -/
theorem approximate (hc : IsClosed F) (h : Straight F) {x y : M} (p : Path x y)
    (hp : p.length ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Path x y, edge R q.toContinuousMap = edge R p.toContinuousMap ∧
      q.length ≤ p.length + ENNReal.ofReal ε ∧ {t | q t ∈ F}.Finite :=
  Piece.finish hp (fun r hr => Piece.of_local (local_piece R hc h r hr) p) hε

/-- 对闭路可保留任意交换环系数的同调类与原基点。 -/
theorem approximate_loop (hc : IsClosed F) (h : Straight F) {x : M} (p : Path x x)
    (hp : p.length ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Path x x, loopClass R q = loopClass R p ∧
      q.length ≤ p.length + ENNReal.ofReal ε ∧ {t | q t ∈ F}.Finite := by
  obtain ⟨q,hq,hl,hf⟩ := approximate R hc h p hp hε
  exact ⟨q,Subtype.ext hq,hl,hf⟩

end BKP.Contact
