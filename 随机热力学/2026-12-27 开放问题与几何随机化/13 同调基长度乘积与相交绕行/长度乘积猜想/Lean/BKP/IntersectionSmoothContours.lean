module

public import BKP.IntersectionTimePath
public import BKP.CoareaMotionSmooth

/-!
# 正则零集的光滑嵌入闭路分解

先在标架内作光滑延拓，取子浸没图。再用同一组坐标与拓扑圆分解逐圈定向，保持各分量的像。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Manifold Bundle Rounding Parameter
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)
local notation "L" => 𝓘(ℝ, ℝ)


variable {M ι κ : Type*} [MetricSpace M] [ChartedSpace Plane M]
  [IsManifold J ∞ M] [CompactSpace M]

/-- 把单个开集上的标量光滑函数在指定一点附近延拓到全曲面。
先缩成闭邻域再截断，确保在原图域外逐点恒零。 -/
theorem scalar_extend {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U) {f : M → ℝ}
    (hf : ∀ y ∈ U, ContMDiffAt J L ∞ f y) :
    ∃ g : M → ℝ, ContMDiff J L ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨W,hw,hc,hs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
  have hi : ({x} : Set M) ⊆ interior W :=
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hw)
  obtain ⟨b,hb,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) isClosed_singleton hi
  rw [nhdsSet_singleton] at hb
  refine ⟨fun y => b y * f y,?_,?_⟩
  · intro y
    by_cases hy : y ∈ W
    · exact (b.contMDiff y).mul (hf _ (hs hy))
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with z h
    rw [hz _ h,zero_mul]
  · filter_upwards [hb] with y hy
    rw [show b y = 1 from hy,one_mul]

variable [RiemannianBundle (fun x : M => TangentSpace J x)]
  {A : Potential M ι F₂} {s : A.Signed} {G : κ → ℝ → M}

namespace Potential.Signed

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
theorem zero_axes (h : ∀ x ∈ s.zeros, ∃ i, x ∈ A.U i ∧ mvfderiv J (s.f i) x ≠ 0) :
    Axes s.zeros := by
  intro x hx
  obtain ⟨i,hi,hn⟩ := h x hx
  obtain ⟨g,hg,he⟩ := scalar_extend (A.isOpen i) hi (s.smooth i)
  have hs : Coarea.slope g x ≠ 0 := by
    intro hz
    have hz' := (mfderiv J L g x).opNorm_zero_iff.mp hz
    apply hn
    unfold mvfderiv
    rw [he.symm.mfderiv_eq,hz']
    simp
  obtain ⟨C,hx',⟨hf,hb⟩,ha⟩ := Coarea.Motion.smooth_adapted hg hs
  refine ⟨fun y => (C.e.symm y).2,fun z => C.e (0,z),?_⟩
  filter_upwards [he,(A.isOpen i).mem_nhds hi,C.e.open_target.mem_nhds hx'] with y hy hu hv hy'
  have hi : ((0:ℝ),(C.e.symm y).2) = C.e.symm y := by
    have h' := ha _ (C.e.map_target hv)
    rw [C.e.right_inv hv,hy,hy' i hu] at h'
    exact Prod.ext h' rfl
  refine ⟨?_,?_,by rw [hi,C.e.right_inv hv]⟩
  · exact (contMDiffAt_iff_contDiffAt.mpr (show ContDiffAt ℝ ∞ Prod.snd
      (C.e.symm y) by fun_prop)).comp _ (hb.contMDiffAt (C.e.open_target.mem_nhds hv))
  · have hh := hf.contMDiffAt (C.e.open_source.mem_nhds (C.e.map_target hv))
    rw [← hi] at hh
    exact hh.comp _ (f := fun z : ℝ => ((0:ℝ),z))
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))

end Potential.Signed

variable [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

namespace Potential.Signed

/-- 每个给定的分解都能在逐项保留其像的前提下赋予光滑正则参数。 -/
theorem smooth_contours (h : ∀ x, s.Good G x) (D : Contours s.zeros) :
    ∃ c : Fin D.n → Seam.Loop M, ∀ i, Seam.carrier (c i) = range (D.p i) := by
  have ha := zero_axes (s := s) (fun x hx => by
    obtain ⟨i,hi,hh⟩ := h x hx
    exact ⟨i,hi,hh.1⟩)
  choose c hc using fun i => ha.smooth_loop
    (p := D.p i) (simple_iff.mpr ((D.simple i).mono (fun _ ht => ht.2))) (D.subset i)
  exact ⟨c,hc⟩

/-- 正则截面零点所在的整条光滑嵌入圈。只要截面在零集上正则即可，
横截测试族 G 可以为空，曲面不必可定向。 -/
theorem smooth_loop_at (h : ∀ x, s.Good G x) {x : M} (hx : x ∈ s.zeros) :
    ∃ c : Seam.Loop M, Seam.carrier c ⊆ s.zeros ∧
      ∀ᶠ y in 𝓝 x, y ∈ s.zeros → y ∈ Seam.carrier c := by
  have ha := zero_charts (s := s) (fun x hx => by
    obtain ⟨i,hi,hh⟩ := h x hx
    exact ⟨i,hi,hh.1⟩)
  obtain ⟨D⟩ := Contours.of_charts ha s.closed.isCompact
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover.subset hx)
  obtain ⟨c,hc⟩ := smooth_contours h D
  refine ⟨c i,?_⟩
  rw [hc]
  exact ⟨D.subset i,D.near hi⟩

end Potential.Signed

end BKP.Intersection
