module

public import BKP.CoareaMotionGeometry

/-!
# 树边界的实际投影

奇点处的投影无须连续。避开奇点的每条源圆按原参数投影，
所得闭路即使自交或重合也保留每一段的重数。全部源圆、单射性以及
跨树边的不交性均由几何分区树产生。穿孔域上的填充另列为条件。
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory BKP.Tree BKP.Tree.Paired BKP.Tree.Paired.Boundary
open scoped Topology Classical ENNReal

namespace BKP.Coarea.Motion.Geometry

variable {m k l : ℕ} {M S : Type*} [MetricSpace M] [MeasurableSpace M]
  [ChartedSpace Plane M] [MetricSpace S] {ν : Measure M} {F : Finset M} {W : ℝ}
  {T : Terminals M m} {Z : Construction T ν W F} (G : Geometry Z)

theorem avoids (e : Branch Z.a T.J) (i : Fin (G.circles e).count) :
    range ((G.circles e).loop i).2 ⊆ (F : Set M)ᶜ := by
  intro x hx hF
  exact Z.avoids_forbidden (depth_le e) (below_mem e) (Finset.mem_union_left _ hF)
    ((G.circles e).boundary i hx)

/-- 所有源分量两两不交，包括来自不同层但带相同终端集的分量。 -/
theorem separate :
    Pairwise (fun a b : (e : Branch Z.a T.J) × Fin (G.circles e).count ↦
      Disjoint (range ((G.circles a.1).loop a.2).2) (range ((G.circles b.1).loop b.2).2)) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ h
  by_cases he : e = d
  · subst d
    exact (G.circles e).separate (show i ≠ j from fun h' ↦ h (by rw [h']))
  exact (Z.frontiers_disjoint (below_mem e) (below_mem d)
    (fun hh ↦ he (branch_ext hh.1 hh.2))).mono
      ((G.circles e).boundary i) ((G.circles d).boundary j)

variable {ρ : M → S} {w : M → ℝ≥0∞}

omit [MeasurableSpace M] [ChartedSpace Plane M] in
theorem continuous_off (hc : ∀ x ∉ F, ControlAt ρ w x) : ContinuousOn ρ (F : Set M)ᶜ := by
  intro x hx
  obtain ⟨V,K,ho,hv,hl,_⟩ := hc x hx 2 (by norm_num)
  exact (hl.continuousOn.continuousAt (ho.mem_nhds hv)).continuousWithinAt

/-- 参数沿用源圆的原参数，故回折和多次经过均不会被去重。 -/
def image (hr : ContinuousOn ρ (F : Set M)ᶜ) (e : Branch Z.a T.J)
    (i : Fin (G.circles e).count) : RingLoop S :=
  let b := (G.circles e).loop i
  ⟨ρ b.1,⟨⟨ρ ∘ b.2,hr.comp_continuous b.2.continuous
    (fun s ↦ G.avoids e i (mem_range_self s))⟩,congrArg ρ b.2.source,congrArg ρ b.2.target⟩⟩


section Length

variable [BorelSpace M] [MeasurableSpace S] [BorelSpace S]

theorem image_length (hw : Measurable w) (hc : ∀ x ∉ F, ControlAt ρ w x)
    (e : Branch Z.a T.J) :
    ∑ i, (G.image (continuous_off hc) e i).2.length ≤
      weighted w (frontier (Z.domain (depth e) (below e))) := by
  refine projected_total (fun i ↦ ((G.circles e).loop i).2) _ hw ?_
    (fun i ↦ ((G.circles e).loop i).2.continuous)
    (G.circles e).simple (G.circles e).boundary (G.circles e).separate (fun _ ↦ rfl)
  intro x hx
  exact hc x (fun hm ↦ Z.avoids_forbidden (depth_le e) (below_mem e)
    (Finset.mem_union_left _ hm) hx)

theorem image_rect (hν : ν = weighted w) (hw : Measurable w)
    (hc : ∀ x ∉ F, ControlAt ρ w x) (e : Branch Z.a T.J) (i : Fin (G.circles e).count) :
    (G.image (continuous_off hc) e i).2.length ≠ ⊤ := by
  have he := G.image_length hw hc e
  rw [← hν] at he
  apply ne_top_of_le_ne_top (Z.perimeter_finite (below_mem e))
  exact (Finset.single_le_sum (f := fun i ↦ (G.image (continuous_off hc) e i).2.length)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans he

end Length

section Filling

variable {Y : Type*} [TopologicalSpace Y] {α : Fin k → RingLoop S} {ζ : Fin l → RingLoop S}
  (D : PoleImages α ζ) (p n : Fin k → Fin m) (u : Fin l → M) (π : C(Y,S))
  (hr : ContinuousOn ρ (F : Set M)ᶜ)

/-- 下游的剖分条件，所用外圈均已由几何分区树指定。
这里没有从局部图自动取得一致三角剖分。 -/
def Fillings : Prop := ∀ e : Branch Z.a T.J, Filled π
  (D.rims (Z.domain (depth e) (below e)) (T.p ∘ p) (T.p ∘ n) u (G.image hr e))

def projected (h : G.Fillings D p n u π hr) : Projected Z p n D u π where
  count e := (G.circles e).count
  loops := G.image hr
  filling := h

def sources (h : G.Fillings D p n u π hr) : Sources (G.projected D p n u π hr h) ρ where
  curve e i := ((G.circles e).loop i).2
  cont e i := ((G.circles e).loop i).2.continuous
  simple e := (G.circles e).simple
  boundary e := (G.circles e).boundary
  separate e := (G.circles e).separate
  maps _ _ := rfl

end Filling

end BKP.Coarea.Motion.Geometry
