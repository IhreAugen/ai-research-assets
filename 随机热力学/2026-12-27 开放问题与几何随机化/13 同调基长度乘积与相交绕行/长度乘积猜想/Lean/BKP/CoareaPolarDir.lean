module

public import BKP.CoareaPolarOrient

/-!
# 任意简单边界圈的方向

用开参数区间上的局部严格升降来确定正负方向。
两张正向图比较时先避开两个可能的角点，再利用切向坐标的同向性。
圈上的连续参数无需光滑、绝对连续或具有非零速度。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

/-- 真表示与图的纵坐标同向，假表示反向。 -/
def ordered (b : Bool) (u v : ℝ) : Prop := if b then u < v else v < u

def Moves (vol : TopForm X) (U : Set X) (p : I → X) (t : I) (b : Bool) : Prop :=
  ∃ (x : X) (A : Frame vol U x) (D : Set I), D ∈ 𝓝 t ∧
    (∀ r ∈ D, p r ∈ A.e.source ∧ p r ∈ frontier U) ∧
    ∀ r ∈ D, ∀ s ∈ D, r < s → ordered b (A.e (p r)).2 (A.e (p s)).2

variable {p : I → X} {t : I} {b c : Bool}

theorem Moves.near (h : Moves vol U p t b) : ∀ᶠ u in 𝓝 t, Moves vol U p u b := by
  obtain ⟨x,A,D,hd,hp,hm⟩ := h
  exact (eventually_mem_nhds_iff.mpr hd).mono fun _ h ↦ ⟨x,A,D,h,hp,hm⟩

theorem right (ht : t ∈ Ioo (0:I) 1) {D : Set I} (hd : D ∈ 𝓝 t) :
    ∃ s ∈ Ioo (0:I) 1, t < s ∧ D ∈ 𝓝 s := by
  obtain ⟨a,d,ha,hd',hs⟩ := Line.inner_interval ht hd
  obtain ⟨s,hl,hr⟩ := exists_between hd'
  exact ⟨s,⟨ht.1.trans hl,hr.trans_le le_top⟩,hl,
    mem_of_superset (Icc_mem_nhds (ha.trans hl) hr) hs⟩

theorem Moves.unique (h : Moves vol U p t b) (k : Moves vol V p t c)
    (hu : IsOpen U) (hv : IsOpen V) (he : U =ᶠ[𝓝 (p t)] V)
    (hp : Continuous p) (ht : t ∈ Ioo (0:I) 1) : b = c := by
  obtain ⟨x,A,D,hd,hA,hm⟩ := h
  obtain ⟨y,B,E,hf,hB,hn⟩ := k
  have avoid (z : X) : ∀ᶠ r in 𝓝 t, t < r → p r ≠ z := by
    by_cases htz : p t = z
    · subst z
      filter_upwards [hd] with r hr htr he'
      have h := hm t (mem_of_mem_nhds hd) r hr htr
      rw [he'] at h
      cases b <;> exact (lt_irrefl _ h)
    filter_upwards [hp.continuousAt.eventually_ne htz] with r hr _
    exact hr
  have he' : ∀ᶠ r in 𝓝 t, U =ᶠ[𝓝 (p r)] V :=
    hp.continuousAt.eventually (eventually_eventually_nhds.mpr he)
  obtain ⟨r,hr,htr,hr'⟩ := right ht (inter_mem (inter_mem hd hf)
    ((avoid x).and ((avoid y).and he')))
  obtain ⟨⟨hrD,hrE⟩,hx,hy,he''⟩ := mem_of_mem_nhds hr'
  have hh := compare A B hu hv he'' (hA _ hrD).2 (hA _ hrD).1 (hB _ hrE).1 (hx htr) (hy htr)
  obtain ⟨s,_,hrs,hs⟩ := right hr (inter_mem hr' (hp.continuousAt.eventually hh))
  obtain ⟨⟨⟨hsD,hsE⟩,_⟩,hc⟩ := mem_of_mem_nhds hs
  have ha := hm r hrD s hsD hrs
  have hb := hn r hrE s hsE hrs
  have hz := hc (hA _ hsD).2
  cases b <;> cases c
  · rfl
  · exact (not_lt_of_ge (le_of_lt (hz.2 ha)) hb).elim
  · exact (not_lt_of_ge (le_of_lt (hz.1 ha)) hb).elim
  · rfl

theorem direction_at (hu : IsOpen U) (hf : ∀ x ∈ frontier U, Nonempty (Frame vol U x))
    (hp : Continuous p) (hi : InjOn p (Iio 1)) (h : range p ⊆ frontier U)
    (ht : t ∈ Ioo (0:I) 1) : ∃ b, Moves vol U p t b := by
  obtain ⟨A⟩ := hf _ (h (mem_range_self t))
  obtain ⟨l,r,hl,hr,hs⟩ := Line.inner_interval ht
    (inter_mem (hp.continuousAt.preimage_mem_nhds (A.e.open_source.mem_nhds A.mem))
      (Iio_mem_nhds ht.2))
  let g (s : I) := (A.e (p s)).2
  have hc : ContinuousOn g (Icc l r) :=
    (A.e.continuousOn.comp hp.continuousOn (fun _ ha ↦ (hs ha).1)).snd
  have hz (s) (ha : s ∈ Icc l r) : (A.e (p s)).1 = 0 :=
    (A.toHalfChart.boundary hu (hs ha).1).mp (h (mem_range_self s))
  have hj : InjOn g (Icc l r) :=
    fun s ha u hb he ↦ hi (hs ha).2 (hs hb).2
      (A.e.injOn (hs ha).1 (hs hb).1 (Prod.ext ((hz _ ha).trans (hz _ hb).symm) he))
  have hh (s) (hs' : s ∈ Icc l r) : p s ∈ A.e.source ∧ p s ∈ frontier U :=
    ⟨(hs hs').1,h (mem_range_self s)⟩
  rcases hc.strictMonoOn_of_injOn_Icc' (hl.trans hr).le hj with hm|hm
  · exact ⟨true,_,A,_,Icc_mem_nhds hl hr,hh,fun _ h₁ _ h₂ ↦ hm h₁ h₂⟩
  exact ⟨false,_,A,_,Icc_mem_nhds hl hr,hh,fun _ h₁ _ h₂ ↦ hm h₁ h₂⟩

theorem direction (hu : IsOpen U) (hf : ∀ x ∈ frontier U, Nonempty (Frame vol U x))
    (hp : Continuous p) (hi : InjOn p (Iio 1)) (h : range p ⊆ frontier U) :
    ∃ b, ∀ t ∈ Ioo (0:I) 1, Moves vol U p t b := by
  let D := Ioo (0:I) 1
  choose f hm using (fun u : D ↦ direction_at hu hf hp hi h u.property)
  have hc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (hm u).near] with v hv
    exact (hm v).unique hv hu hu (Eventually.of_forall fun _ ↦ Iff.rfl) hp v.property
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let v : D := ⟨half,by change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1; norm_num⟩
  refine ⟨f v,fun u hu ↦ ?_⟩
  rw [hc.apply_eq_of_preconnectedSpace v ⟨u,hu⟩]
  exact hm ⟨u,hu⟩

end BKP.Coarea.Oriented
