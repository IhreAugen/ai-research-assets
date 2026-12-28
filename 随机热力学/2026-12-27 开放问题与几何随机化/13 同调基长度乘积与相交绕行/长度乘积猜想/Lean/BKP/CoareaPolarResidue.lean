module

public import BKP.CoareaPolarHoles
public import BKP.CoareaPolarProbe

/-!
# 极点的整数局部读数

取任意充分小的正半径。纬线有光滑边界图，投影仅需与指定闭路
正向或反向自由同伦。每个极点的符号一次选定，对所有开域同时有效。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open BKP.Tree.Paired BKP.Tree.Paired.Boundary BKP.Coarea.Contour.Family.Split

open BKP.Coarea.Polar

variable {S ι : Type*} [MetricSpace S] {ρ : X → S} {p : ι → X} {i : ι}
  {a c : RingLoop S}

def clsZ (a : RingLoop S) : H1 ℤ S := loopClass ℤ a.2

theorem clsZ_opposite (a : RingLoop S) : clsZ (opposite a) = -clsZ a :=
  Subtype.ext (BKP.Singular.reverse ℤ a.2)

theorem clsZ_free (h : freely a c) : clsZ a = clsZ c := by
  obtain ⟨H,h₀,h₁,he⟩ := h
  exact free_homotopy ℤ H h₀ h₁ he

theorem wind_sign (h : winds a c) (b : Bool) :
    ∃ d : Bool, sign b • clsZ a = sign d • clsZ c := by
  rcases h with h|h
  · exact ⟨b,by rw [clsZ_free h]⟩
  exact ⟨!b,by rw [clsZ_free h,clsZ_opposite,sign_neg,neg_smul,smul_neg]⟩

theorem probe_value (Q : Probe p i ρ c) (H : Good vol Q.U) (h : ContinuousOn ρ (range p)ᶜ) :
    ∃ (R : Hole vol p i) (b : Bool), R.value h = sign b • clsZ c := by
  let R : Hole vol p i := ⟨Q.U,H,Q.contains,Q.reference.family⟩
  let ha := h.mono (Q.contains.away H.opened)
  refine ⟨R,H.spin Q.reference.family (),?_⟩
  change (∑ j : Unit, sign (H.spin Q.reference.family j) •
      loopClass ℤ (Q.reference.family.mapped ha j).2) = _
  rw [Fintype.sum_unique]
  have he : loopClass ℤ (Q.reference.family.mapped ha ()).2 = clsZ c := by
    apply Subtype.ext
    change edge ℤ (Q.reference.family.mapped ha ()).2.toContinuousMap =
      edge ℤ c.2.toContinuousMap
    exact congrArg (edge ℤ) (ContinuousMap.ext Q.maps)
  rw [he]

variable [IsManifold J ∞ X]

theorem trace_value [Finite ι] (hv : Orientation vol) (hp : Injective p)
    (h : ContinuousOn ρ (range p)ᶜ) (ht : Traces ρ (p i) a) (hw : winds a c) :
    ∃ (R : Hole vol p i) (b : Bool), R.value h = sign b • clsZ c := by
  obtain ⟨C,hs,hm,hc,he⟩ := ht
  obtain ⟨r,⟨hr,hy⟩,hρ⟩ := ((small_encloses hp hs hm hc).and he).exists
  have hg : Good vol (C.e '' disk r) :=
    ⟨hr.tame,fun x hx ↦ frame_side hv (hr.smooth_frontier x hx)⟩
  obtain ⟨R,b,hb⟩ := probe_value (hr.probe hy hρ) hg h
  obtain ⟨d,hd⟩ := wind_sign hw b
  exact ⟨R,d,hb.trans hd⟩

variable [CompactSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)] [ChartedSpace Plane S] [Fintype ι]

def Reads (vol : TopForm X) (p : ι → X) (ρ : X → S) (h : ContinuousOn ρ (range p)ᶜ)
    (v : ι → H1 ℤ S) : Prop :=
  ∀ (U : Set X) (H : Good vol U) (A : Family (frontier U))
    (he : frontier U ⊆ (range p)ᶜ),
    H.total A (h.mono he) = ∑ i, if p i ∈ U then v i else 0

theorem residues (hv : Orientation vol) (hp : Injective p) (h : ContinuousOn ρ (range p)ᶜ)
    {a c : ι → RingLoop S} (ht : ∀ i, Traces ρ (p i) (a i)) (hw : ∀ i, winds (a i) (c i)) :
    ∃ b : ι → Bool, Reads vol p ρ h (fun i ↦ sign (b i) • clsZ (c i)) := by
  choose R b hr using (fun i ↦ trace_value hv hp h (ht i) (hw i))
  refine ⟨b,?_⟩
  intro U H A he
  let s := Finset.univ.filter (fun i ↦ p i ∈ U)
  have hs : Encloses p U s := by
    constructor
    · exact fun i hi ↦ (Finset.mem_filter.mp hi).2
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
      by_contra hn
      exact he (a := p i) (by rw [H.opened.frontier_eq]; exact ⟨hi,hn⟩) (mem_range_self i)
  rw [total_poles hv R h H A hs,← Finset.sum_filter]
  exact Finset.sum_congr rfl (fun i _ ↦ hr i)

omit [IsManifold J ∞ X] [CompactSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)] [ChartedSpace Plane S] in
theorem Reads.balance {v : ι → H1 ℤ S} {h : ContinuousOn ρ (range p)ᶜ}
    (H : Reads vol p ρ h v) : ∑ i, v i = 0 := by
  let A : Family (frontier (univ : Set X)) :=
    ⟨Empty,inferInstance,Empty.elim,fun i ↦ i.elim,fun {i} ↦ i.elim,by simp⟩
  have ha := H univ (Good.all vol) A (by simp)
  have h₀ : (Good.all vol).total A (h.mono (by simp)) = 0 :=
    Finset.sum_eq_zero (fun i _ ↦ (show Empty from i).elim)
  rw [h₀] at ha
  simpa using ha.symm

end BKP.Coarea.Oriented
