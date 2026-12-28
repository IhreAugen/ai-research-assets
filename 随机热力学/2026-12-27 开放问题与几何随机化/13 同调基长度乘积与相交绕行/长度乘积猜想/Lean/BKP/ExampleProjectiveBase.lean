module

public import BKP.CanonicalSurface
public import Mathlib.Topology.Algebra.Projectivization

/-!
# 实射影平面的光滑结构

用三个仿射坐标图给出实际的紧连通二维光滑流形。
-/

@[expose] public noncomputable section

namespace BKP.ExampleProjective

open Set MeasureTheory Manifold Bundle Singular Filter unitInterval Intersection
open scoped Topology

open scoped ContDiff Bundle ENNReal Classical

local notation "J" => 𝓘(ℝ, Plane)

open scoped LinearAlgebra.Projectivization
open Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000

abbrev V := Fin 3 → ℝ
abbrev X := ℙ ℝ V
abbrev N := {v : V // v ≠ 0}

lemma exists_coord {v : V} (h : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! hh
  exact h (funext hh)

lemma contVal (i : Fin 3) : Continuous (fun v : N => v.val i) :=
  (continuous_apply i).comp continuous_subtypeVal

instance hausdorff : T2Space X := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (Projectivization.isOpenQuotientMap_mk' (V := V) (K := ℝ))).mpr
  have h : {q : N × N | Projectivization.mk' ℝ q.1 = Projectivization.mk' ℝ q.2} =
      ⋂ i : Fin 3, ⋂ j : Fin 3, {q : N × N | q.1.val i * q.2.val j = q.1.val j * q.2.val i} := by
    ext ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    simp only [mem_ofPred_eq, mem_iInter]
    change Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw ↔ _
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨a,rfl⟩ i j
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · intro he
      obtain ⟨i,hi⟩ := exists_coord hw
      refine ⟨v i / w i, ?_⟩
      funext j
      change v i / w i * w j = v j
      rw [div_mul_eq_mul_div, div_eq_iff hi]
      exact he i j
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (((contVal i).comp continuous_fst).mul ((contVal j).comp continuous_snd))
      (((contVal j).comp continuous_fst).mul ((contVal i).comp continuous_snd))

instance compact : CompactSpace X := by
  let S := Metric.sphere (0 : V) 1
  have hS : ∀ v : S, v.val ≠ 0 := by
    intro v hv
    have h := mem_sphere_zero_iff_norm.mp v.property
    simp [hv] at h
  let f : S → X := fun v => Projectivization.mk ℝ v.val (hS v)
  have hf : Continuous f := Projectivization.continuous_mk continuous_subtypeVal hS
  have hs : Surjective f := by
    intro p
    let v := ‖p.rep‖⁻¹ • p.rep
    have hn : ‖p.rep‖ ≠ 0 := norm_ne_zero_iff.mpr p.rep_ne_zero
    have hv : v ∈ S := by
      rw [mem_sphere_zero_iff_norm]
      simp [v, norm_smul, hn]
    refine ⟨⟨v,hv⟩, ?_⟩
    exact ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ p.rep_ne_zero).mpr
      ⟨‖p.rep‖⁻¹,rfl⟩).trans p.mk_rep
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ⟨by rw [← hs.range_eq]; exact isCompact_range hf⟩

def U (i : Fin 3) : Set X := {p | p.rep i ≠ 0}

lemma cover (p : X) : ∃ i, p ∈ U i := exists_coord p.rep_ne_zero

lemma mk_mem (v : V) (hv : v ≠ 0) (i : Fin 3) :
    Projectivization.mk ℝ v hv ∈ U i ↔ v i ≠ 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  change (Projectivization.mk ℝ v hv).rep i ≠ 0 ↔ _
  rw [← ha]
  change (a : ℝ) * v i ≠ 0 ↔ _
  simp [a.ne_zero]

lemma Uopen (i : Fin 3) : IsOpen (U i) := by
  rw [← (Projectivization.isQuotientMap_mk' (V := V) (K := ℝ)).isOpen_preimage]
  have he : Projectivization.mk' ℝ ⁻¹' U i = {v : N | v.val i ≠ 0} := by
    ext v
    exact mk_mem v.val v.property i
  rw [he]
  exact isOpen_ne_fun (contVal i) continuous_const

def ratio (i j : Fin 3) (p : X) := p.rep j / p.rep i

lemma ratio_mk (v : V) (hv : v ≠ 0) (i j : Fin 3) :
    ratio i j (Projectivization.mk ℝ v hv) = v j / v i := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  unfold ratio
  rw [← ha]
  exact mul_div_mul_left _ _ a.ne_zero

lemma ratio_cont (i j : Fin 3) : ContinuousOn (ratio i j) (U i) := by
  rw [(Projectivization.isQuotientMap_mk' (V := V) (K := ℝ)).continuousOn_isOpen_iff (Uopen i)]
  have he : ratio i j ∘ Projectivization.mk' ℝ = fun v : N => v.val j / v.val i := by
    funext v
    exact ratio_mk v.val v.property i j
  rw [he]
  exact ContinuousOn.div (contVal j).continuousOn (contVal i).continuousOn
    (fun v hv => (mk_mem v.val v.property i).mp hv)

abbrev coord := EuclideanSpace.equiv (Fin 2) ℝ

def w (i : Fin 3) (z : Plane) : V :=
  i.insertNth (α := fun _ => ℝ) 1 (fun k => z k)

@[simp] lemma w_main (i : Fin 3) (z : Plane) : w i z i = 1 :=
  Fin.insertNth_apply_same _ _ _

@[simp] lemma w_tail (i : Fin 3) (z : Plane) (k : Fin 2) :
    w i z (i.succAbove k) = z k :=
  Fin.insertNth_apply_succAbove _ _ _ _

lemma w_ne (i : Fin 3) (z : Plane) : w i z ≠ 0 := by
  intro he
  simpa using congrFun he i

lemma w_smooth (i j : Fin 3) : ContDiff ℝ ∞ (fun z => w i z j) := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp only [w_main]
    exact contDiff_const
  · simp only [w_tail]
    exact (ContinuousLinearMap.proj k ∘L coord.toContinuousLinearMap).contDiff

def u (i : Fin 3) (p : X) : Plane :=
  coord.symm (fun k => ratio i (i.succAbove k) p)

def back (i : Fin 3) (z : Plane) : X :=
  Projectivization.mk ℝ (w i z) (w_ne i z)

lemma back_mem (i : Fin 3) (z : Plane) : back i z ∈ U i :=
  (mk_mem _ _ _).mpr (by simp)

lemma back_ratio (i j : Fin 3) (z : Plane) : ratio i j (back i z) = w i z j := by
  rw [back, ratio_mk, w_main, div_one]

lemma w_u (i j : Fin 3) (p : X) (hp : p ∈ U i) :
    w i (u i p) j = ratio i j p := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · rw [w_main]
    exact (div_self (show p.rep j ≠ 0 from hp)).symm
  · rw [w_tail]
    rfl

lemma back_u (i : Fin 3) (p : X) (hp : p ∈ U i) : back i (u i p) = p := by
  refine Eq.trans ?_ (Projectivization.mk_rep p)
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨(p.rep i)⁻¹, ?_⟩
  funext j
  rw [w_u i j p hp]
  simp [ratio, div_eq_inv_mul]

lemma u_back (i : Fin 3) (z : Plane) : u i (back i z) = z := by
  apply coord.injective
  rw [u, coord.apply_symm_apply]
  funext k
  simp only [back_ratio, w_tail]
  rfl

lemma cont_back (i : Fin 3) : Continuous (back i) :=
  Projectivization.continuous_mk (continuous_pi fun j => (w_smooth i j).continuous) _

def chart (i : Fin 3) : OpenPartialHomeomorph X Plane where
  toFun := u i
  invFun := back i
  source := U i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := back_mem i z
  left_inv' p h := back_u i p h
  right_inv' z _ := u_back i z
  open_source := Uopen i
  open_target := isOpen_univ
  continuousOn_toFun := coord.symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun k => ratio_cont i (i.succAbove k))
  continuousOn_invFun := (cont_back i).continuousOn

instance charts : ChartedSpace Plane X where
  atlas := range chart
  chartAt p := chart (cover p).choose
  mem_chart_source p := (cover p).choose_spec
  chart_mem_atlas _ := mem_range_self _

instance manifold : IsManifold J ∞ X := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z hz
  have hj : w i z j ≠ 0 := (mk_mem _ _ _).mp hz.1.2
  change ContDiffWithinAt ℝ ∞ (u j ∘ back i) _ z
  have h : u j ∘ back i = fun y =>
      coord.symm (fun k => w i y (j.succAbove k) / w i y j) := by
    funext y
    simp only [Function.comp_apply, u, back, ratio_mk]
  rw [h]
  apply ContDiffAt.contDiffWithinAt
  apply coord.symm.contDiff.contDiffAt.comp
  exact contDiffAt_pi.mpr fun k =>
    (w_smooth i _).contDiffAt.div (w_smooth i j).contDiffAt hj


def center : X := Projectivization.mk ℝ (fun _ => 1 : V)
  (fun h => one_ne_zero (congrFun h 0))

lemma center_mem (i : Fin 3) : center ∈ U i := (mk_mem _ _ _).mpr one_ne_zero

lemma center_ratio (i j : Fin 3) : ratio i j center = 1 := by
  rw [center, ratio_mk]
  exact one_div_one

/-- 在一张仿射图中作直线段。 -/
def stroke (i : Fin 3) {p q : X} (hp : p ∈ U i) (hq : q ∈ U i) : Path p q :=
  ((Path.segment (u i p) (u i q)).map (cont_back i)).cast
    (back_u i p hp).symm (back_u i q hq).symm

lemma stroke_mem (i : Fin 3) {p q : X} (hp : p ∈ U i) (hq : q ∈ U i) (t : I) :
    stroke i hp hq t ∈ U i := back_mem i _

lemma stroke_ratio (i j : Fin 3) {p q : X} (hp : p ∈ U i) (hq : q ∈ U i) (t : I) :
    ratio i j (stroke i hp hq t) =
      (1-(t:ℝ)) * ratio i j p + (t:ℝ) * ratio i j q := by
  change ratio i j (back i (Path.segment _ _ t)) = _
  rw [back_ratio, Path.segment_apply, AffineMap.lineMap_apply_module, ← w_u i j p hp,
    ← w_u i j q hq]
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp only [w_main]
    ring
  · simp only [w_tail, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma U_connected (i : Fin 3) : IsPathConnected (U i) :=
  ⟨center, center_mem i, fun _ h => ⟨stroke i (center_mem i) h, stroke_mem i _ h⟩⟩

instance connected : PathConnectedSpace X := by
  have joins (p : X) : Joined center p := by
    obtain ⟨i,h⟩ := cover p
    exact ⟨stroke i (center_mem i) h⟩
  exact ⟨⟨center⟩,fun x y => (joins x).symm.trans (joins y)⟩

end BKP.ExampleProjective
