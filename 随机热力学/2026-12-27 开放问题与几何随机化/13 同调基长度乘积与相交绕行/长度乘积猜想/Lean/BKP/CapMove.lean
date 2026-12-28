module

public import BKP.CapOffset

/-!
# 在整个闭底面上拼合领圈推移

每张帽图的领圈与其他帽图不交。截断使推移在各领圈的外缘附近恒等。
-/

@[expose] public noncomputable section
namespace BKP.Tube.System
open Set Filter Function unitInterval Coarea Manifold Bundle Topology
open scoped Topology ContDiff Bundle Classical ENNReal
local notation "J" => 𝓘(ℝ, Plane)
variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A)
  [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]

def move (u : ℝ) (x : S.Capped) : S.Capped :=
  if h : ∃ a, x ∈ (S.attach_chart a).target then
    S.attach h.choose (S.slide h.choose u ((S.attach_chart h.choose).symm x))
  else x

def belt : Set S.Capped := ⋃ a, S.attach a '' S.margin a

theorem belt_closed : IsClosed S.belt :=
  isClosed_iUnion_of_finite (fun a =>
    ((S.margin_compact a).image_of_continuousOn ((S.attach_cont a).mono
      (S.margin_patch a))).isClosed)

theorem move_chart (u : ℝ) (a : S.Side) {x : S.Capped}
    (hx : x ∈ (S.attach_chart a).target) :
    S.move u x = S.attach a (S.slide a u ((S.attach_chart a).symm x)) := by
  let h : ∃ b, x ∈ (S.attach_chart b).target := ⟨a,hx⟩
  have he : h.choose = a := by
    by_contra hc
    exact disjoint_left.mp (S.chart_apart hc) h.choose_spec hx
  rw [move,dite_eq_left h,he]

theorem move_attach (u : ℝ) (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.move u (S.attach a p) = S.attach a (S.slide a u p) := by
  rw [S.move_chart u a (x := S.attach a p) ((S.attach_chart a).map_source hp)]
  exact congrArg (S.attach a ∘ S.slide a u) ((S.attach_chart a).left_inv hp)

theorem move_away (u : ℝ) {x : S.Capped} (hx : x ∉ S.belt) : S.move u x = x := by
  by_cases hm : ∃ a, x ∈ (S.attach_chart a).target
  · obtain ⟨a,p,hp,rfl⟩ := hm
    have hr : S.width / 2 ≤ S.height a (rad p) :=
      le_of_not_gt fun h => hx (mem_iUnion.mpr ⟨a,p,h.le,rfl⟩)
    rw [S.move_attach u a hp,S.slide_flat a u hr]
  rw [move,dite_eq_right hm]

@[simp] theorem move_zero (x : S.Capped) : S.move 0 x = x := by
  by_cases hx : x ∈ S.belt
  · obtain ⟨a,p,hp,rfl⟩ := mem_iUnion.mp hx
    rw [S.move_attach 0 a (S.margin_patch a hp),S.slide_zero]
  exact S.move_away 0 hx

theorem move_inside {u : ℝ} (hu : u ∈ Ioo 0 (S.width / 2)) {x : S.Capped} (hx : x ∈ S.bottom) :
    S.move u x ∈ range S.put := by
  by_cases h : x ∈ S.belt
  · obtain ⟨a,p,hp,rfl⟩ := mem_iUnion.mp h
    have hw := S.margin_patch a hp
    have hs := S.slide_shell a ((S.bottom_at a hw).mp hx) hw hu
    rw [S.move_attach u a hw]
    exact (S.attach_in_base_iff a (S.slide_patch _ ((S.bottom_at a hw).mp hx) hw
      ⟨hu.1.le,hu.2⟩)).mpr hs
  rw [S.move_away u h]
  cases x with
  | base v => exact ⟨v,rfl⟩
  | disk a p => exact False.elim (h (mem_iUnion.mpr
      ⟨a,p.val,S.margin_disc _ p.property,S.attach_disk a p.val p.property⟩))

theorem slide_cont (a : S.Side) (u : ℝ) {p : Point} (hp : 1 ≤ rad p) :
    ContinuousAt (uncurry (S.slide a)) (u,p) :=
  continuousAt_snd.add (continuousAt_fst.smul
    ((S.field_diff a (zero_lt_one.trans_le hp)).continuousAt.comp_of_eq continuousAt_snd rfl))

theorem move_cont {x : S.Capped} (hx : x ∈ S.bottom) {u : ℝ} (hu : u ∈ Ico 0 (S.width/2)) :
    ContinuousAt (uncurry S.move) (u,x) := by
  by_cases h : x ∈ S.belt
  · obtain ⟨a,p,hp,rfl⟩ := mem_iUnion.mp h
    let e := S.attach_chart a
    have hw := S.margin_patch a hp
    have hr := (S.bottom_at a hw).mp hx
    have ht : S.attach a p ∈ e.target := e.map_source hw
    have he : e.symm (S.attach a p) = p := e.left_inv hw
    have hg : ContinuousAt (fun z : ℝ × S.Capped => (z.1,e.symm z.2)) (u,S.attach a p) :=
      continuousAt_fst.prodMk_nhds ((e.continuousAt_symm ht).comp_of_eq continuousAt_snd rfl)
    have hf := (S.slide_cont a u hr).comp_of_eq hg (Prod.ext rfl he)
    have ha := (S.attach_cont a).continuousAt ((S.patch_open a).mem_nhds
      (S.slide_patch a hr hw hu))
    apply (ha.comp_of_eq hf (by simp [Function.comp,he])).congr
    filter_upwards [continuousAt_snd.eventually (e.open_target.eventually_mem ht)] with z hz
    exact (S.move_chart z.1 a hz).symm
  refine continuousAt_snd.congr ?_
  filter_upwards [continuousAt_snd.eventually (S.belt_closed.isOpen_compl.eventually_mem h)] with z hz
  exact (S.move_away _ hz).symm

end BKP.Tube.System
