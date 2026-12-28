module
public import BKP.TubeCapped

/-!
# 封帽面的 Hausdorff 性、紧性及连通性

赤道附近用原曲面的带坐标分离开补集中的点。取较窄管带以外的闭核和
扩大半圈宽的闭帽，得到有限个紧集的覆盖。开补集连通时封帽面也连通。
-/

@[expose] public noncomputable section
open scoped Classical Real ENNReal Topology ContDiff RealInnerProductSpace Bundle
open Topology BKP.Coarea MeasureTheory Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

namespace System
variable (S : System A)
variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

lemma ann_on_seam (a : S.Side) {p : Point} (hp : rad p = 1) :
    S.ann a p ∈ Seam.removed A := by
  rw [ann,hp,height_one,rim_axis]
  exact mem_iUnion.mpr ⟨a.val.1.val,mem_iUnion.mpr ⟨a.val.1.property,run_mem _ _⟩⟩

lemma disjoint_base_disk (x : ↥(Seam.space A)) (a : S.Side) (p : ↥Disc) :
    Disjoint (𝓝 (Capped.base x : S.Capped)) (𝓝 (Capped.disk a p)) := by
  rw [← S.attach_disk a p.val p.property]
  have hs := S.patch_mem a p.property
  apply Filter.disjoint_iff.mpr
  rcases (show rad p.val ≤ 1 from p.property).lt_or_eq with hp | hp
  · refine ⟨_,S.base_open.image_mem_nhds.mpr univ_mem,_,
      (S.attach_chart a).image_mem_nhds hs (rad_cont.continuousAt.eventually
        (gt_mem_nhds hp)),?_⟩
    apply Set.disjoint_image_image
    intro y _ q hq he
    have hq' : rad q ≤ 1 := le_of_lt hq
    rw [S.attach_chart_apply,S.attach_disk _ _ hq'] at he
    cases he
  have hn : x.val ≠ S.ann a p.val := by
    intro he
    exact x.property (he.symm ▸ S.ann_on_seam a hp)
  obtain ⟨D,E,hd,he,ha⟩ := t2_separation_nhds hn
  have hu : ContinuousAt (S.ann a) p.val :=
    (S.ann_diffeo a (hp.symm ▸ zero_lt_one) (by simpa [hp] using S.pos)).1.continuousAt
  have hm : S.patch a ∩ S.ann a ⁻¹' E ∈ 𝓝 p.val :=
    inter_mem ((S.patch_open a).mem_nhds hs) (hu.preimage_mem_nhds he)
  have hD : (Subtype.val : ↥(Seam.space A) → M) ⁻¹' D ∈ 𝓝 x :=
    continuousAt_subtypeVal.preimage_mem_nhds hd
  refine ⟨_,S.base_open.image_mem_nhds.mpr hD,_,
    (S.attach_chart a).image_mem_nhds hs hm,?_⟩
  apply Set.disjoint_image_image
  intro y hy q hq hyq
  rw [S.attach_chart_apply] at hyq
  have hshell := (S.attach_in_base_iff a hq.1).mp ⟨y,hyq⟩
  rw [S.attach_base a q hshell] at hyq
  have hpq : y.val = S.ann a q := congrArg Subtype.val (S.base_injective hyq)
  exact Set.disjoint_left.mp ha hy (hpq.symm ▸ (show S.ann a q ∈ E from hq.2))

instance cappedT2 : T2Space S.Capped := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y hne
  cases x with
  | base x =>
    cases y with
    | base y =>
      obtain ⟨D,E,hd,he,ha⟩ := t2_separation_nhds
        (show x ≠ y from fun h => hne (congrArg Capped.base h))
      exact Filter.disjoint_iff.mpr ⟨_,S.base_open.image_mem_nhds.mpr hd,_,
        S.base_open.image_mem_nhds.mpr he,Set.disjoint_image_image
          (fun _ hu _ hv h => Set.disjoint_left.mp ha (S.base_injective h ▸ hu) hv)⟩
    | disk a p => exact S.disjoint_base_disk x a p
  | disk a p =>
    cases y with
    | base y => exact (S.disjoint_base_disk y a p).symm
    | disk b q =>
      by_cases hab : a = b
      · subst b
        have hneq : p.val ≠ q.val := fun h => hne (congrArg (Capped.disk a) (Subtype.ext h))
        obtain ⟨D,E,hd,he,ha⟩ := t2_separation_nhds hneq
        rw [← S.attach_disk a p.val p.property,← S.attach_disk a q.val q.property]
        have hp := S.patch_mem a p.property
        have hq := S.patch_mem a q.property
        refine Filter.disjoint_iff.mpr ⟨_,(S.attach_chart a).image_mem_nhds hp
          (inter_mem ((S.patch_open a).mem_nhds hp) hd),_,(S.attach_chart a).image_mem_nhds hq
          (inter_mem ((S.patch_open a).mem_nhds hq) he),?_⟩
        apply Set.disjoint_image_image
        intro u hu v hv h
        have huv := S.attach_inj a hu.1 hv.1 h
        exact Set.disjoint_left.mp ha (huv ▸ hu.2) hv.2
      exact Filter.disjoint_iff.mpr ⟨_,(S.attach_chart a).open_target.mem_nhds
        (S.disk_target a p),_,(S.attach_chart b).open_target.mem_nhds (S.disk_target b q),
        S.chart_apart hab⟩

section Core
omit [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

/-- 薄带以外的闭核。 -/
def core : Set M := (⋃ i : ↥A, (S.band i).zone (S.width / 2))ᶜ

lemma core_safe : S.core ⊆ Seam.space A := by
  intro y hy hh
  obtain ⟨c,hc⟩ := mem_iUnion.mp hh
  obtain ⟨h,hx⟩ := mem_iUnion.mp hc
  exact hy (mem_iUnion.mpr ⟨⟨c,h⟩,(S.band ⟨c,h⟩).zone_covers (half_pos S.pos) hx⟩)

lemma core_closed : IsClosed S.core :=
  (isOpen_iUnion fun i => (S.band i).zone_open
    ((half_lt_self S.pos).trans (S.small i)).le).isClosed_compl

def margin (a : S.Side) : Set Point := {p | S.height a (rad p) ≤ S.width/2}

lemma margin_patch (a : S.Side) : S.margin a ⊆ S.patch a :=
  fun _ hp => lt_of_le_of_lt hp (half_lt_self S.pos)

end Core

lemma margin_disc (a : S.Side) : Disc ⊆ S.margin a := by
  intro p hp
  have he := (S.height_mono a).monotone (show rad p ≤ 1 from hp)
  rw [S.height_one] at he
  exact he.trans (half_pos S.pos).le

lemma margin_compact (a : S.Side) : IsCompact (S.margin a) := by
  let r := S.width / 2 / S.radius a + 1
  apply (isCompact_closedBall (0:Point) r).of_isClosed_subset
  · exact isClosed_le (continuous_const.mul (rad_cont.sub continuous_const)) continuous_const
  intro p hp
  have hr : rad p ≤ r := by
    change S.radius a * (rad p - 1) ≤ S.width/2 at hp
    exact (sub_le_iff_le_add).mp ((le_div_iff₀ (S.radius_pos _)).mpr (by rwa [mul_comm]))
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_trans _ hr
  have he := rad_sq p
  unfold Polar.sq at he
  apply max_le
  · nlinarith [rad_nonneg p,sq_abs p.1,sq_nonneg p.2]
  nlinarith [rad_nonneg p,sq_abs p.2,sq_nonneg p.1]

lemma near_cap {i : ↥A} {x : ↥(Seam.space A)}
    (hx : x.val ∈ (S.band i).zone (S.width/2)) :
    ∃ a, (Capped.base x : S.Capped) ∈ S.attach a '' S.margin a := by
  obtain ⟨⟨s,r⟩,hr,he⟩ := hx
  have hi : (S.band i).U (s,r) ∈ Seam.space A := he.symm ▸ x.property
  have h₀ := S.away hi
  obtain ⟨a,_,t,ht⟩ := S.rim_onto s r h₀
  let ρ := 1 + |r| / S.radius a
  have hp : 0 < ρ := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (abs_nonneg _) (S.radius_pos _).le)
  have hv : S.height a ρ = |r| := by
    unfold height ρ
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (S.radius_pos a).ne']
  have hf : S.height a (rad (Polar.pol ρ t)) = |r| := by rw [rad_pol hp.le,hv]
  have h₁ : |r| < S.width/2 := hr
  have h₂ : Polar.pol ρ t ∈ S.shell a :=
    ⟨hf.symm ▸ abs_pos.mpr h₀,hf.trans_lt (h₁.trans (half_lt_self S.pos))⟩
  refine ⟨a,Polar.pol ρ t,hf.trans_le h₁.le,?_⟩
  rw [S.attach_base _ _ h₂]
  apply congrArg Capped.base
  apply Subtype.ext
  change S.ann a (Polar.pol ρ t) = x.val
  rw [S.ann_pol _ _ hp,hv,ht,he]

instance cappedCompact [CompactSpace M] : CompactSpace S.Capped := by
  let D := (Subtype.val : ↥(Seam.space A) → M) ⁻¹' S.core
  have hD : IsCompact D := by
    rw [(Seam.space_open A).isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff]
    have he : Subtype.val '' D = S.core := by
      ext x
      exact ⟨fun ⟨y,hy,he⟩ => he ▸ (show y.val ∈ S.core from hy),
        fun hx => ⟨⟨x,S.core_safe hx⟩,hx,rfl⟩⟩
    rw [he]
    exact S.core_closed.isCompact
  have h : IsCompact (Capped.base '' D ∪ ⋃ a, S.attach a '' S.margin a) := by
    apply (hD.image S.base_cont).union
    exact isCompact_iUnion fun a =>
      (S.margin_compact a).image_of_continuousOn ((S.attach_cont a).mono (S.margin_patch _))
  apply isCompact_univ_iff.mp
  apply h.of_isClosed_subset isClosed_univ
  intro y _
  cases y with
  | disk a p =>
    exact Or.inr (mem_iUnion.mpr ⟨a,p.val,S.margin_disc a p.property,
      S.attach_disk a p.val p.property⟩)
  | base x =>
    by_cases hx : x.val ∈ S.core
    · exact Or.inl ⟨x,hx,rfl⟩
    have hi := Set.notMem_compl_iff.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact Or.inr (mem_iUnion.mpr (S.near_cap hi))

lemma patch_path (a : S.Side) : IsPathConnected (S.patch a) := by
  have hs : StarConvex ℝ 0 (S.patch a) := by
    intro p hp t u ht hu he
    rw [smul_zero,zero_add]
    have hr : rad (u • p) = u * rad p := by
      apply (sq_eq_sq₀ (rad_nonneg _) (mul_nonneg hu (rad_nonneg _))).mp
      rw [rad_sq,mul_pow,rad_sq]
      simp [Polar.sq,mul_pow,mul_add]
    have hle : rad (u • p) ≤ rad p :=
      hr.trans_le (mul_le_of_le_one_left (rad_nonneg _) (by linarith))
    exact ((S.height_mono a).monotone hle).trans_lt hp
  exact hs.isPathConnected (S.patch_mem a (by simp [rad]))

lemma shell_nonempty (a : S.Side) : (S.shell a).Nonempty := by
  let ρ := 1 + S.width / 2 / S.radius a
  have hp : 0 < ρ := add_pos zero_lt_one (div_pos (half_pos S.pos) (S.radius_pos _))
  have hv : S.height a ρ = S.width / 2 := by
    unfold height ρ
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (S.radius_pos a).ne']
  refine ⟨Polar.pol ρ 0,?_⟩
  change S.height a (rad (Polar.pol ρ 0)) ∈ Ioo 0 S.width
  rw [rad_pol hp.le,hv]
  exact ⟨half_pos S.pos,half_lt_self S.pos⟩

lemma joined_base (y : S.Capped) : ∃ x : ↥(Seam.space A), Joined y (Capped.base x) := by
  cases y with
  | base x => exact ⟨x,Joined.refl _⟩
  | disk a p =>
    obtain ⟨q,hq⟩ := S.shell_nonempty a
    have hj := ((S.patch_path a).joinedIn _ (S.patch_mem a p.property)
      _ (show q ∈ S.patch a from hq.2)).map (S.attach_cont a)
    rw [S.attach_disk _ _ p.property,S.attach_base _ _ hq] at hj
    exact ⟨_,hj.joined⟩

theorem capped_path (h : IsPathConnected (Seam.space A)) : PathConnectedSpace S.Capped := by
  have hp := isPathConnected_iff_pathConnectedSpace.mp h
  refine ⟨⟨Capped.base (Classical.choice hp.nonempty)⟩,?_⟩
  intro x y
  obtain ⟨p,hp'⟩ := S.joined_base x
  obtain ⟨q,hq'⟩ := S.joined_base y
  exact hp'.trans (((hp.joined p q).map S.base_cont).trans hq'.symm)

end System
end BKP.Tube
