module
public import BKP.TubeWidth

/-!
# 有限条缝的互不相交管带

以共同管宽切开所有缝，允许空缝系。管内每一点都属于唯一一条
缝的带，中心轴之外的点属于切开曲面的内部。
-/

@[expose] public noncomputable section
open scoped Topology ContDiff RealInnerProductSpace Bundle
open Set Filter unitInterval BKP.Rounding BKP.Endpoint BKP.Diagonal Manifold Bundle
namespace BKP.Tube
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local notation "J₀" => 𝓘(ℝ, Plane)
local notation "J₁" => 𝓘(ℝ, ℝ)
local notation "J₂" => 𝓘(ℝ, ℝ × ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {s : ℝ} {x : M} {c : Seam.Loop M} {A : Finset (Seam.Loop M)}

lemma DiffeoAt.image_mem {U : Strip → M} {z : Strip} (h : DiffeoAt U z)
    {D : Set Strip} (hd : D ∈ 𝓝 z) : U '' D ∈ 𝓝 (U z) := by
  obtain ⟨_,e,hz,he,_⟩ := h
  rw [he.self_of_nhds]
  have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa only [e.left_inv hz] using (e.continuousAt_symm (e.map_source hz)).tendsto
  filter_upwards [ht.eventually hd,ht.eventually he,e.open_target.mem_nhds (e.map_source hz)]
    with y hy h' hy'
  exact ⟨e.symm y,hy,h'.trans (e.right_inv hy')⟩

def Band.zone (B : Band c) (d : ℝ) : Set M :=
  B.U '' {z : Strip | |z.2| < d}

lemma Band.zone_open (B : Band c) {d : ℝ} (hd : d ≤ B.width) : IsOpen (B.zone d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  apply (B.diffeo z (lt_of_lt_of_le hz hd)).image_mem
  exact (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hz

lemma Band.zone_covers (B : Band c) {d : ℝ} (hd : 0 < d) : Seam.carrier c ⊆ B.zone d := by
  rintro _ ⟨t,rfl⟩
  exact ⟨(t,0),show |(0:ℝ)| < d by simpa,B.zero t⟩

lemma Band.zone_small (B : Band c) {d : ℝ} (hd : d ≤ B.width) :
    B.zone d ⊆ Metric.thickening d (Seam.carrier c) := by
  rintro _ ⟨z,hz,rfl⟩
  refine Metric.mem_thickening_iff.mpr ⟨run c.path z.1,run_mem c.path _,?_⟩
  rw [dist_comm]
  exact (B.distance z.1 z.2 (lt_of_lt_of_le hz hd)).trans_lt hz

/-- 全部缝的管带可同时取同一正宽度。在展开坐标中保留整数平移律。 -/
structure System (A : Finset (Seam.Loop M)) where
  band : ∀ i : ↥A, Band i.val
  law : ∀ i, Twisted (band i).U (band i).sign
  width : ℝ
  pos : 0 < width
  small : ∀ i, width < (band i).width
  apart : ∀ i j, i ≠ j → Disjoint ((band i).zone width) ((band j).zone width)

namespace System
variable (S : System A)

def zone (i : ↥A) := (S.band i).zone S.width

lemma opened (i : ↥A) : IsOpen (S.zone i) :=
  (S.band i).zone_open (S.small i).le

lemma center (i : ↥A) : Seam.carrier i.val ⊆ S.zone i :=
  (S.band i).zone_covers S.pos

lemma unique {i j : ↥A} (hi : x ∈ S.zone i) (hj : x ∈ S.zone j) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (S.apart i j hn) hi hj

lemma inside {i : ↥A} {r : ℝ} (hr : |r| < S.width) (h₀ : r ≠ 0) :
    (S.band i).U (s,r) ∈ Seam.space A := by
  intro h
  obtain ⟨c,h⟩ := mem_iUnion.mp h
  obtain ⟨hc,hx⟩ := mem_iUnion.mp h
  let j : ↥A := ⟨c,hc⟩
  have he : i = j := S.unique ⟨(s,r),hr,rfl⟩ (S.center j hx)
  subst i
  exact (S.band j).avoid s r h₀ (hr.trans (S.small j)) hx

lemma away {i : ↥A} {r : ℝ}
    (h : (S.band i).U (s,r) ∈ Seam.space A) : r ≠ 0 := by
  rintro rfl
  apply h
  rw [(S.band i).center]
  exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨i.property,run_mem _ _⟩⟩

def Framed [RiemannianBundle (fun x : M => TangentSpace J₀ x)] : Prop :=
  ∀ i, Orthogonal (S.band i)

end System

lemma choose_width (h : Seam.Admissible A) (B : ∀ i : ↥A, Band i.val) :
    ∃ d > 0, (∀ i, d < (B i).width) ∧
      ∀ i j, i ≠ j → Disjoint ((B i).zone d) ((B j).zone d) := by
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, d < (B i).width := by
    apply eventually_all.mpr
    intro i
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (B i).pos)
  have hv : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j : ↥A, i ≠ j →
      Disjoint (Metric.thickening d (Seam.carrier i.val))
        (Metric.thickening d (Seam.carrier j.val)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ hn => False.elim (hn he))
    have hd := h.apart i.property j.property (fun eq => he (Subtype.ext eq))
    obtain ⟨r,hr,hm⟩ := hd.exists_thickenings (isCompact_range i.val.path.continuous)
      (isCompact_range j.val.path.continuous).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hd'
    exact fun _ => hm.mono (Metric.thickening_mono hd'.le _) (Metric.thickening_mono hd'.le _)
  obtain ⟨d,hd,hd',ha⟩ :=
    ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and (hu.and hv)).exists
  exact ⟨d,hd,hd',fun i j hn => (ha i j hn).mono ((B i).zone_small (hd' i).le)
    ((B j).zone_small (hd' j).le)⟩

variable [IsManifold J₀ ∞ M] [RiemannianBundle (fun x : M => TangentSpace J₀ x)]
  [IsRiemannianManifold J₀ M]
  [IsContMDiffRiemannianBundle J₀ ∞ Plane (fun x : M => TangentSpace J₀ x)]

theorem system_exists (h : Seam.Admissible A) : ∃ S : System A, S.Framed := by
  choose B h₁ h₂ h₃ using (fun i : ↥A => normal_band i.val)
  obtain ⟨d,hd,hs,ha⟩ := choose_width h B
  exact ⟨⟨B,h₂,d,hd,hs,ha⟩,h₁⟩

end BKP.Tube
