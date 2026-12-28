module

public import BKP.SeamOrthogonal

/-!
# 切开与封帽的秩公式

用交数的限制核对欧拉示性数计算。先在原曲面内看能用开补集中的闭路代表的类。
这个子空间里，与整个子空间正交的类恰好由自交为零的缝生成。
开补集的同调映到封帽面上时，正好再除去这些类。
-/

@[expose] public noncomputable section
namespace BKP.Seam
open Set Function unitInterval Singular Module Rounding Manifold Bundle
open scoped Topology ContDiff Bundle Classical
variable {M Y : Type*} [MetricSpace M] [ChartedSpace Plane M] [MetricSpace Y]
  {A : Finset (Loop M)} {B : Form M} {D : Form Y} {j : C(↥(space A),Y)}

/-- 在实际的模二交形式上，是否能向单侧闭合推离由自交数检测。
本文件只按自交数分组，以便单独检查与管带坐标的对应。 -/
def even (A : Finset (Loop M)) (B : Form M) :=
  A.filter (fun c => B (cls c) (cls c) = 0)

def odd (A : Finset (Loop M)) (B : Form M) :=
  A.filter (fun c => B (cls c) (cls c) ≠ 0)

theorem counts (A : Finset (Loop M)) (B : Form M) :
    (even A B).card + (odd A B).card = A.card :=
  Finset.card_filter_add_card_filter_not _

structure Tested (A : Finset (Loop M)) (B : Form M) : Prop where
  nd : B.Nondegenerate
  sym : B.IsSymm
  separate : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → B (cls c) (cls d) = 0

theorem Admissible.sub {A' : Finset (Loop M)} (h : Admissible A) (hs : A' ⊆ A) :
    Admissible A' :=
  ⟨fun c hc => h.short c (hs hc),fun _ hx _ hy hn => h.apart (hs hx) (hs hy) hn,
    h.independent.mono (Finset.coe_subset.mpr hs)⟩

theorem odd_eq_one {c : Loop M} (hc : c ∈ odd A B) : B (cls c) (cls c) = 1 :=
  (show ∀ x : F₂, x ≠ 0 → x = 1 by decide) _ (Finset.mem_filter.mp hc).2

theorem Tested.radical (t : Tested A B) :
    span A ⊓ B.orthogonal (span A) = span (even A B) := by
  apply le_antisymm
  · intro z hz
    have hs : z ∈ Submodule.span F₂ (range (fun c : ↥A => cls c.val)) := by
      have hz' : z ∈ span A := hz.1
      unfold span at hz'
      rw [Set.image_eq_range] at hz'
      exact hz'
    obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hs
    rw [← hr]
    apply Submodule.sum_mem
    intro c _
    by_cases he : B (cls c.val) (cls c.val) = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨c.val,Finset.mem_filter.mpr ⟨c.property,he⟩,rfl⟩)
    have ho : B (cls c.val) z = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp hz.2 _ (Submodule.subset_span
        ⟨c.val,c.property,rfl⟩)
    have hd : B (cls c.val) (cls c.val) = 1 :=
      odd_eq_one (A := A) (Finset.mem_filter.mpr ⟨c.property,he⟩)
    rw [← hr,map_sum,Finset.sum_eq_single_of_mem c (Finset.mem_univ c)] at ho
    · rw [map_smul,hd,smul_eq_mul,mul_one] at ho
      rw [ho,zero_smul]
      exact Submodule.zero_mem _
    intro d _ hne
    rw [map_smul,t.separate _ c.property _ d.property (fun h => hne (Subtype.ext h.symm)),
      smul_zero]
  apply Submodule.span_le.mpr
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨ha,hz⟩ := Finset.mem_filter.mp hc
  refine ⟨Submodule.subset_span ⟨c,ha,rfl⟩,?_⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  have hk : span A ≤ LinearMap.ker (B.flip (cls c)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,hd,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_cases h : d = c
    · subst d
      exact hz
    exact t.separate _ hd _ ha h
  exact fun _ hy => LinearMap.mem_ker.mp (hk hy)

/-- 两个同态中，前者为零即推出后者为零时，后者从前者的像因子化。 -/
theorem factor_image {U V W : Type*} [AddCommGroup U] [Module F₂ U]
    [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
    (i : U →ₗ[F₂] V) (p : U →ₗ[F₂] W) (hp : Surjective p)
    (h : LinearMap.ker i ≤ LinearMap.ker p) :
    ∃ d : LinearMap.range i →ₗ[F₂] W, Surjective d ∧ ∀ u, d (i.rangeRestrict u) = p u := by
  have hk : LinearMap.ker i.rangeRestrict ≤ LinearMap.ker p := by
    rwa [LinearMap.ker_rangeRestrict]
  let d := i.rangeRestrict.liftOfSurjective i.surjective_rangeRestrict ⟨p,hk⟩
  have he (u) : d (i.rangeRestrict u) = p u := by
    exact LinearMap.equivOfSurjective_apply (f := i.rangeRestrict) i.surjective_rangeRestrict hk
  refine ⟨d,?_,he⟩
  intro y
  obtain ⟨u,rfl⟩ := hp y
  exact ⟨i.rangeRestrict u,he u⟩

/-- 无需假设开补集有有限秩，先在它的有限维同调像上下降。 -/
theorem Common.descend (H : Common A j B D) (ho : Surjective (induced F₂ j)) :
    ∃ d : interiorImage A →ₗ[F₂] H1 F₂ Y, Surjective d ∧
      ∀ u, d ((induced F₂ (into (space A))).rangeRestrict u) = induced F₂ j u := by
  refine factor_image _ _ ho ?_
  intro u hu
  apply LinearMap.mem_ker.mpr
  apply H.kill ho
  rw [LinearMap.mem_ker.mp hu]
  exact Submodule.zero_mem _

theorem Common.ker_image (H : Common A j B D) (ho : Surjective (induced F₂ j))
    (t : Tested A B) (d : interiorImage A →ₗ[F₂] H1 F₂ Y)
    (he : ∀ u, d ((induced F₂ (into (space A))).rangeRestrict u) = induced F₂ j u) :
    Submodule.map (interiorImage A).subtype (LinearMap.ker d) =
      interiorImage A ⊓ B.orthogonal (interiorImage A) := by
  let i := induced F₂ (into (space A))
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v.property,?_⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    obtain ⟨u,rfl⟩ := i.surjective_rangeRestrict v
    have hz : induced F₂ j u = 0 := (he u).symm.trans (LinearMap.mem_ker.mp hv)
    rintro _ ⟨w,rfl⟩
    change B (i w) (i u) = 0
    rw [H.agrees,hz,map_zero]
  rintro ⟨⟨u,rfl⟩,hx⟩
  refine ⟨i.rangeRestrict u,LinearMap.mem_ker.mpr ?_,rfl⟩
  have hz (w) : B (i w) (i u) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ ⟨w,rfl⟩
  rw [he]
  have hm : induced F₂ j u ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := ho z
    rw [← H.agrees,t.sym.eq,hz]
    rfl
  rw [H.nondeg.ker_eq_bot] at hm
  exact hm

local notation "J" => 𝓘(ℝ, Plane)
variable [CompactSpace M] [Nonempty M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]

/-- 封帽后的秩 q，满足 q + l + 2k = b。只把共同内点的映射和交数作为输入，
未在假设中预给出任何同调秩的关系。 -/
theorem Common.rank (H : Common A j B D) (ho : Surjective (induced F₂ j))
    (ha : Admissible A) (t : Tested A B) :
    modTwoRank Y + (odd A B).card + 2 * (even A B).card = modTwoRank M := by
  let _ : Module.Finite F₂ (H1 F₂ M) := surface_H1_finite F₂
  obtain ⟨d,hd,he⟩ := H.descend ho
  have hk := H.ker_image ho t d he
  have ho' := ha.orthogonal t.nd (show Avoids A B from H.away)
  have ht : B.orthogonal (interiorImage A) = span A := by
    rw [ho',LinearMap.BilinForm.orthogonal_orthogonal t.nd t.sym.isRefl]
  have heq : interiorImage A ⊓ B.orthogonal (interiorImage A) = span (even A B) := by
    rw [ht,ho',inf_comm,t.radical]
  have hv : finrank F₂ (LinearMap.ker d) = (even A B).card := by
    rw [← Submodule.finrank_map_subtype_eq (interiorImage A),hk,heq]
    exact (ha.sub (Finset.filter_subset _ A)).dim
  have hc := counts A B
  have hl := ha.full t.nd (show Avoids A B from H.away)
  have h := LinearMap.finrank_range_add_finrank_ker (K := F₂) (V := ↥(interiorImage A)) (V₂ := H1 F₂ Y) d
  rw [LinearMap.range_eq_top.mpr hd,finrank_top,hv] at h
  change modTwoRank Y + (even A B).card = finrank F₂ (interiorImage A) at h
  omega

end BKP.Seam
