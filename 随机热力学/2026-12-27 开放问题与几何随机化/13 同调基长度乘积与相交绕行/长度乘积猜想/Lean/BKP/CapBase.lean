module

public import BKP.TubeCapped

/-!
# 封帽面上保留的底面与赤道

底面是开帽的补集，包括所有赤道。project 表示从底面粘回原曲面的映射。
在帽内部暂时延拓为同一个坐标公式，这些值不用于穿孔投影。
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

def hat (a : S.Side) : Set S.Capped := S.attach a '' {p | rad p < 1}

def bottom : Set S.Capped := (⋃ a, S.hat a)ᶜ

def project : S.Capped → M
  | .base x => x.val
  | .disk a p => S.ann a p.val

def put : C(↥(Seam.space A),S.Capped) := ⟨Capped.base,S.base_cont⟩

theorem put_open : IsOpenEmbedding S.put := S.base_open

theorem hat_open (a : S.Side) : IsOpen (S.hat a) :=
  S.attach_image_open a (isOpen_lt rad_cont continuous_const)
    (fun _ hp => S.patch_mem _ (le_of_lt hp))

theorem bottom_closed : IsClosed S.bottom :=
  (isOpen_iUnion S.hat_open).isClosed_compl

@[simp] theorem project_put (x : ↥(Seam.space A)) : S.project (S.put x) = x.val := rfl

theorem project_attach (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.project (S.attach a p) = S.ann a p := by
  rcases S.cases_patch a hp with h|h
  · rw [S.attach_disk a p h]; rfl
  rw [S.attach_base a p h]; rfl

theorem put_bottom (x : ↥(Seam.space A)) : S.put x ∈ S.bottom := by
  rintro hy
  obtain ⟨a,p,hp,he⟩ := mem_iUnion.mp hy
  rw [S.attach_disk a p (le_of_lt hp)] at he
  cases he

theorem disk_bottom (a : S.Side) (p : ↥Disc) :
    Capped.disk a p ∈ S.bottom ↔ rad p.val = 1 := by
  constructor
  · intro hm
    exact le_antisymm p.property (le_of_not_gt fun hp =>
      hm (mem_iUnion.mpr ⟨a,p.val,hp,S.attach_disk a p.val p.property⟩))
  intro hr hm
  obtain ⟨b,q,hq,he⟩ := mem_iUnion.mp hm
  rw [S.attach_disk b q (le_of_lt hq)] at he
  cases he
  exact (ne_of_lt hq) hr

theorem bottom_at (a : S.Side) {p : Point} (hp : p ∈ S.patch a) :
    S.attach a p ∈ S.bottom ↔ 1 ≤ rad p := by
  rcases S.cases_patch a hp with h|h
  · rw [S.attach_disk a p h,S.disk_bottom]
    exact ⟨fun he => he.ge,fun h' => le_antisymm h h'⟩
  rw [S.attach_base a p h]
  exact iff_of_true (S.put_bottom _) ((S.height_pos a).mp h.1).le

end BKP.Tube.System
