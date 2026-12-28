module

public import BKP.IntersectionCoefficients
public import BKP.TreeRelative

/-!
# 一维奇异同调的整数换系数核

对任意拓扑空间和任意模数，先将边界三角链举成整数链，再逐边整除。
除法后仍为循环，因端点的整数自由模无挠。
-/

@[expose] public noncomputable section

namespace BKP.Singular

open Set Filter unitInterval
open scoped Topology


variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R]

theorem castEdges_apply (u : Edges ℤ X) (p : C(I,X)) : castEdges R u p = (u p : R) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,add_apply,Int.cast_add,ha,hb]
  | single q r =>
    rw [← Finsupp.smul_single_one]
    change castEdges R (r • generator ℤ q) p = ((r • generator ℤ q) p : R)
    rw [map_zsmul,cast_generator,smul_apply,smul_apply]
    by_cases h : p = q <;> simp [generator,h,zsmul_eq_mul]

variable (n : ℕ)

theorem lift_faces {v : Edges (ZMod n) X} (h : v ∈ boundaries (ZMod n) X) :
    ∃ w ∈ boundaries ℤ X, castEdges (ZMod n) w = v := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f,rfl⟩ := ha
    exact ⟨face ℤ f,Submodule.subset_span (Set.mem_range_self f),cast_face _ f⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    exact ⟨u+v,Submodule.add_mem _ hu hv,map_add _ _ _⟩
  | smul r a _ ha =>
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
    refine ⟨b • u,Submodule.smul_mem _ b hu,?_⟩
    rw [map_zsmul,Int.cast_smul_eq_zsmul]

theorem divide_edges {u : Edges ℤ X} (h : castEdges (ZMod n) u = 0) :
    ∃ v : Edges ℤ X, (n:ℤ) • v = u := by
  refine ⟨Finsupp.mapRange (fun z : ℤ => z / n) (Int.zero_ediv _) u,?_⟩
  ext p
  rw [smul_apply,Finsupp.mapRange_apply,smul_eq_mul]
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← castEdges_apply,h]
  rfl


/-- 核恰好是整同调的 n 倍。n = 0 时仍然成立。 -/
theorem fromInt_zero_iff (z : H1 ℤ X) :
    fromInt (ZMod n) z = 0 ↔ ∃ w : H1 ℤ X, (n:ℤ) • w = z := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp z.property
    have hq : castChains (ZMod n) z.val = 0 := congrArg Subtype.val h
    rw [← he,cast_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨v,hv,hv'⟩ := lift_faces n hq
    obtain ⟨w,hw⟩ := divide_edges n (u := u-v) (by rw [map_sub,hv',sub_self])
    have heq : (n:ℤ) • (boundaries ℤ X).mkQ w = z.val := by
      rw [← map_smul,hw,map_sub,he,
        show (boundaries ℤ X).mkQ v = 0 from Submodule.Quotient.mk_eq_zero _ |>.mpr hv,sub_zero]
    by_cases hn : (n:ℤ) = 0
    · refine ⟨0,Subtype.ext ?_⟩
      rw [hn,zero_smul] at heq
      rw [smul_zero]
      exact heq
    have hb : (n:ℤ) • boundary ℤ X w = 0 := by
      rw [← map_smul,hw,map_sub,LinearMap.mem_ker.mp hu,
        LinearMap.mem_ker.mp (cycles_contain_boundaries ℤ X hv),sub_zero]
    have hbw : w ∈ LinearMap.ker (boundary ℤ X) :=
      LinearMap.mem_ker.mpr ((smul_eq_zero.mp hb).resolve_left hn)
    exact ⟨⟨_,Submodule.mem_map.mpr ⟨w,hbw,rfl⟩⟩,Subtype.ext heq⟩
  · rintro ⟨w,rfl⟩
    rw [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod n),Int.cast_natCast,ZMod.natCast_self,zero_smul]


open Tree.Paired

/-- 基点逐道路分支选取，不需连通性或局部道路连通性。 -/
theorem all_loops (u : H1 R X) : u ∈ safeLoops univ R := by
  rw [← kernel_eq_safeLoops,LinearMap.mem_ker]
  change (away R univ).mkQ u.val = 0
  obtain ⟨v,hv⟩ := (boundaries R X).mkQ_surjective u.val
  rw [← hv]
  clear hv
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,add_zero]
  | single p r =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
    change r • trace R univ q = 0
    rw [trace_zero R univ q (subset_univ _),smul_zero]

theorem fromInt_surjective (X : Type*) [TopologicalSpace X] :
    Function.Surjective (fromInt (X := X) (ZMod n)) := by
  intro u
  have h := all_loops u
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,p,_,rfl⟩ := ha
    exact ⟨loopClass ℤ p,fromInt_loop _ p⟩
  | zero => exact ⟨0,map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨w,rfl⟩ := hb
    exact ⟨v+w,map_add _ _ _⟩
  | smul r a _ ha =>
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
    exact ⟨b • v,by rw [map_zsmul,Int.cast_smul_eq_zsmul]⟩


end BKP.Singular
