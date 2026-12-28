module

public import BKP.ExampleTorusWinding
public import Mathlib.Topology.Homotopy.Lifting

/-!
# 方形环面的整同调与模二同调

在原点闭合的两条实值提升都可以缩到常值。由此先排除两个绕数之外还会
出现其他的整数同调方向，再逐项约化系数。此处计算秩不使用长度乘积定理。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Singular BKP.Intersection
open scoped Topology Classical

namespace BKP.ExampleTorus

/-- 绕数为零时，把圆坐标提升成首尾同为零的实函数。 -/
theorem closed_lift (f : C(T,Circle)) (hf : f 0 = 0) (p : Path (0:T) 0)
    (hz : (winding ℤ f).functional (loopClass ℤ p) = 0) :
    ∃ u : C(I,ℝ), u 0 = 0 ∧ u 1 = 0 ∧ ∀ t, f (p t) = wrap (u t) := by
  have hc : IsCoveringMap wrap := AddCircle.isCoveringMap_coe (1:ℝ)
  have h₀ : (f.comp p.toContinuousMap) 0 = wrap 0 := by
    change f (p 0) = wrap 0
    rw [p.source,hf]
    simp [wrap]
  obtain ⟨u,hu,hbase⟩ := hc.exists_path_lifts (f.comp p.toContinuousMap) 0 h₀
  have he (t : I) : f (p t) = wrap (u t) := (congrFun hu t).symm
  refine ⟨u,hbase,?_,he⟩
  rw [winding_eval ℤ f p u u.continuous he,Int.cast_id] at hz
  have hd := congrArg (fun n : ℤ ↦ (n:ℝ)) (sub_eq_zero.mp hz)
  change (turns (u 1) : ℝ) = (turns (u 0) : ℝ) at hd
  rw [turns_eq,turns_eq,← he,← he,p.source,p.target,hbase] at hd
  linarith

def pair : Circle → Circle → T := fun x y ↦ (x,y)

theorem pair_continuous {X : Type*} [TopologicalSpace X] {u v : X → Circle}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun z ↦ pair (u z) (v z)) :=
  hu.prodMk hv

/-- 将两条提升同时收缩。在整个同伦中起点与终点都投到环面原点。 -/
theorem zero_of_winds (p : Path (0:T) 0) (hz : winds ℤ (loopClass ℤ p) = 0) :
    loopClass ℤ p = 0 := by
  obtain ⟨u,hu,h₁,he⟩ := closed_lift fst rfl p (congrArg Prod.fst hz)
  obtain ⟨v,hv,h₂,he'⟩ := closed_lift snd rfl p (congrArg Prod.snd hz)
  let H : C(I × I,T) :=
    ⟨fun z ↦ pair (wrap ((1 - (z.1:ℝ)) * u z.2)) (wrap ((1 - (z.1:ℝ)) * v z.2)),
      pair_continuous (wrap_local.continuous.comp (by fun_prop))
        (wrap_local.continuous.comp (by fun_prop))⟩
  have h : loopClass ℤ p = loopClass ℤ (Path.refl (0:T)) := by
    apply free_homotopy ℤ H
    · intro t
      change pair (wrap ((1-(0:ℝ)) * u t)) (wrap ((1-(0:ℝ)) * v t)) = _
      rw [sub_zero,one_mul,one_mul,← he,← he']
      rfl
    · intro t
      change pair (wrap ((1-(1:ℝ)) * u t)) (wrap ((1-(1:ℝ)) * v t)) = 0
      simp [wrap]
      rfl
    · intro t
      change pair (wrap ((1-(t:ℝ)) * u 0)) (wrap ((1-(t:ℝ)) * v 0)) =
        pair (wrap ((1-(t:ℝ)) * u 1)) (wrap ((1-(t:ℝ)) * v 1))
      rw [hu,hv,h₁,h₂]
  exact h.trans (Subtype.ext (constant_edge ℤ (0:T)))

theorem integer_injective : Injective (winds ℤ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨p,_,rfl⟩ := loop_of_class_int riemannian_intrinsic (local_null_ball ℤ) (0:T) z
  exact zero_of_winds p hz

theorem integer_expression (z : H1 ℤ T) :
    z = (winds ℤ z).1 • loopClass ℤ horizontal + (winds ℤ z).2 • loopClass ℤ vertical := by
  apply integer_injective
  rw [map_add,map_smul,map_smul,winds_horizontal,winds_vertical]
  ext <;> simp

variable (R : Type*) [CommRing R]

theorem expression (z : H1 R T) :
    ∃ a b : R, z = a • loopClass R horizontal + b • loopClass R vertical := by
  have h := all_loops z
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,p,_,rfl⟩ := hz
    let w := winds ℤ (loopClass ℤ p)
    refine ⟨w.1,w.2,?_⟩
    have he := congrArg (fromInt R) (integer_expression (loopClass ℤ p))
    rw [Int.cast_smul_eq_zsmul R w.1 (loopClass R horizontal),
      Int.cast_smul_eq_zsmul R w.2 (loopClass R vertical)]
    simpa only [map_add,map_zsmul,fromInt_loop] using he
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by simp only [add_smul]; abel⟩
  | smul r z _ hz =>
    obtain ⟨a,b,rfl⟩ := hz
    exact ⟨r*a,r*b,by rw [smul_add,mul_smul,mul_smul]⟩

/-- 任意交换系数下，两条明确写出的坐标闭路给出基。 -/
def basis : Module.Basis (Fin 2) R (H1 R T) := by
  let v := ![loopClass R horizontal,loopClass R vertical]
  apply Module.Basis.mk (v := v)
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    have he := congrArg (winds R) ha
    change winds R (a 0 • loopClass R horizontal + a 1 • loopClass R vertical) = winds R 0 at he
    rw [map_add,map_smul,map_smul,winds_horizontal,winds_vertical,map_zero] at he
    fin_cases i
    · simpa using congrArg Prod.fst he
    · simpa using congrArg Prod.snd he
  · intro z _
    obtain ⟨a,b,rfl⟩ := expression R z
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (mem_range_self (f := v) 0)))
      (Submodule.smul_mem _ b (Submodule.subset_span (mem_range_self (f := v) 1)))

theorem basis_zero : basis R 0 = loopClass R horizontal := by
  rw [basis,Module.Basis.mk_apply]; rfl

theorem basis_one : basis R 1 = loopClass R vertical := by
  rw [basis,Module.Basis.mk_apply]; rfl

theorem rank_eq_two : modTwoRank T = 2 := by
  rw [modTwoRank,Module.finrank_eq_card_basis (basis F₂),Fintype.card_fin]

theorem rank_integer : Module.finrank ℤ (H1 ℤ T) = 2 := by
  rw [Module.finrank_eq_card_basis (basis ℤ),Fintype.card_fin]

end BKP.ExampleTorus
