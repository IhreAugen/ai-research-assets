import BKP.Statement
import BKP.ExampleTorusRank
import BKP.ExampleTorusArea

/-!
# 不带任何曲面假设的实例核对

采用商空间 ℝ²/ℤ² 的平坦度量。独立检查维数和面积，然后将两个统一陈述
实际应用于该空间。无需任何“给定曲面满足……”的前提。
-/

open BKP BKP.ExampleTorus BKP.Simplex.MathlibHomology
open BKP.CanonicalSurface
open scoped ContDiff

example : betti T = 2 ∧ Orientable T ∧ surfaceArea T = 1 ∧
    Module.finrank ℤ (H ℤ T) = 2 := by
  refine ⟨(betti_eq T).trans rank_eq_two,oriented,area_one,?_⟩
  exact (Simplex.mathlibEquiv ℤ T).finrank_eq.symm.trans rank_integer

example :
    ∃ (x : Fin 2 → T) (p : ∀ i, Path (x i) (x i)),
      (∃ B : Module.Basis (Fin 2) (ZMod 2) (H (ZMod 2) T),
        ∀ i, B i = Simplex.MathlibHomology.loop (ZMod 2) (p i)) ∧
      (∃ B : Module.Basis (Fin 2) ℤ (H ℤ T),
        ∀ i, B i = Simplex.MathlibHomology.loop ℤ (p i)) ∧
      (∏ i, (p i).length.toReal) ≤ (185 * Real.log 2)^2 * (1/2) := by
  obtain ⟨A,x,p,⟨_,⟨n,C,s,_,hs⟩,hf⟩,_,hF,hZ,_,hl⟩ :=
    Statement.product T ((betti_eq T).trans rank_eq_two) (by decide)
  refine ⟨x,p,hF,hZ oriented,?_⟩
  have he : A = 1 := (hf n C s hs).2.trans (hs.area.trans area_one)
  have h := hl (by decide)
  simp only [← length_check,he] at h
  norm_num at h ⊢
  exact h

example : ∃ (V : Intersection.SignedVolume T) (c d : ClosedGeodesic T) (x : T),
    Pair.Simple c ∧ Pair.Simple d ∧ Set.range c.path ∩ Set.range d.path = {x} ∧
    intersection V (Simplex.MathlibHomology.loop ℤ c.path)
      (Simplex.MathlibHomology.loop ℤ d.path) = 1 ∧
    c.len * d.len ≤ (131 * Real.log 2)^2 := by
  obtain ⟨⟨V⟩,h⟩ := Statement.pair T oriented (g := 1) (by decide)
    ((betti_eq T).trans rank_eq_two)
  obtain ⟨A,c,d,x,_,_,_,_,⟨_,⟨n,C,s,_,hs⟩,hf⟩,hc,hd,hx,_,_,_,_,_,_,_,hz,_,hl⟩ := h V
  have he : A = 1 := (hf n C s hs).2.trans (hs.area.trans area_one)
  refine ⟨V,c,d,x,hc,hd,hx,hz,?_⟩
  simpa [he] using hl

#print axioms BKP.ExampleTorus.oriented
#print axioms BKP.ExampleTorus.area_one
#print axioms BKP.ExampleTorus.rank_eq_two
#print axioms BKP.ExampleTorus.rank_integer
