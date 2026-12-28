module

public import BKP.ExampleTorusAtlas

/-!
# 沿两坐标绕行的实际同调类

用圆上局部实值提升与任意单值代表之差作整数势。不同提升的差局部常值，
故所得读数消去所有奇异三角形边界。对有连续实值提升的路径，读数就是
提升整周数之差。两个坐标闭路的读数矩阵在任意交换系数环上都是单位阵。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval BKP.Singular BKP.Intersection
open scoped Topology Classical

namespace BKP.ExampleTorus

def representative (x : Circle) : ℝ := (wrap_onto x).choose

theorem wrap_rep (x : Circle) : wrap (representative x) = x := (wrap_onto x).choose_spec

theorem turns_exists (t : ℝ) : ∃ k : ℤ, (k : ℝ) = t - representative (wrap t) := by
  have he : wrap (t - representative (wrap t)) = 0 := by
    rw [show wrap (t - representative (wrap t)) = wrap t - wrap (representative (wrap t)) from
      AddCircle.coe_sub _ _ _,wrap_rep,sub_self]
  simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff (1:ℝ)).mp he

def turns (t : ℝ) := (turns_exists t).choose

theorem turns_eq (t : ℝ) : (turns t : ℝ) = t - representative (wrap t) :=
  (turns_exists t).choose_spec

theorem turns_one : turns 1 - turns 0 = 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,turns_eq,turns_eq,Int.cast_one]
  have h : wrap 1 = wrap 0 := by simp [wrap,AddCircle.coe_period]
  rw [h]
  ring

variable {X : Type*} [TopologicalSpace X]

/-- 在同一点附近的两个提升的相对整周数不变。 -/
theorem lift_shift {x : X} {u v : X → ℝ} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (he : ∀ᶠ y in 𝓝 x, wrap (u y) = wrap (v y)) :
    ∀ᶠ y in 𝓝 x, turns (u y) - turns (u x) = turns (v y) - turns (v x) := by
  let a := u x - v x
  have h : (wrap_local.localInverseAt a).target ∈ 𝓝 a :=
    (wrap_local.localInverseAt a).open_target.mem_nhds wrap_local.self_mem_localInverseAt_target
  have hx := he.self_of_nhds
  filter_upwards [he,(hu.sub hv).preimage_mem_nhds h] with y hy hy'
  have hd : u y - v y = u x - v x := by
    apply wrap_local.injOn_localInverseAt_target (x := a) hy'
      wrap_local.self_mem_localInverseAt_target
    change wrap (u y - v y) = wrap (u x - v x)
    rw [show wrap (u y - v y) = wrap (u y) - wrap (v y) from AddCircle.coe_sub _ _ _,
      show wrap (u x - v x) = wrap (u x) - wrap (v x) from AddCircle.coe_sub _ _ _,hy,hx,
      sub_self,sub_self]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,Int.cast_sub,turns_eq,turns_eq,turns_eq,turns_eq,hx,hy]
  linarith

variable (R : Type*) [CommRing R]

/-- 局部势沿路径积分后给出系数环 R 中的绕数。 -/
def winding (f : C(X,Circle)) : Potential X ℝ R where
  U i := f ⁻¹' (wrap_local.localInverseAt i).source
  isOpen i := (wrap_local.localInverseAt i).open_source.preimage f.continuous
  cover x := by
    refine ⟨representative (f x),?_⟩
    have h := wrap_local.apply_self_mem_localInverseAt_source (x := representative (f x))
    rwa [wrap_rep] at h
  value i x := (turns ((wrap_local.localInverseAt i) (f x)) : R)
  shifts i j x hi hj := by
    have h {k} (hk : f x ∈ (wrap_local.localInverseAt k).source) :
        ContinuousAt ((wrap_local.localInverseAt k) ∘ f) x :=
      ((wrap_local.localInverseAt k).continuousOn.continuousAt
        ((wrap_local.localInverseAt k).open_source.mem_nhds hk)).comp f.continuous.continuousAt
    have he : ∀ᶠ y in 𝓝 x, wrap ((wrap_local.localInverseAt i) (f y)) =
        wrap ((wrap_local.localInverseAt j) (f y)) := by
      filter_upwards [((wrap_local.localInverseAt i).open_source.preimage f.continuous).mem_nhds hi,
        ((wrap_local.localInverseAt j).open_source.preimage f.continuous).mem_nhds hj] with y h₁ h₂
      exact (wrap_local.apply_localInverseAt_of_mem h₁).trans
        (wrap_local.apply_localInverseAt_of_mem h₂).symm
    filter_upwards [lift_shift (h (k := i) hi) (h (k := j) hj) he] with y hy
    simpa only [Int.cast_sub,comp_apply] using congrArg (fun z : ℤ ↦ (z : R)) hy

private theorem rearrange {a b c d : R} (h : a - b = c - d) : a - c = b - d := by
  calc
    a - c = (a - b) - (c - d) + (b - d) := by abel
    _ = _ := by rw [h,sub_self,zero_add]

theorem winding_eval {x : X} (f : C(X,Circle)) (p : Path x x)
    (u : I → ℝ) (hu : Continuous u) (he : ∀ t, f (p t) = wrap (u t)) :
    (winding R f).functional (loopClass R p) = ((turns (u 1) - turns (u 0) : ℤ) : R) := by
  let A := winding R f
  let q := p.toContinuousMap
  let g := fun t ↦ (turns (u t) : R)
  have hg (t : I) : A.Fits q g t := by
    intro i hi
    let v := (wrap_local.localInverseAt i) ∘ f ∘ q
    have ht : f (q t) ∈ (wrap_local.localInverseAt i).source := hi
    have H := ((wrap_local.localInverseAt i).open_source.mem_nhds ht)
    have hv : ContinuousAt v t := ((wrap_local.localInverseAt i).continuousOn.continuousAt H).comp (f := f ∘ q)
      (f.continuous.comp q.continuous).continuousAt
    have h' : ∀ᶠ s in 𝓝 t, wrap (u s) = wrap (v s) := by
      filter_upwards [(f.continuous.comp q.continuous).continuousAt.preimage_mem_nhds H] with s hs
      exact (he s).symm.trans (wrap_local.apply_localInverseAt_of_mem hs).symm
    filter_upwards [lift_shift hu.continuousAt hv h'] with s hs
    change (turns (u s) : R) - turns (u t) = (turns (v s) : R) - turns (v t)
    simpa only [Int.cast_sub] using congrArg (fun z : ℤ ↦ (z : R)) hs
  have hh : ∀ t, ∀ᶠ s in 𝓝 t, A.primitive q s - g s = A.primitive q t - g t := by
    intro t
    obtain ⟨i,hi⟩ := A.cover (q t)
    filter_upwards [A.primitive_fits q t i hi,hg t i hi] with s hs hs'
    exact rearrange R (hs.trans hs'.symm)
  have hd := constant_of_local (fun t ↦ A.primitive q t - g t) hh 1 0
  rw [Potential.eval_loop,Int.cast_sub]
  exact rearrange R hd

def fst : C(T,Circle) := ⟨Prod.fst,continuous_fst⟩
def snd : C(T,Circle) := ⟨Prod.snd,continuous_snd⟩

/-- 左右两条坐标线，沿各自方向走满一周。 -/
def horizontal : Path (0:T) 0 where
  toFun t := (wrap t,0)
  continuous_toFun := (wrap_local.continuous.comp continuous_subtypeVal).prodMk continuous_const
  source' := by change (wrap 0,(0:Circle)) = (0,0); simp [wrap]
  target' := by change (wrap 1,(0:Circle)) = (0,0); simp [wrap,AddCircle.coe_period]

def vertical : Path (0:T) 0 where
  toFun t := (0,wrap t)
  continuous_toFun := continuous_const.prodMk (wrap_local.continuous.comp continuous_subtypeVal)
  source' := by change ((0:Circle),wrap 0) = (0,0); simp [wrap]
  target' := by change ((0:Circle),wrap 1) = (0,0); simp [wrap,AddCircle.coe_period]

def winds : H1 R T →ₗ[R] (R × R) :=
  (winding R fst).functional.prod (winding R snd).functional

theorem winds_horizontal : winds R (loopClass R horizontal) = (1,0) := by
  apply Prod.ext
  · refine (winding_eval R fst horizontal (fun t ↦ t) continuous_subtypeVal
      (fun _ ↦ rfl)).trans ?_
    change ((turns 1 - turns 0 : ℤ) : R) = 1
    rw [turns_one, Int.cast_one]
  · refine (winding_eval R snd horizontal (fun _ ↦ 0) continuous_const
      (fun _ ↦ by change (0 : Circle) = wrap 0; simp [wrap])).trans ?_
    simp

theorem winds_vertical : winds R (loopClass R vertical) = (0,1) := by
  apply Prod.ext
  · refine (winding_eval R fst vertical (fun _ ↦ 0) continuous_const
      (fun _ ↦ by change (0 : Circle) = wrap 0; simp [wrap])).trans ?_
    simp
  · refine (winding_eval R snd vertical (fun t ↦ t) continuous_subtypeVal
      (fun _ ↦ rfl)).trans ?_
    change ((turns 1 - turns 0 : ℤ) : R) = 1
    rw [turns_one, Int.cast_one]

theorem winds_onto : Surjective (winds R) := by
  rintro ⟨x,y⟩
  refine ⟨x • loopClass R horizontal + y • loopClass R vertical,?_⟩
  rw [map_add,map_smul,map_smul,winds_horizontal,winds_vertical]
  ext <;> simp

theorem rank_lower : 2 ≤ modTwoRank T := by
  let _ := finite_homology F₂
  have h := LinearMap.finrank_le_finrank_of_surjective (winds_onto F₂)
  simpa [Module.finrank_prod,modTwoRank] using h

end BKP.ExampleTorus
