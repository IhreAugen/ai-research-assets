module

public import BKP.CoareaPolarDir

/-!
# 有向子弧的比较

保序重参数不改变整数一链商中的边，逆序重参数带来负号。
在新旧边界重合的任一开弧内比较两组方向，恰好抵消这个负号。
只比较源弧，投影可任意回折或重合。
-/

@[expose] public noncomputable section

open Set Filter Function unitInterval Manifold Bundle BKP.Singular BKP.Intersection
open BKP.Coarea.Motion BKP.Coarea.Contour BKP.Tube.Volume BKP.Intersection.AreaForm
open scoped Classical Topology Bundle ContDiff

namespace BKP.Coarea.Oriented

local notation "J" => 𝓘(ℝ, Plane)
local notation "P" => 𝓘(ℝ, Point)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type*} [MetricSpace X] [ChartedSpace Plane X]
  {vol : TopForm X} {U V : Set X} {x y z : X}

open BKP.Tree.Paired BKP.Tree.Paired.Boundary

variable {p : I → X} {t : I} {b c : Bool} {u : I → I}

theorem Moves.mono (h : Moves vol U p (u t) b) (hu : Continuous u)
    (hi : StrictMono u) : Moves vol U (p ∘ u) t b := by
  obtain ⟨x,A,D,hd,hp,hm⟩ := h
  exact ⟨x,A,u ⁻¹' D,hu.continuousAt.preimage_mem_nhds hd,fun _ hs ↦ hp _ hs,
    fun _ hs _ hr h ↦ hm _ hs _ hr (hi h)⟩

theorem Moves.anti (h : Moves vol U p (u t) b) (hu : Continuous u)
    (hi : StrictAnti u) : Moves vol U (p ∘ u) t (!b) := by
  obtain ⟨x,A,D,hd,hp,hm⟩ := h
  refine ⟨x,A,u ⁻¹' D,hu.continuousAt.preimage_mem_nhds hd,fun _ hs ↦ hp _ hs,?_⟩
  intro s hs r hr h
  have he := hm _ hr _ hs (hi h)
  cases b <;> exact he

def Runs (vol : TopForm X) (U : Set X) (p : I → X) (b : Bool) :=
  ∀ t ∈ Ioo (0:I) 1, Moves vol U p t b

theorem Runs.arc {q : RingLoop X} (h : Runs vol U q.2 b)
    {D : Set X} (A : Schedule q D) (i : Fin A.n) :
    Runs vol U (A.arc i) b := by
  let v : I → I := Icc.convexComb (A.t i) (A.t (i.val+1))
  have hv : Continuous v := by unfold v; fun_prop
  have hi : StrictMono v := by
    apply hv.strictMono_of_inj_boundedOrder
    · change v 0 ≤ v 1
      simpa [v] using (A.step i).le
    exact BKP.Line.cut_inj (q := ContinuousMap.id I) injective_id (A.step i).ne
  intro s hs
  exact (h (v s) ⟨(unitInterval.nonneg _).trans_lt (hi hs.1),
    (hi hs.2).trans_le (unitInterval.le_one _)⟩).mono hv hi

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_neg (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

variable {S : Type*} [TopologicalSpace S]

theorem rep_edge (a b : C(I,S)) (u : I → I) (hu : Continuous u)
    (h₀ : u 0 = 0) (h₁ : u 1 = 1) (he : ∀ t, a t = b (u t)) :
    edge ℤ a = edge ℤ b := by
  let H : C(I × I,S) := ⟨fun p ↦ b (Icc.convexComb (u p.2) p.2 p.1),by fun_prop⟩
  let A : C(Triangle,S) := ⟨fun z ↦ H z.val,by fun_prop⟩
  let B : C(Triangle,S) := ⟨fun z ↦ H (z.val.2,z.val.1),by fun_prop⟩
  have hA : A.comp front = a := by
    ext t
    change b (Icc.convexComb (u t) t 0) = _
    simp [he]
  have hB : B.comp back = b := by
    ext t
    change b (Icc.convexComb (u t) t 1) = _
    simp
  have hL : B.comp front = ContinuousMap.const I (b 0) := by
    ext t
    change b (Icc.convexComb (u 0) 0 t) = _
    simp [h₀]
  have hR : A.comp back = ContinuousMap.const I (b 1) := by
    ext t
    change b (Icc.convexComb (u 1) 1 t) = _
    simp [h₁]
  have hh := (triangle ℤ A).trans (triangle ℤ B).symm
  rwa [hA,hB,hL,hR,constant_edge,constant_edge,add_zero,zero_add] at hh

variable {D E : Set X} {a d : C(I,X)} {ρ : X → S}

theorem signed_edge (ha : Clean D a) (hd : Clean D d) (he : range a = range d)
    (h : active D E a) (hu : IsOpen U) (hv : IsOpen V)
    (hUV : ∀ x ∈ E, U =ᶠ[𝓝 x] V) (hra : Runs vol U a b) (hrd : Runs vol V d c)
    (p q : C(I,S)) (hp : ∀ s, p s = ρ (a s)) (hq : ∀ s, q s = ρ (d s)) :
    sign b • edge ℤ p = sign c • edge ℤ q := by
  let u := invFun d ∘ a
  have hr (t : I) : a t ∈ range d := he ▸ mem_range_self t
  have hi (t : I) : d (u t) = a t := invFun_eq (hr t)
  have hc : Continuous u := by
    rw [(d.continuous.isClosedEmbedding hd.injective).isEmbedding.continuous_iff]
    exact a.continuous.congr (fun t ↦ (hi t).symm)
  have hinj : Injective u := fun _ _ hh ↦ ha.injective
    ((hi _).symm.trans ((congrArg d hh).trans (hi _)))
  have h₀ := hd.ends (show d (u 0) ∈ D by rw [hi]; exact ha.left)
  have h₁ := hd.ends (show d (u 1) ∈ D by rw [hi]; exact ha.right)
  have hne : u 0 ≠ u 1 := hinj.ne zero_ne_one
  have hm (t) : p t = q (u t) := by rw [hp,hq,hi]
  obtain ⟨x,hx,hE⟩ := h
  obtain ⟨r,hr,rfl⟩ := (ha.core_eq ▸ hx : x ∈ a '' Ioo (0:I) 1)
  have hru : u r ∈ Ioo (0:I) 1 := by
    have hn : d (u r) ∉ D := by rw [hi]; exact hx.2
    exact ⟨lt_of_le_of_ne bot_le (by rintro h; rw [← h] at hn; exact hn hd.left),
      lt_of_le_of_ne le_top (by rintro h; rw [h] at hn; exact hn hd.right)⟩
  have he' : (d ∘ u : I → X) = a := funext hi
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · have hmono : StrictMono u := hc.strictMono_of_inj_boundedOrder
      (by change u 0 ≤ u 1; rw [h₀,h₁]; exact zero_le_one) hinj
    have k := (hrd _ hru).mono hc hmono
    rw [he'] at k
    rw [(hra r hr).unique k hu hv (hUV _ hE) a.continuous hr,rep_edge p q u hc h₀ h₁ hm]
  · have hanti : StrictAnti u := hc.strictAnti_of_inj_boundedOrder
      (by change u 1 ≤ u 0; rw [h₀,h₁]; exact zero_le_one) hinj
    have k := (hrd _ hru).anti hc hanti
    rw [he'] at k
    have herr : edge ℤ p = -edge ℤ q := by
      apply Eq.trans _ (BKP.Singular.reverse ℤ (asPath q))
      apply rep_edge p _ (unitInterval.symm ∘ u) (by fun_prop)
      · simp [h₀]
      · simp [h₁]
      · intro t
        change p t = q (unitInterval.symm (unitInterval.symm (u t)))
        simpa using hm t
    rw [(hra r hr).unique k hu hv (hUV _ hE) a.continuous hr,herr,sign_neg,neg_smul,smul_neg,neg_neg]
  exact (hne (h₀.trans h₁.symm)).elim

end BKP.Coarea.Oriented
