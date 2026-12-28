module

public import BKP.IntersectionCrossingStrip
public import BKP.TreeRelative
public import BKP.IntersectionCoefficients

/-!
# 共同开域的整数同调像等于全部有向读数的核

商去所有避缝边后，任意奇异循环都等于固定横弧按有向读数作的线性组合。
可用于任意交换环。这里不要求切开后的空间连通，直到构造横弧闭合的右逆。
-/

@[expose] public noncomputable section

namespace BKP.Tube.System

open Set Filter unitInterval Singular Manifold Bundle Metric Intersection Rounding
open scoped Topology

open scoped ContDiff Bundle ENNReal NNReal Classical

open Tree.Paired


local notation "J" => 𝓘(ℝ, Plane)
variable {M V : Type*} [MetricSpace M] [ChartedSpace Plane M]
  {A : Finset (Seam.Loop M)} (S : System A) (R : Type*) [CommRing R]
  (hs : ∀ i, (S.band i).sign = 1)

/-- 同时读取每一条双侧缝的有向交数。 -/
def readCuts (hs : ∀ i, (S.band i).sign = 1) : H1 R M →ₗ[R] (↥A → R) :=
  LinearMap.pi (fun j => S.seamRead j R (hs j))

theorem readCuts_seam (j : ↥A) : S.readCuts R hs (loopClass R j.val.path) = 0 :=
  funext fun i => S.seamRead_seam i (hs i) R j

theorem readCuts_interior (z : H1 R ↥(Seam.space A)) :
    S.readCuts R hs (induced R (Seam.into (Seam.space A)) z) = 0 :=
  funext fun i => S.seamRead_interior i (hs i) R (U := Seam.space A)
    (fun _ hx he => hx (mem_iUnion₂.mpr ⟨i.val,i.property,he⟩)) z

theorem readCuts_fromInt (z : H1 ℤ M) (i : ↥A) :
    (S.readCuts ℤ hs z i : R) = S.readCuts R hs (fromInt R z) i :=
  S.seamRead_fromInt i (hs i) R z

variable [IsManifold J ∞ M] [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)]
  {u : ℝ} (hu : u ∈ Ioo 0 S.width)

/-- 在任一对全部避缝边消失的线性映射中，横弧读数给出完整表达式。 -/
theorem cut_formula [AddCommGroup V] [Module R V] (E : ChainsMod R M →ₗ[R] V)
    (hE : Silent E (Seam.space A)) (z : H1 R M) :
    E z.val = ∑ i : ↥A, S.readCuts R hs z i •
      E (edge R (S.normalArc i (hs i) hu).toContinuousMap) := by
  let p := fun i => (S.normalArc i (hs i) hu).toContinuousMap
  let T := fun i => (S.seamPotential i R (hs i)).onChains
  let K : ChainsMod R M →ₗ[R] V := E - ∑ i : ↥A, (T i).smulRight (E (edge R (p i)))
  have hk (v : ChainsMod R M) :
      K v = E v - ∑ i : ↥A, T i v • E (edge R (p i)) := by
    simp only [K,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have hw : Silent K (Seam.space A) := by
    intro c hc
    rw [hk,hE c hc]
    have h (i : ↥A) : T i (edge R c) = 0 := by
      let q : Path (c 0) (c 1) := ⟨c,rfl,rfl⟩
      unfold T
      rw [Potential.eval_edge]
      exact S.potential_away i (hs i) R q (fun t h => hc t (mem_iUnion₂.mpr
        ⟨i.val,i.property,h⟩))
    simp [h]
  have hf (i : ↥A) : K (edge R (S.coreFiber i hu)) = 0 := by
    rw [S.coreFiber_eq i hu (hs i),hk]
    have h (j : ↥A) : T j (edge R (p i)) = if i = j then 1 else 0 :=
      S.normalArc_edge i (hs i) hu R j (hs j)
    change E (edge R (p i)) - ∑ j : ↥A, T j (edge R (p i)) • E (edge R (p j)) = 0
    simp [h,ite_smul]
  have hz := S.vanishes hu K hw hs hf z
  rw [hk,sub_eq_zero] at hz
  exact hz

/-- 原来的相对链保留了恰好由有向交数给出的横向部分。 -/
theorem forgetAway_formula (z : H1 R M) :
    forgetAway R (Seam.space A) z = ∑ i : ↥A, S.readCuts R hs z i •
      Tree.Paired.trace R (Seam.space A) (S.normalArc i (hs i) hu) := by
  apply S.cut_formula R hs hu (Tree.Paired.away R (Seam.space A)).mkQ _ z
  intro p hp
  let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  exact trace_zero R (Seam.space A) q (range_subset_iff.mpr hp)

omit [ChartedSpace Plane M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)] [IsRiemannianManifold J M]
  [IsContMDiffRiemannianBundle J ∞ Plane (fun x : M => TangentSpace J x)] in
/-- 完全避缝的闭路在开补集的同调像内。 -/
theorem safeLoops_le_range {U : Set M} :
    safeLoops U R ≤ LinearMap.range (induced R (Seam.into U)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,p,hp,rfl⟩
  have hx : x ∈ U := hp ⟨0,p.source⟩
  let q : Path (⟨x,hx⟩ : ↥U) ⟨x,hx⟩ :=
    ⟨⟨fun t => ⟨p t,hp (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  exact ⟨loopClass R q,induced_loop R (Seam.into U) q⟩

/-- 任意交换环的切开正合性，开域可不连通。 -/
theorem readCuts_ker :
    LinearMap.ker (S.readCuts R hs) =
      LinearMap.range (induced R (Seam.into (Seam.space A))) := by
  apply le_antisymm
  · intro z hz
    apply safeLoops_le_range R
    rw [← kernel_eq_safeLoops,LinearMap.mem_ker]
    have hu : S.width/2 ∈ Ioo 0 S.width := ⟨half_pos S.pos,half_lt_self S.pos⟩
    rw [S.forgetAway_formula R hs hu z,LinearMap.mem_ker.mp hz]
    simp
  rintro _ ⟨z,rfl⟩
  exact LinearMap.mem_ker.mpr (S.readCuts_interior R hs z)

/-- 对偶横弧以任意避缝回程闭合。只在这一步使用补集道路连通。 -/
def returnPath (hc : IsPathConnected (Seam.space A)) (i : ↥A) :
    Path (S.rim (S.back i (hs i)) (0,u)) (S.rim (S.front i) (0,u)) :=
  (hc.joinedIn _ (S.rim_inside _ _ hu) _ (S.rim_inside _ _ hu)).somePath

def crossLoop (hc : IsPathConnected (Seam.space A)) (i : ↥A) :
    Path (S.rim (S.front i) (0,u)) (S.rim (S.front i) (0,u)) :=
  (S.normalArc i (hs i) hu).trans (S.returnPath hs hu hc i)

theorem crossLoop_value (hc : IsPathConnected (Seam.space A)) (i j : ↥A) :
    S.readCuts R hs (loopClass R (S.crossLoop hs hu hc i)) j = if i = j then 1 else 0 := by
  have hp : Set.range (S.returnPath hs hu hc i) ⊆ Seam.space A :=
    range_subset_iff.mpr (hc.joinedIn _ (S.rim_inside (S.back i (hs i)) 0 hu)
      _ (S.rim_inside (S.front i) 0 hu)).somePath_mem
  exact S.normalArc_signed i (hs i) hu R _ hp j (hs j)

/-- 补集道路连通时，横弧闭合给出同时适用于任意系数的显式右逆。 -/
def liftCuts (hc : IsPathConnected (Seam.space A)) :
    (↥A → R) →ₗ[R] H1 R M where
  toFun w := ∑ i, w i • loopClass R (S.crossLoop hs hu hc i)
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum,mul_smul]

theorem read_lift (hc : IsPathConnected (Seam.space A)) (w : ↥A → R) :
    S.readCuts R hs (S.liftCuts R hs hu hc w) = w := by
  ext j
  change (S.readCuts R hs (∑ i, w i • loopClass R (S.crossLoop hs hu hc i))) j = _
  simp [map_sum,map_smul,S.crossLoop_value,Finset.sum_apply]

theorem readCuts_surjective (hc : IsPathConnected (Seam.space A)) :
    Function.Surjective (S.readCuts R hs) := by
  intro w
  have hu : S.width/2 ∈ Ioo 0 S.width := ⟨half_pos S.pos,half_lt_self S.pos⟩
  exact ⟨_,S.read_lift R hs hu hc w⟩

theorem decompose_at_cuts (hc : IsPathConnected (Seam.space A)) (z : H1 R M) :
    ∃ y : H1 R ↥(Seam.space A),
      z = induced R (Seam.into (Seam.space A)) y + S.liftCuts R hs hu hc (S.readCuts R hs z) := by
  have h : z - S.liftCuts R hs hu hc (S.readCuts R hs z) ∈ LinearMap.ker (S.readCuts R hs) := by
    rw [LinearMap.mem_ker,map_sub,S.read_lift,sub_self]
  rw [S.readCuts_ker] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨y,sub_eq_iff_eq_add.mp hy.symm⟩

/-- 选定任意右逆，不仅可以用上面构造的短弧闭合，还可以替换成长度受控的对偶族。
    第一分量是开域同调在原曲面中的像，并不宣称开域的包含映射单射。 -/
def splitBy (L : (↥A → R) →ₗ[R] H1 R M) (hL : ∀ w, S.readCuts R hs (L w) = w) :
    H1 R M ≃ₗ[R] ↥(LinearMap.range (induced R (Seam.into (Seam.space A)))) × (↥A → R) where
  toFun z := (⟨z - L (S.readCuts R hs z),by
    rw [← S.readCuts_ker R hs,LinearMap.mem_ker,map_sub,hL,sub_self]⟩,S.readCuts R hs z)
  invFun w := w.1.val + L w.2
  left_inv z := sub_add_cancel _ _
  right_inv w := by
    have hx : S.readCuts R hs w.1.val = 0 :=
      LinearMap.mem_ker.mp ((S.readCuts_ker R hs).ge w.1.property)
    apply Prod.ext
    · apply Subtype.ext
      change w.1.val + L w.2 - L (S.readCuts R hs (w.1.val + L w.2)) = _
      rw [map_add,hL,hx,zero_add,add_sub_cancel_right]
    change S.readCuts R hs (w.1.val + L w.2) = _
    rw [map_add,hL,hx,zero_add]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - L (S.readCuts R hs (x + y)) =
        x - L (S.readCuts R hs x) + (y - L (S.readCuts R hs y))
      rw [map_add,map_add]
      abel
    exact map_add _ _ _
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      change a • x - L (S.readCuts R hs (a • x)) = a • (x - L (S.readCuts R hs x))
      rw [map_smul,map_smul,smul_sub]
    exact map_smul _ _ _

variable [CompactSpace M] [ConnectedSpace M]

/-- 真正可定向的紧连通曲面以及任一允许缝组，不再需要双侧性和连通性输入。 -/
def split_orientable (ho : SurfaceOrientable M) (ha : Seam.Admissible A) :
    H1 R M ≃ₗ[R] ↥(LinearMap.range (induced R (Seam.into (Seam.space A)))) × (↥A → R) := by
  let hc := ha.complement
  have h (j : ↥A) : (S.band j).sign = 1 := AreaForm.band_sign (S.band j) ho
  have hw : S.width / 2 ∈ Ioo 0 S.width := ⟨half_pos S.pos,half_lt_self S.pos⟩
  exact S.splitBy R h (S.liftCuts R h hw hc) (S.read_lift R h hw hc)

end BKP.Tube.System
