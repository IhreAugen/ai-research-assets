module

public import BKP.IntersectionGraph

/-!
# 简单多边形在任一点的两条出射短弧

先在原来的参数化上证明任意参数都有一段向左、向右的常速最短弧。
再用单射性和紧性把闭路的其余部分隔离开。起点和终点使用不同的半邻域。
-/

@[expose] public noncomputable section

namespace BKP.Intersection

open Set Filter unitInterval Singular Segments
open scoped Topology


namespace ShortArcs

variable {X : Type*} [MetricSpace X] {x y z w : X}

theorem min_of_eq {p : Path x y} {q : Path z w} (h : Minimizing p)
    (he : ∀ t, q t = p t) : Minimizing q := by
  have h₀ := he 0
  have h₁ := he 1
  rw [q.source,p.source] at h₀
  rw [q.target,p.target] at h₁
  intro s t
  rw [he,he,h,h₀,h₁]

theorem reverse {p : Path x y} (h : Polygonal p) : Polygonal p.symm := by
  induction h with
  | segment h => exact .segment h.symm
  | join _ _ ih ik => rw [Path.trans_symm]; exact .join ik ih

/-- 固定向右的上界 u。任意短的右邻域中都有一个实现距离的完整子弧。 -/
theorem right {p : Path x y} (h : Polygonal p) (s u : I) (hs : s < u) :
    ∃ b, s < b ∧ b < u ∧ Minimizing (p.subpath s b) := by
  induction h generalizing s u with
  | segment hp =>
    obtain ⟨b,ha,hb⟩ := exists_between hs
    exact ⟨b,ha,hb,hp.subpath _ _⟩
  | @join x y z p q _ _ ih ik =>
    have hsu : (s:ℝ) < u := hs
    rcases lt_or_ge (s:ℝ) (1/2) with h₀|h₀
    · let a : I := ⟨2*s,by constructor <;> linarith [s.property.1]⟩
      let v : I := ⟨min (2*(u:ℝ)) 1,le_min (by linarith [u.property.1]) zero_le_one,min_le_right _ _⟩
      have hav : a < v := show 2*(s:ℝ) < min (2*(u:ℝ)) 1 from lt_min (by linarith) (by linarith)
      obtain ⟨t,ht,ht',hm⟩ := ih a v hav
      have ht₁ : 2*(s:ℝ) < t := ht
      have ht₂ : (t:ℝ) < 2*(u:ℝ) := (lt_min_iff.mp (show (t:ℝ) < min (2*(u:ℝ)) 1 from ht')).1
      let b : I := ⟨t/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
      have hsb : s < b := show (s:ℝ) < t/2 by linarith
      refine ⟨b,hsb,show (t:ℝ)/2 < u by linarith,min_of_eq hm ?_⟩
      intro r
      let v₁ := Icc.convexComb s b r
      let v₂ := Icc.convexComb a t r
      have hlo : (v₁:ℝ) ≤ 1/2 :=
        (show (v₁:ℝ) ≤ (t:ℝ)/2 from Icc.convexComb_le hsb.le r).trans
          (by linarith [t.property.2])
      have hed : 2*(v₁:ℝ) = v₂ := by
        simp only [v₁,v₂,Icc.coe_convexComb,a,b]
        ring
      change p.trans q v₁ = p v₂
      rw [← Path.extend_apply _ v₁.property,Path.extend_trans_of_le_half _ _ hlo,hed,
        Path.extend_apply _ v₂.property]
    · let a : I := ⟨2*s-1,by constructor <;> linarith [s.property.2]⟩
      let v : I := ⟨2*(u:ℝ)-1,by constructor <;> linarith [u.property.2]⟩
      have hav : a < v := show 2*(s:ℝ)-1 < 2*(u:ℝ)-1 by linarith
      obtain ⟨t,ht,ht',hm⟩ := ik a v hav
      have ht₁ : 2*(s:ℝ)-1 < t := ht
      have ht₂ : (t:ℝ) < 2*(u:ℝ)-1 := ht'
      let b : I := ⟨(t+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
      have hsb : s < b := show (s:ℝ) < (t+1)/2 by linarith
      refine ⟨b,hsb,show ((t:ℝ)+1)/2 < u by linarith,min_of_eq hm ?_⟩
      intro r
      let v₁ := Icc.convexComb s b r
      let v₂ := Icc.convexComb a t r
      have hlo : 1/2 ≤ (v₁:ℝ) := h₀.trans (Icc.le_convexComb hsb.le r)
      have hed : 2*(v₁:ℝ)-1 = v₂ := by
        simp only [v₁,v₂,Icc.coe_convexComb,a,b]
        ring
      change p.trans q v₁ = q v₂
      rw [← Path.extend_apply _ v₁.property,Path.extend_trans_of_half_le _ _ hlo,hed,
        Path.extend_apply _ v₂.property]

theorem left {p : Path x y} (h : Polygonal p) (s u : I) (hs : u < s) :
    ∃ a, u < a ∧ a < s ∧ Minimizing (p.subpath s a) := by
  obtain ⟨b,hb,hb',hm⟩ := right (reverse h) (σ s) (σ u) (symm_lt_symm.mpr hs)
  refine ⟨σ b, ?_, ?_, min_of_eq hm ?_⟩
  · simpa only [symm_symm] using (symm_lt_symm.mpr hb')
  · simpa only [symm_symm] using (symm_lt_symm.mpr hb)
  intro t
  change p (Icc.convexComb s (σ b) t) = p (σ (Icc.convexComb (σ s) b t))
  congr 1
  apply Subtype.ext
  simp only [Icc.coe_convexComb,coe_symm_eq]
  ring


/-- 局部正好是两条非退化最短弧的并。两弧相交仅在公共起点。 -/
def At (C : Set X) (x : X) : Prop :=
  ∃ (y z : X) (p : Path x y) (q : Path x z),
    x ≠ y ∧ x ≠ z ∧ Minimizing p ∧ Minimizing q ∧
    (∀ w, w ∈ Set.range p → w ∈ Set.range q → w = x) ∧
    (∀ᶠ w in 𝓝 x, w ∈ C ↔ w ∈ Set.range p ∪ Set.range q)

variable {p : Path x x}

theorem interior_at (h : Polygonal p) (hs : InjOn p (Iio 1)) (s : I) (h₀ : 0 < s)
    (h₁ : s < 1) : At (Set.range p) (p s) := by
  obtain ⟨a,_,ha,hma⟩ := left h s 0 h₀
  obtain ⟨b,hb,hb₁,hmb⟩ := right h s 1 h₁
  have ha₁ := ha.trans h₁
  refine ⟨p a,p b,p.subpath s a,p.subpath s b,
    fun he => ha.ne (hs ha₁ h₁ he.symm), fun he => hb.ne (hs h₁ hb₁ he),
    hma,hmb,?_,?_⟩
  · intro w hw hw'
    rw [Path.range_subpath_of_ge _ _ _ ha.le] at hw
    rw [Path.range_subpath_of_le _ _ _ hb.le] at hw'
    obtain ⟨u,hu,rfl⟩ := hw
    obtain ⟨v,hv,he⟩ := hw'
    have heu : v = u := hs (hv.2.trans_lt hb₁) (hu.2.trans_lt h₁) he
    exact congrArg p (le_antisymm hu.2 (heu ▸ hv.1))
  let K := p '' (Icc 0 a ∪ Icc b 1)
  have hk : IsClosed K := ((isCompact_Icc.union isCompact_Icc).image p.continuous).isClosed
  have hn : p s ∈ Kᶜ := by
    rintro ⟨u,hu,he⟩
    rcases (show u ≤ 1 from le_top).eq_or_lt with h1 | h1
    · subst u
      exact h₀.ne (hs zero_lt_one h₁ (p.source.trans (p.target.symm.trans he)))
    have he' := hs h1 h₁ he
    subst u
    exact hu.elim (fun h => ha.not_ge h.2) (fun h => hb.not_ge h.1)
  filter_upwards [hk.isOpen_compl.mem_nhds hn] with w hw
  rw [Path.range_subpath_of_ge _ _ _ ha.le, Path.range_subpath_of_le _ _ _ hb.le]
  constructor
  · rintro ⟨u,rfl⟩
    have hlow : a < u := lt_of_not_ge fun he => hw ⟨u,Or.inl ⟨bot_le,he⟩,rfl⟩
    have hhigh : u < b := lt_of_not_ge fun he => hw ⟨u,Or.inr ⟨he,le_top⟩,rfl⟩
    exact (le_total u s).elim (fun hu => Or.inl ⟨u,⟨hlow.le,hu⟩,rfl⟩)
      (fun hu => Or.inr ⟨u,⟨hu,hhigh.le⟩,rfl⟩)
  rintro (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) <;> exact ⟨u,rfl⟩


theorem seam_at (h : Polygonal p) (hs : InjOn p (Iio 1)) : At (Set.range p) (p 0) := by
  obtain ⟨a,ha,ha₁,hma⟩ := left h 1 0 zero_lt_one
  obtain ⟨b,hb,hba,hmb⟩ := right h 0 a ha
  have hb₁ := hba.trans ha₁
  have hep : p 0 = p 1 := p.source.trans p.target.symm
  let q := (p.subpath 1 a).cast hep rfl
  have hm : Minimizing q := min_of_eq hma (fun _ => rfl)
  have hq : Set.range q = p '' Icc a 1 := p.range_subpath_of_ge 1 a ha₁.le
  refine ⟨p a,p b,q,p.subpath 0 b,fun he => ha.ne (hs zero_lt_one ha₁ he),
    fun he => hb.ne (hs zero_lt_one hb₁ he),hm,hmb,?_,?_⟩
  · intro w hw hw'
    rw [hq] at hw
    rw [Path.range_subpath_of_le _ _ _ hb.le] at hw'
    obtain ⟨u,hu,rfl⟩ := hw
    obtain ⟨v,hv,he⟩ := hw'
    rcases hu.2.eq_or_lt with he' | he'
    · exact (congrArg p he').trans hep.symm
    have huv := hs (hv.2.trans_lt hb₁) he' he
    exact ((hv.2.trans_lt (hba.trans_le hu.1)).ne huv).elim
  let K := p '' Icc b a
  have hk : IsClosed K := (isCompact_Icc.image p.continuous).isClosed
  have hn : p 0 ∈ Kᶜ := by
    rintro ⟨u,hu,he⟩
    exact (hb.trans_le hu.1).ne (hs zero_lt_one (hu.2.trans_lt ha₁) he.symm)
  filter_upwards [hk.isOpen_compl.mem_nhds hn] with w hw
  rw [hq, Path.range_subpath_of_le _ _ _ hb.le]
  constructor
  · rintro ⟨u,rfl⟩
    rcases le_or_gt a u with ha' | ha'
    · exact Or.inl ⟨u,⟨ha',le_top⟩,rfl⟩
    have hlu : u < b := lt_of_not_ge fun he => hw ⟨u,⟨he,ha'.le⟩,rfl⟩
    exact Or.inr ⟨u,⟨bot_le,hlu.le⟩,rfl⟩
  rintro (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) <;> exact ⟨u,rfl⟩

/-- 每个简单多边形的局部短弧模型，不要求曲面、可微性或非分支性。 -/
theorem polygon (c : SimplePolygon X) {u : X} (hu : u ∈ Set.range c.path) :
    At (Set.range c.path) u := by
  obtain ⟨t,rfl⟩ := hu
  have hi : InjOn c.path (Iio 1) := fun _ ha _ hb h => c.simple ⟨bot_le,ha⟩ ⟨bot_le,hb⟩ h
  rw [← eval_cyclic c.path t]
  rcases (show (0:I) ≤ cyclic t from bot_le).eq_or_lt with h|h
  · rw [← h]
    exact seam_at c.polygonal hi
  exact interior_at c.polygonal hi _ h (cyclic_lt _)

theorem geodesic (c : ClosedGeodesic X) (hc : Pair.Simple c) {u : X}
    (hu : u ∈ Set.range c.path) : At (Set.range c.path) u :=
  polygon ⟨_,c.path,hc,GraphResolution.geodesic_polygonal c⟩ hu

end ShortArcs

end BKP.Intersection
