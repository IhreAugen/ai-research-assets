module
public import BKP.TubeFamily

/-!
# 单侧与双侧的边界分支

对双侧缝取正、负两个分支，各走一周。对单侧缝只取正分支，
每圈参数跨过原缝两个周期。严格正的横坐标给出无重复的开补集领圈。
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

namespace System
variable (S : System A)

/-- 正侧始终存在。只有双侧缝另设负侧标签。 -/
abbrev Side := {p : ↥A × Bool // p.2 = true ∨ (S.band p.1).sign = 1}

def front (i : ↥A) : S.Side := ⟨(i,true),Or.inl rfl⟩
def back (i : ↥A) (h : (S.band i).sign = 1) : S.Side := ⟨(i,false),Or.inr h⟩

lemma front_ne_back (i : ↥A) (h : (S.band i).sign = 1) : S.front i ≠ S.back i h :=
  fun he => (by decide : true ≠ false) (congrArg (fun a : S.Side => a.val.2) he)

lemma only_front (i : ↥A) (h : (S.band i).sign = -1) (a : S.Side)
    (ha : a.val.1 = i) : a = S.front i := by
  have hb := a.property
  rw [ha,h] at hb
  exact Subtype.ext (Prod.ext ha (hb.resolve_right (by norm_num)))

def turns (i : ↥A) : ℝ := if (S.band i).sign = 1 then 1 else 2

def dir (b : Bool) : ℝ := if b then 1 else -1

lemma dir_sign (b : Bool) : dir b = 1 ∨ dir b = -1 := by cases b <;> simp [dir]

lemma turns_pos (i : ↥A) : 0 < S.turns i := by unfold turns; split <;> norm_num

lemma turns_two (i : ↥A) (h : (S.band i).sign = -1) : S.turns i = 2 := by
  norm_num [turns,h]

lemma turns_one (i : ↥A) (h : (S.band i).sign = 1) : S.turns i = 1 := by
  simp [turns,h]

def sheet (a : S.Side) (z : Strip) :=
  (S.band a.val.1).U (S.turns a.val.1 * z.1,dir a.val.2 * z.2)

lemma sheet_axis (a : S.Side) (s : ℝ) :
    S.sheet a (s,0) = run a.val.1.val.path (S.turns a.val.1 * s) := by
  simp [sheet,(S.band a.val.1).center]

lemma sheet_periodic (a : S.Side) (r : ℝ) :
    Function.Periodic (fun t : ℝ => S.sheet a (t,r)) 1 := by
  intro t
  let i := a.val.1
  have hp := (S.law i).period (S.band i).signs
  change (S.band i).U (S.turns i * (t+1),dir a.val.2 * r) =
    (S.band i).U (S.turns i * t,dir a.val.2 * r)
  rcases (S.band i).signs with h | h
  · rw [S.turns_one i h,one_mul,one_mul,hp,h,one_mul]
  rw [S.turns_two i h,show 2*(t+1) = 2*t+1+1 by ring,hp,hp,sign_invol (S.band i).signs]

def collar (a : S.Side) (p : Circle × ℝ) := (S.sheet_periodic a p.2).lift p.1

@[simp] lemma collar_coe (a : S.Side) (s r : ℝ) :
    S.collar a ((s:Circle),r) = S.sheet a (s,r) :=
  (S.sheet_periodic a r).lift_coe s

lemma sheet_congr (a : S.Side) {s t : ℝ} (he : (s:Circle) = t) (r : ℝ) :
    S.sheet a (s,r) = S.sheet a (t,r) := by
  rw [← S.collar_coe,← S.collar_coe,he]

lemma sheet_zone (a : S.Side) (s : ℝ) {r : ℝ} (hr : |r| < S.width) :
    S.sheet a (s,r) ∈ S.zone a.val.1 := by
  refine ⟨(S.turns a.val.1 * s,dir a.val.2 * r),?_,rfl⟩
  change |dir a.val.2 * r| < S.width
  rwa [abs_mul,sign_abs (dir_sign _),one_mul]

lemma sheet_inside (a : S.Side) (s : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 S.width) :
    S.sheet a (s,r) ∈ Seam.space A := by
  apply S.inside
  · rw [abs_mul,sign_abs (dir_sign _),one_mul,abs_of_pos hr.1]
    exact hr.2
  have hd := dir_sign a.val.2
  exact mul_ne_zero (by rcases hd with hd | hd <;> rw [hd] <;> norm_num) hr.1.ne'

lemma dir_unique {b b' : Bool} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (h : dir b * r = dir b' * u) : b = b' ∧ r = u := by
  cases b <;> cases b' <;> simp [dir] at h ⊢ <;> linarith

lemma sheet_unique_near {a b : S.Side} {s t r u : ℝ} (hs : |s-t| < 1)
    (hr : r ∈ Ioo 0 S.width) (hu : u ∈ Ioo 0 S.width)
    (he : S.sheet a (s,r) = S.sheet b (t,u)) : a = b ∧ s = t ∧ r = u := by
  have hr' : |r| < S.width := (abs_of_pos hr.1).trans_lt hr.2
  have hu' : |u| < S.width := (abs_of_pos hu.1).trans_lt hu.2
  have hi := S.unique (S.sheet_zone a s hr') (he.symm ▸ S.sheet_zone b t hu')
  let i := a.val.1
  change i = b.val.1 at hi
  have h₁ := hr'.trans (S.small i)
  have h₂ := hu'.trans (S.small i)
  change (S.band i).U (S.turns i * s,dir a.val.2 * r) =
    (S.band b.val.1).U (S.turns b.val.1 * t,dir b.val.2 * u) at he
  rw [← hi] at he
  rcases (S.band i).signs with hp | hp
  · rw [S.turns_one i hp,one_mul,one_mul] at he
    have heq := (S.band i).unique (s,dir a.val.2 * r) (t,dir b.val.2 * u)
      (by simpa only [abs_mul,sign_abs (dir_sign _),one_mul] using h₁)
      (by simpa only [abs_mul,sign_abs (dir_sign _),one_mul] using h₂) hs he
    have hsnd := dir_unique (b := a.val.2) (b' := b.val.2) hr.1 hu.1
      (congrArg Prod.snd heq)
    exact ⟨Subtype.ext (Prod.ext hi hsnd.1),congrArg Prod.fst heq,hsnd.2⟩
  have ha := S.only_front i hp a rfl
  have hb := S.only_front i hp b hi.symm
  have ha' : a.val.2 = true := congrArg (fun a : S.Side => a.val.2) ha
  have hb' : b.val.2 = true := congrArg (fun a : S.Side => a.val.2) hb
  rw [S.turns_two i hp,ha',hb',show dir true = 1 from rfl,one_mul,one_mul] at he
  refine ⟨ha.trans hb.symm,?_⟩
  by_cases hclose : |2*s-2*t| < 1
  · have heq := (S.band i).unique (2*s,r) (2*t,u) h₁ h₂ hclose he
    have hst : 2*s = 2*t := congrArg Prod.fst heq
    exact ⟨by linarith,congrArg Prod.snd heq⟩
  obtain ⟨hl,hh⟩ := abs_lt.mp hs
  rcases le_total (2*s) (2*t) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hclose
    have he' : (S.band i).U (2*s+1,-r) = (S.band i).U (2*t,u) := by
      rw [(S.law i).period (S.band i).signs,hp,neg_one_mul,neg_neg,he]
    have heq := (S.band i).unique (2*s+1,-r) (2*t,u)
      (by simpa only [abs_neg] using h₁) h₂ (by change |2*s+1-2*t| < 1; rw [abs_lt]; constructor <;> linarith) he'
    have he'' : -r = u := congrArg Prod.snd heq
    linarith [hr.1,hu.1]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hclose
  have he' : (S.band i).U (2*s,r) = (S.band i).U (2*t+1,-u) := by
    rw [(S.law i).period (S.band i).signs,hp,neg_one_mul,neg_neg,he]
  have heq := (S.band i).unique (2*s,r) (2*t+1,-u) h₁
    (by simpa only [abs_neg] using h₂) (by change |2*s-(2*t+1)| < 1; rw [abs_lt]; constructor <;> linarith) he'
  have he'' : r = -u := congrArg Prod.snd heq
  linarith [hr.1,hu.1]

theorem sheet_unique {a b : S.Side} {s t r u : ℝ} (hr : r ∈ Ioo 0 S.width)
    (hu : u ∈ Ioo 0 S.width) (he : S.sheet a (s,r) = S.sheet b (t,u)) :
    a = b ∧ (s:Circle) = t ∧ r = u := by
  let v := AddCircle.equivIco (1:ℝ) s (t:Circle)
  have hv : (v.val:Circle) = t := AddCircle.coe_equivIco
  have hs : |s-v.val| < 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr v.property.1)]
    linarith [v.property.2]
  obtain ⟨h₁,h₂,h₃⟩ := S.sheet_unique_near hs hr hu (he.trans (S.sheet_congr b hv u).symm)
  exact ⟨h₁,h₂.symm ▸ hv,h₃⟩

theorem collar_unique {a b : S.Side} {p q : Circle × ℝ} (hp : p.2 ∈ Ioo 0 S.width)
    (hq : q.2 ∈ Ioo 0 S.width) (he : S.collar a p = S.collar b q) :
    a = b ∧ p = q := by
  rcases p with ⟨p,r⟩
  rcases q with ⟨q,u⟩
  obtain ⟨s,_,rfl⟩ := AddCircle.eq_coe_Ico p
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico q
  rw [S.collar_coe,S.collar_coe] at he
  obtain ⟨h₁,h₂,h₃⟩ := S.sheet_unique hp hq he
  exact ⟨h₁,Prod.ext h₂ h₃⟩

lemma sheet_from_tube (i : ↥A) (s r : ℝ) (hr : r ≠ 0) :
    ∃ a : S.Side, a.val.1 = i ∧ ∃ t : ℝ, S.sheet a (t,|r|) = (S.band i).U (s,r) := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [abs_of_neg h]
    rcases (S.band i).signs with hp | hp
    · refine ⟨S.back i hp,rfl,s,?_⟩
      change (S.band i).U (S.turns i * s,-1 * -r) = _
      rw [S.turns_one i hp,one_mul,neg_one_mul,neg_neg]
    refine ⟨S.front i,rfl,(s+1)/2,?_⟩
    change (S.band i).U (S.turns i * ((s+1)/2),1 * -r) = _
    rw [S.turns_two i hp,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      one_mul,(S.law i).period (S.band i).signs,hp,neg_one_mul,neg_neg]
  refine ⟨S.front i,rfl,s / S.turns i,?_⟩
  change (S.band i).U (S.turns i * (s / S.turns i),1 * |r|) = _
  rw [abs_of_pos h,mul_div_cancel₀ _ (S.turns_pos i).ne',one_mul]

theorem collar_onto {i : ↥A} (hz : x ∈ S.zone i) (hx : x ∈ Seam.space A) :
    ∃ a : S.Side, a.val.1 = i ∧ ∃ p : Circle × ℝ, p.2 ∈ Ioo 0 S.width ∧ S.collar a p = x := by
  obtain ⟨⟨s,r⟩,hr,rfl⟩ := hz
  have h₀ := S.away hx
  obtain ⟨a,ha,t,he⟩ := S.sheet_from_tube i s r h₀
  exact ⟨a,ha,((t:Circle),|r|),⟨abs_pos.mpr h₀,hr⟩,(S.collar_coe _ _ _).trans he⟩

lemma collar_zone (a : S.Side) {p : Circle × ℝ} (hp : |p.2| < S.width) :
    S.collar a p ∈ S.zone a.val.1 := by
  rcases p with ⟨p,r⟩
  obtain ⟨s,_,rfl⟩ := AddCircle.eq_coe_Ico p
  rw [S.collar_coe]
  exact S.sheet_zone _ _ hp

lemma collar_inside (a : S.Side) {p : Circle × ℝ} (hp : p.2 ∈ Ioo 0 S.width) :
    S.collar a p ∈ Seam.space A := by
  rcases p with ⟨p,r⟩
  obtain ⟨s,_,rfl⟩ := AddCircle.eq_coe_Ico p
  rw [S.collar_coe]
  exact S.sheet_inside _ _ hp

/-- 每一边界圆在原缝上的参数映射。单侧时为二倍映射。 -/
lemma collar_axis (a : S.Side) (s : ℝ) :
    S.collar a ((s:Circle),0) = run a.val.1.val.path (S.turns a.val.1 * s) := by
  rw [S.collar_coe,S.sheet_axis]

end System
end BKP.Tube
