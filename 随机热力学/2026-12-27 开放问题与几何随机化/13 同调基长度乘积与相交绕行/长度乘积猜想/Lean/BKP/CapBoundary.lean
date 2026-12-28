module

public import BKP.CapBase
public import BKP.CoareaPolarDisk

/-!
# 闭帽与赤道

在实际粘合面中识别每个开帽的闭包、边界，以及边界点在其余帽外的性质。
底面回投在每一个赤道点从领圈方向连续。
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

theorem hat_sub (a : S.Side) :
    S.hat a ⊆ S.attach a '' Disc := image_mono (fun p h => (show rad p < 1 from h).le)

theorem closed_hat_sub (a : S.Side) :
    S.attach a '' Disc ⊆ (S.attach_chart a).target :=
  image_mono (fun _ h => S.patch_mem a h)

variable [T2Space S.Capped]

theorem hat_closure (a : S.Side) : closure (S.hat a) = S.attach a '' Disc := by
  apply Subset.antisymm
  · have hc : IsCompact Disc := Polar.compact_disk 1
    exact closure_minimal (S.hat_sub a)
      (hc.image_of_continuousOn ((S.attach_cont a).mono fun _ hp => S.patch_mem a hp)).isClosed
  rintro _ ⟨p,hp,rfl⟩
  rcases lt_or_eq_of_le (show rad p ≤ 1 from hp) with h|h
  · exact subset_closure ⟨p,h,rfl⟩
  have ha : Polar.pol 1 (angle p) = p := by rw [← h,pol_angle]
  have ht : Tendsto (fun r : ℝ => Polar.pol r (angle p)) (𝓝[<] 1) (𝓝 p) := by
    have hc : Continuous (fun r : ℝ => Polar.pol r (angle p)) := by unfold Polar.pol; fun_prop
    simpa only [ha] using (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1) (a := (1:ℝ))))
  have ha' := ((S.attach_cont a).continuousAt
    ((S.patch_open a).mem_nhds (S.patch_mem a hp))).tendsto.comp ht
  apply mem_closure_of_tendsto ha'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with r hr hr'
  exact ⟨Polar.pol r (angle p),show rad _ < 1 by rw [rad_pol hr'.le]; exact hr,rfl⟩

theorem hat_frontier (a : S.Side) :
    frontier (S.hat a) = S.attach a '' {p | rad p = 1} := by
  rw [(S.hat_open a).frontier_eq,S.hat_closure]
  apply Subset.antisymm
  · rintro _ ⟨⟨p,hp,rfl⟩,hn⟩
    change rad p ≤ 1 at hp
    exact ⟨p,show rad p = 1 from le_antisymm hp (le_of_not_gt (fun he => hn ⟨p,he,rfl⟩)),rfl⟩
  rintro _ ⟨p,hp,rfl⟩
  change rad p = 1 at hp
  refine ⟨⟨p,hp.le,rfl⟩,?_⟩
  rintro ⟨q,hq,he⟩
  have h := S.attach_inj _ (S.patch_mem _ ((show rad q < 1 from hq).le)) (S.patch_mem _ hp.le) he
  change rad q < 1 at hq
  exact (ne_of_lt hq) ((congrArg rad h).trans hp)

theorem hats_apart {a b : S.Side} (h : a ≠ b) :
    Disjoint (closure (S.hat a)) (closure (S.hat b)) := by
  rw [S.hat_closure,S.hat_closure]
  exact (S.chart_apart h).mono (S.closed_hat_sub a) (S.closed_hat_sub b)

theorem hat_base (a : S.Side) : frontier (S.hat a) ⊆ S.bottom := by
  rw [S.hat_frontier]
  rintro _ ⟨p,hp,rfl⟩
  change rad p = 1 at hp
  exact (S.bottom_at a (S.patch_mem a (le_of_eq hp))).mpr (ge_of_eq hp)

omit [T2Space S.Capped] in
theorem project_cont : ContinuousOn S.project S.bottom := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  cases x with
  | base u =>
    exact (S.put_open.continuousAt_iff (g:=S.project) (x:=u)).mp continuous_subtypeVal.continuousAt
  | disk a p =>
    have he := (S.disk_bottom a p).mp hx
    have hn := (S.ann_diffeo a (p := p.val) (by rw [he]; norm_num)
      (by simpa [he,height] using S.pos)).1.continuousAt
    let e := S.attach_chart a
    have ht : Capped.disk a p ∈ e.target := S.disk_target a p
    have hp : e.symm (.disk a p) = p.val := by
      rw [← S.attach_disk a p.val p.property]
      exact e.left_inv (S.patch_mem a p.property)
    apply (hn.comp_of_eq (e.continuousAt_symm ht) hp).congr
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    have hs := S.project_attach a (e.map_target hy)
    change S.project (e (e.symm y)) = _ at hs
    rw [e.right_inv hy] at hs
    exact hs.symm

end BKP.Tube.System
