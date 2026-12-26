import NeutralFrohlichActualNearestRadiusNullSeams

/-! On the full-measure regular physical configurations the exact
nearest-distance minimum and cap select a locally fixed branch.
The genuine coordinate-path derivative exists, with 1/4 bound
already proved from the actual Lipschitz inequality. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

lemma particle_coordinate_move_zero (X:ι→PhysSpace)(i:ι)(u:PhysSpace):
    particleCoordinateMove X i u 0=X := by
  funext j
  unfold particleCoordinateMove
  by_cases h:j=i <;> simp [h]

lemma particle_coordinate_move_smooth (X:ι→PhysSpace)(i j:ι)(u:PhysSpace):
    ContDiff ℝ 1 (fun t=>particleCoordinateMove X i u t j) := by
  unfold particleCoordinateMove
  by_cases hj:j=i
  · subst j
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne hj]
    fun_prop

lemma actual_moving_pair_continuous (X:ι→PhysSpace)(i j k:ι)(u:PhysSpace):
    Continuous (fun t=>dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)) :=
  (particle_coordinate_move_smooth X i j u).continuous.dist (particle_coordinate_move_smooth X i k u).continuous

lemma actual_moving_pair_differentiable_zero (X:ι→PhysSpace)(hX:Function.Injective X)
    (i j k:ι)(hjk:j≠k)(u:PhysSpace):
    DifferentiableAt ℝ (fun t=>dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)) 0 := by
  have h:ContDiff ℝ 1 (fun t=>particleCoordinateMove X i u t j-particleCoordinateMove X i u t k):=
    (particle_coordinate_move_smooth X i j u).sub (particle_coordinate_move_smooth X i k u)
  have h0:particleCoordinateMove X i u 0 j-particleCoordinateMove X i u 0 k≠0:=by
    rw [particle_coordinate_move_zero];exact sub_ne_zero.mpr (hX.ne hjk)
  simpa only [dist_eq_norm] using (h.differentiable le_rfl 0).norm ℝ h0

theorem actual_nearest_local_branch (X:ι→PhysSpace)
    (hTie:∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j))
    (i j:ι)(u:PhysSpace):
    ∃ k≠j,(fun t=>nearestSeparation (particleCoordinateMove X i u t) j)=ᶠ[𝓝 0]
      (fun t=>dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)) := by
  obtain ⟨k,hk,hNear⟩:=actual_nearest_exists X j
  let d (m:ι) (t:ℝ):ℝ:=dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t m)
  have hAll : ∀ᶠ t:ℝ in 𝓝 0,∀ m:ι,m≠j→d k t≤d m t := by
    apply eventually_all.mpr
    intro m
    by_cases hm:m=j
    · exact Eventually.of_forall fun _ h=>False.elim (h hm)
    by_cases hmk:m=k
    · exact Eventually.of_forall fun _ _=>by simp [hmk]
    have hle:dist (X j) (X k)≤dist (X j) (X m):=hNear ▸ actual_nearest_le_pair X j m hm
    have hne:dist (X j) (X k)≠dist (X j) (X m):=hTie j m k (Ne.symm hm) (Ne.symm hk) hmk
    have hlt:d k 0<d m 0:=by unfold d;rw [particle_coordinate_move_zero];exact lt_of_le_of_ne hle hne
    have h:= (actual_moving_pair_continuous X i j k u).continuousAt.eventually_lt
      (actual_moving_pair_continuous X i j m u).continuousAt hlt
    exact h.mono fun _ h _=>h.le
  refine ⟨k,hk,hAll.mono ?_⟩
  intro t ht
  change nearestSeparation (particleCoordinateMove X i u t) j=d k t
  refine le_antisymm (actual_nearest_le_pair _ j k hk) ?_
  obtain ⟨m,hm,hM⟩:=actual_nearest_exists (particleCoordinateMove X i u t) j
  rw [hM]
  exact ht m hm

theorem actual_radius_path_differentiable_regular (X:ι→PhysSpace)(hX:Function.Injective X)
    (hTie:∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j))
    (hCap:∀ i j:ι,i≠j→dist (X i) (X j)≠4*globalRadius c0 α)
    (i j:ι)(u:PhysSpace):
    DifferentiableAt ℝ (actualRadiusPath X i j u c0 α) 0 := by
  obtain ⟨k,hk,he⟩:=actual_nearest_local_branch X hTie i j u
  let d (t:ℝ):ℝ:=dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)/4
  have hd:DifferentiableAt ℝ d 0:=(actual_moving_pair_differentiable_zero X hX i j k hk.symm u).div_const _
  have hne:d 0≠globalRadius c0 α:=by
    unfold d
    rw [particle_coordinate_move_zero]
    intro h
    exact hCap j k hk.symm (by linarith only [h])
  have hEq : actualRadiusPath X i j u c0 α =ᶠ[𝓝 0] (fun t=>min (globalRadius c0 α) (d t)) :=
    he.mono (fun t h=>by
      change nearestSeparation (particleCoordinateMove X i u t) j=dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k) at h
      unfold actualRadiusPath localRadius d
      rw [h])
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hlt':∀ᶠ t in 𝓝 0,d t<globalRadius c0 α:=hd.continuousAt.eventually_lt continuousAt_const hlt
    have hE:actualRadiusPath X i j u c0 α =ᶠ[𝓝 0] d:=by
      filter_upwards [hEq,hlt'] with t he' ht
      rw [he',min_eq_right ht.le]
    exact hd.congr_of_eventuallyEq hE
  · have hgt':∀ᶠ t in 𝓝 0,globalRadius c0 α<d t:=continuousAt_const.eventually_lt hd.continuousAt hgt
    have hE:actualRadiusPath X i j u c0 α =ᶠ[𝓝 0] (fun _=>globalRadius c0 α):=by
      filter_upwards [hEq,hgt'] with t he' ht
      rw [he',min_eq_left ht.le]
    exact (differentiableAt_const (globalRadius c0 α) : DifferentiableAt ℝ (fun _:ℝ=>globalRadius c0 α) 0).congr_of_eventuallyEq hE

theorem actual_radius_paths_ae (c0 α:ℝ):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι, ∀ i j:ι,∀ l:Fin 3,
      HasDerivAt (actualRadiusPath X i j (physBasis l) c0 α)
        (deriv (actualRadiusPath X i j (physBasis l) c0 α) 0) 0 ∧
      |deriv (actualRadiusPath X i j (physBasis l) c0 α) 0|≤1/4 := by
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX i j l
  have hd:=(actual_radius_path_differentiable_regular X hX.1 hX.2.1 hX.2.2 i j (physBasis l)).hasDerivAt
  exact ⟨hd,actual_radius_basis_path_has_deriv_bound X i j l c0 α 0 _ hd⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_nearest_local_branch
#print axioms NeutralFrohlichGram.actual_radius_path_differentiable_regular
#print axioms NeutralFrohlichGram.actual_radius_paths_ae
