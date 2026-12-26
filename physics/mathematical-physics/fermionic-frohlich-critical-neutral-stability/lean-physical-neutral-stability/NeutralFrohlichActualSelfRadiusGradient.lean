import NeutralFrohlichActualNearestRadiusAEDerivative

/-! Actual squared norm of the self-coordinate radius gradient
is at most 1/16 (not three separate 1/4 bounds): on the regular
uncapped branch the gradient is the single unit separation divided
by four, and on the capped branch it is zero. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

lemma actual_norm_affine_derivative (w u:PhysSpace)(hw:w≠0):
    HasDerivAt (fun t:ℝ=>‖w+t • u‖) (⟪w,u⟫/‖w‖) 0 := by
  have hp:HasDerivAt (fun t:ℝ=>w+t • u) u 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add w
  have hn:=hp.norm_sq
  have hc:=hn.sqrt (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  convert hc using 1
  · ext t
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  · simp [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    field_simp [norm_ne_zero_iff.mpr hw]
    <;>ring

lemma actual_self_distance_deriv (X:ι→PhysSpace)(hX:Function.Injective X)
    (i k:ι)(hk:k≠i)(u:PhysSpace):
    HasDerivAt (fun t=>dist (particleCoordinateMove X i u t i) (particleCoordinateMove X i u t k))
      (⟪X i-X k,u⟫/‖X i-X k‖) 0 := by
  have h:=actual_norm_affine_derivative (X i-X k) u (sub_ne_zero.mpr (hX.ne hk.symm))
  convert h using 1
  ext t
  unfold particleCoordinateMove
  simp only [Function.update_self,Function.update_of_ne hk,dist_eq_norm]
  rw [show X i+t • u-X k=X i-X k+t • u by abel]

lemma actual_nearest_fixed_branch (X:ι→PhysSpace)
    (hTie:∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j))
    (i j k:ι)(hk:k≠j)(hNear:nearestSeparation X j=dist (X j) (X k))(u:PhysSpace):
    (fun t=>nearestSeparation (particleCoordinateMove X i u t) j)=ᶠ[𝓝 0]
      (fun t=>dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)) := by
  obtain ⟨m,hm,he⟩:=actual_nearest_local_branch X hTie i j u
  have hzero:=he.eq_of_nhds
  change nearestSeparation (particleCoordinateMove X i u 0) j=
    dist (particleCoordinateMove X i u 0 j) (particleCoordinateMove X i u 0 m) at hzero
  rw [particle_coordinate_move_zero] at hzero
  have hmk:m=k:=by
    by_contra h
    exact hTie j k m hk.symm hm.symm (Ne.symm h) (hzero.symm.trans hNear)
  simpa [hmk] using he

theorem actual_self_radius_gradient_sq_regular (X:ι→PhysSpace)(hX:Function.Injective X)
    (hTie:∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j))
    (hCap:∀ i j:ι,i≠j→dist (X i) (X j)≠4*globalRadius c0 α) (i:ι):
    (∑ l:Fin 3,(deriv (actualRadiusPath X i i (physBasis l) c0 α) 0)^2)≤1/16 := by
  obtain ⟨k,hk,hNear⟩:=actual_nearest_exists X i
  have hne:dist (X i) (X k)/4≠globalRadius c0 α:=by
    intro h
    exact hCap i k hk.symm (by linarith)
  let w:=X i-X k
  have hw:‖w‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hX.ne hk.symm))
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hDer(l:Fin 3):deriv (actualRadiusPath X i i (physBasis l) c0 α) 0=
        ⟪w,physBasis l⟫/‖w‖/4 := by
      let d (t:ℝ):=dist (particleCoordinateMove X i (physBasis l) t i) (particleCoordinateMove X i (physBasis l) t k)/4
      have hd:HasDerivAt d (⟪w,physBasis l⟫/‖w‖/4) 0:=(actual_self_distance_deriv X hX i k hk (physBasis l)).div_const _
      have hEq:actualRadiusPath X i i (physBasis l) c0 α=ᶠ[𝓝 0](fun t=>min (globalRadius c0 α) (d t)):=
        (actual_nearest_fixed_branch X hTie i i k hk hNear (physBasis l)).mono fun t h=>by
          change nearestSeparation (particleCoordinateMove X i (physBasis l) t) i=
            dist (particleCoordinateMove X i (physBasis l) t i) (particleCoordinateMove X i (physBasis l) t k) at h
          unfold actualRadiusPath localRadius d;rw [h]
      have hlt':d 0<globalRadius c0 α:=by unfold d;rw [particle_coordinate_move_zero];exact hlt
      have hE:actualRadiusPath X i i (physBasis l) c0 α=ᶠ[𝓝 0]d:=by
        filter_upwards [hEq,hd.continuousAt.eventually_lt continuousAt_const hlt'] with t ht1 ht2
        rw [ht1,min_eq_right ht2.le]
      exact (hd.congr_of_eventuallyEq hE).deriv
    have hDer'(l:Fin 3):deriv (actualRadiusPath X i i (physBasis l) c0 α) 0=
        ⟪physBasis l,w⟫/‖w‖/4 := (hDer l).trans (by rw [real_inner_comm w (physBasis l)])
    simp_rw [hDer']
    have hE(l:Fin 3):(⟪physBasis l,w⟫/‖w‖/4)^2=(1/(16*‖w‖^2))*⟪physBasis l,w⟫^2:=by
      field_simp [hw];ring
    simp_rw [hE,←Finset.mul_sum,physBasis_sum_inner_sq]
    field_simp [hw] <;> norm_num
  · have hDer(l:Fin 3):deriv (actualRadiusPath X i i (physBasis l) c0 α) 0=0 := by
      let d (t:ℝ):=dist (particleCoordinateMove X i (physBasis l) t i) (particleCoordinateMove X i (physBasis l) t k)/4
      have hd:Continuous d:=(actual_moving_pair_continuous X i i k (physBasis l)).div_const _
      have hEq:actualRadiusPath X i i (physBasis l) c0 α=ᶠ[𝓝 0](fun t=>min (globalRadius c0 α) (d t)):=
        (actual_nearest_fixed_branch X hTie i i k hk hNear (physBasis l)).mono fun t h=>by
          change nearestSeparation (particleCoordinateMove X i (physBasis l) t) i=
            dist (particleCoordinateMove X i (physBasis l) t i) (particleCoordinateMove X i (physBasis l) t k) at h
          unfold actualRadiusPath localRadius d;rw [h]
      have hgt':globalRadius c0 α<d 0:=by unfold d;rw [particle_coordinate_move_zero];exact hgt
      have hE:actualRadiusPath X i i (physBasis l) c0 α=ᶠ[𝓝 0](fun _=>globalRadius c0 α):=by
        filter_upwards [hEq,continuousAt_const.eventually_lt hd.continuousAt hgt'] with t ht1 ht2
        rw [ht1,min_eq_left ht2.le]
      exact ((hasDerivAt_const (0:ℝ) (globalRadius c0 α)).congr_of_eventuallyEq hE).deriv
    simp [hDer]

theorem actual_self_radius_gradient_sq_ae (c0 α:ℝ):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,∀ i:ι,
      (∑ l:Fin 3,(deriv (actualRadiusPath X i i (physBasis l) c0 α) 0)^2)≤1/16 := by
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX i
  exact actual_self_radius_gradient_sq_regular X hX.1 hX.2.1 hX.2.2 i

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_norm_affine_derivative
#print axioms NeutralFrohlichGram.actual_self_radius_gradient_sq_regular
#print axioms NeutralFrohlichGram.actual_self_radius_gradient_sq_ae
