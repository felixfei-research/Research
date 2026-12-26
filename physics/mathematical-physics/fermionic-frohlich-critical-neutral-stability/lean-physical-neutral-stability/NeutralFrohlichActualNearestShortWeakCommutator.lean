import NeutralFrohlichActualMovingShortWeakPairing
import NeutralFrohlichActualMovingNearestRadiusScalar

/-! Actual a.e. moving nearest-radius short weak differentiation.
The sum of directional derivatives is minus the physical s
pairing plus the regular radius-derivative correction.
No assertion of a strong spatial derivative of singular h. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem actual_radius_path_differentiable_near_regular (X:ι→PhysSpace)(hX:Function.Injective X)
    (c0 α:ℝ)(hTie:∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j))
    (hCap:∀ i j:ι,i≠j→dist (X i) (X j)≠4*globalRadius c0 α)
    (i j:ι)(u:PhysSpace):
    ∃ ε>0,∀ t∈ball (0:ℝ) ε,HasDerivAt (actualRadiusPath X i j u c0 α)
      (deriv (actualRadiusPath X i j u c0 α) t) t ∧
      |deriv (actualRadiusPath X i j u c0 α) t|≤‖u‖/4 := by
  obtain ⟨k,hk,he⟩:=actual_nearest_local_branch X hTie i j u
  let w(t:ℝ):=particleCoordinateMove X i u t j-particleCoordinateMove X i u t k
  let d(t:ℝ):=dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k)/4
  have hw:ContDiff ℝ 1 w:=(particle_coordinate_move_smooth X i j u).sub
    (particle_coordinate_move_smooth X i k u)
  have hn:w 0≠0:=by unfold w;rw [particle_coordinate_move_zero];exact sub_ne_zero.mpr (hX.ne hk.symm)
  have hwn:∀ᶠ t in 𝓝 (0:ℝ),w t≠0 := by
    have h:({0}:Set PhysSpace)ᶜ∈𝓝 (w 0):=isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hn)
    simpa using hw.continuous.continuousAt h
  have hd0:DifferentiableAt ℝ d 0:=(actual_moving_pair_differentiable_zero X hX i j k hk.symm u).div_const _
  have hne:d 0≠globalRadius c0 α:=by
    unfold d;rw [particle_coordinate_move_zero]
    intro h;exact hCap j k hk.symm (by linarith only [h])
  have hEq:actualRadiusPath X i j u c0 α=ᶠ[𝓝 0](fun t=>min (globalRadius c0 α) (d t)):=by
    filter_upwards [he] with t h
    change nearestSeparation (particleCoordinateMove X i u t) j=
      dist (particleCoordinateMove X i u t j) (particleCoordinateMove X i u t k) at h
    unfold actualRadiusPath localRadius d;rw [h]
  have hDiff:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ (actualRadiusPath X i j u c0 α) t := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have he':actualRadiusPath X i j u c0 α=ᶠ[𝓝 0]d:=by
        filter_upwards [hEq,hd0.continuousAt.eventually_lt continuousAt_const hlt] with t ht ht'
        rw [ht,min_eq_right ht'.le]
      filter_upwards [he'.eventuallyEq_nhds,hwn] with t ht hn
      have hd:DifferentiableAt ℝ d t:=by
        simpa only [d,w,dist_eq_norm] using ((hw.differentiable le_rfl t).norm ℝ hn).div_const (4:ℝ)
      exact hd.congr_of_eventuallyEq ht
    · have he':actualRadiusPath X i j u c0 α=ᶠ[𝓝 0](fun _=>globalRadius c0 α):=by
        filter_upwards [hEq,continuousAt_const.eventually_lt hd0.continuousAt hgt] with t ht ht'
        rw [ht,min_eq_left ht'.le]
      filter_upwards [he'.eventuallyEq_nhds] with t ht
      exact (differentiableAt_const _ : DifferentiableAt ℝ (fun _:ℝ=>globalRadius c0 α) t).congr_of_eventuallyEq ht
  obtain ⟨ε,hε,h⟩:=Metric.eventually_nhds_iff.mp hDiff
  refine ⟨ε,hε,?_⟩
  intro t ht
  have hd:HasDerivAt (actualRadiusPath X i j u c0 α)
      (deriv (actualRadiusPath X i j u c0 α) t) t:=(h (mem_ball.mp ht)).hasDerivAt
  exact ⟨hd,actual_radius_path_has_deriv_bound X i j u c0 α t _ hd⟩

theorem actual_particle_short_self_weak_pairing_regular (X:ι→PhysSpace)(hX:Function.Injective X)
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α)
    (hTie:∀ i j k:ι,i≠j→i≠k→j≠k→dist (X i) (X k)≠dist (X i) (X j))
    (hCap:∀ i j:ι,i≠j→dist (X i) (X j)≠4*globalRadius c0 α)
    (i:ι)(l:Fin 3)(φ:PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ):
    let R:=localRadius c0 α (nearestSeparation X i)
    let r:=actualRadiusPath X i i (physBasis l) c0 α
    let g:=actualParticleRadiusDerivative X c0 α i i l
    HasDerivAt
      (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (particleCoordinateMove X i (physBasis l) t i) y*φ y)
      ((∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) (X i) y*fderiv ℝ φ y (physBasis l))+
        g*(∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) (X i) y*φ y)) 0 := by
  dsimp only
  obtain ⟨ε,hε,h⟩:=actual_radius_path_differentiable_near_regular X hX c0 α hTie hCap i i (physBasis l)
  have hR:=actual_short_frame_radius_pos X hX c0 α hc0 hα i
  have hr0:=actual_radius_path_zero X i i (physBasis l) c0 α
  have H:=actual_moving_short_weak_pairing l φ hφ hc (X i) (physBasis l)
    (actualRadiusPath X i i (physBasis l) c0 α) (deriv (actualRadiusPath X i i (physBasis l) c0 α))
    ε (‖physBasis l‖/4) hε (by positivity) (fun t ht=>(h t ht).1) (fun t ht=>(h t ht).2)
    (by simpa [hr0] using hR)
  simpa only [hr0,actualParticleRadiusDerivative,particleCoordinateMove,Function.update_self] using H

theorem actual_particle_short_commutator_weak_ae (c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,∀ i:ι,∀ (φ:PhysSpace→ℝ),
      ContDiff ℝ 1 φ→HasCompactSupport φ→
      let R:=localRadius c0 α (nearestSeparation X i)
      let r(l:Fin 3):=actualRadiusPath X i i (physBasis l) c0 α
      let g(l:Fin 3):=actualParticleRadiusDerivative X c0 α i i l
      let F(l:Fin 3)(t:ℝ):=∫ y,scaledShortProfile (r l t) (r l t)⁻¹ (fixedRadialH l)
        (particleCoordinateMove X i (physBasis l) t i) y*φ y
      (∑ l:Fin 3,deriv (F l) 0)=
        -(∫ y,φ y*scaledShortProfile R ((R⁻¹)^2) fixedRadialShort (X i) y)+
        ∑ l:Fin 3,g l*(∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) (X i) y*φ y) := by
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α] with X hX i φ hφ hc
  dsimp only
  let R:=localRadius c0 α (nearestSeparation X i)
  have hR:0<R:=actual_short_frame_radius_pos X hX.1 c0 α hc0 hα i
  have hWeak:=(actual_scaled_fixed_radial_weak_pairing R hR (X i) φ hφ).2.2
  have hDer(l:Fin 3):= (actual_particle_short_self_weak_pairing_regular X hX.1 c0 α hc0 hα
    hX.2.1 hX.2.2 i l φ hφ hc).deriv
  simp_rw [hDer,Finset.sum_add_distrib]
  dsimp only at hWeak
  linarith only [hWeak]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_radius_path_differentiable_near_regular
#print axioms NeutralFrohlichGram.actual_particle_short_self_weak_pairing_regular
#print axioms NeutralFrohlichGram.actual_particle_short_commutator_weak_ae
