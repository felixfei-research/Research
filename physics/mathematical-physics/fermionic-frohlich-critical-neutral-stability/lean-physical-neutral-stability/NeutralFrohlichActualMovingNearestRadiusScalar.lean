import NeutralFrohlichActualSelfRadiusGradient

/-! Specialize the moving-field derivative and frame inputs to the
literal capped nearest distances. The gradient and full scalar
commutator error hold for a.e. actual particle configuration, not
abstract radius paths. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def actualParticleRadiusDerivative (X:ι→PhysSpace)(c0 α:ℝ)(i j:ι)(l:Fin 3):ℝ :=
  deriv (actualRadiusPath X i j (physBasis l) c0 α) 0

lemma actual_radius_path_zero (X:ι→PhysSpace)(i j:ι)(u:PhysSpace)(c0 α:ℝ):
    actualRadiusPath X i j u c0 α 0=localRadius c0 α (nearestSeparation X j):=by
  unfold actualRadiusPath
  rw [particle_coordinate_move_zero]

lemma actual_moving_center_eq (X:ι→PhysSpace)(i j:ι)(l:Fin 3)(t:ℝ):
    movingCenter X i j l t=particleCoordinateMove X i (physBasis l) t j:=by
  unfold movingCenter particleCoordinateMove
  by_cases h:i=j
  · subst j
    simp
  · simp [h,Ne.symm h]

theorem actual_particle_moving_long_scalar_ae (c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,
    let R (j:ι):=localRadius c0 α (nearestSeparation X j)
    let H (i:ι)(l:Fin 3):=scaledShortProfile (R i) (R i)⁻¹ (fixedRadialH l) (X i)
    let Lpath(i:ι)(l:Fin 3)(y:PhysSpace)(t:ℝ):=
      ∑ j,scaledShortProfile (localRadius c0 α (nearestSeparation (particleCoordinateMove X i (physBasis l) t) j))
        (((localRadius c0 α (nearestSeparation (particleCoordinateMove X i (physBasis l) t) j))⁻¹)^2)
        fixedRadialLong (particleCoordinateMove X i (physBasis l) t j) y
    (∀ i l,Integrable (fun y=>H i l y*deriv (Lpath i l y) 0) volume) ∧
    |∑ i,∑ l:Fin 3,∫ y,H i l y*deriv (Lpath i l y) 0|≤
      fixedCommutatorScalarConst*(∑ i,(R i)⁻¹) := by
  filter_upwards [particleVolume_collision_free (ι:=ι),actual_radius_paths_ae (ι:=ι) c0 α] with X hX hpaths
  dsimp only
  let R (j:ι):=localRadius c0 α (nearestSeparation X j)
  let g(i j:ι)(l:Fin 3):=actualParticleRadiusDerivative X c0 α i j l
  let r(i:ι)(l:Fin 3)(j:ι):=actualRadiusPath X i j (physBasis l) c0 α
  have hR(j:ι):0<R j:=actual_short_frame_radius_pos X hX c0 α hc0 hα j
  have hdisj(i j:ι)(hij:i≠j):Disjoint (Metric.ball (X i) (R i)) (Metric.ball (X j) (R j)):=
    actual_moving_balls_pairwise_disjoint X c0 α hij
  have hr0(i:ι)(l:Fin 3)(j:ι):r i l j 0=R j:=actual_radius_path_zero X i j _ c0 α
  have hr(i:ι)(l:Fin 3)(j:ι):HasDerivAt (r i l j) (g i j l) 0:=(hpaths i j l).1
  have hg(i:ι)(l:Fin 3):|g i i l|≤1/4:=(hpaths i i l).2
  have h:=actual_moving_long_scalar_error X R hR hdisj r g hr0 hr hg
  dsimp only at h
  simp only [r,actualRadiusPath,actual_moving_center_eq] at h
  exact h

theorem actual_particle_radius_derivative_bounds_ae (c0 α:ℝ):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,
      (∀ i j l,|actualParticleRadiusDerivative X c0 α i j l|≤1/4) ∧
      (∀ i,(∑ l:Fin 3,(actualParticleRadiusDerivative X c0 α i i l)^2)≤1/16) := by
  filter_upwards [actual_radius_paths_ae (ι:=ι) c0 α,actual_self_radius_gradient_sq_ae (ι:=ι) c0 α] with X h1 h2
  exact ⟨fun i j l=>(h1 i j l).2,h2⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_particle_moving_long_scalar_ae
#print axioms NeutralFrohlichGram.actual_particle_radius_derivative_bounds_ae
