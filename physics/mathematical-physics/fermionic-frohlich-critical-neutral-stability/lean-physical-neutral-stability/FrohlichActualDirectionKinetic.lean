import FrohlichActualMultiscaleEnergy
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem actual_direction_energy_particle_kinetic (u:(κ→PhysSpace)→E)
    (hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(i:κ)(z:PhysSpace):
    actualDirectionEnergy u (particleProbeInsertion i z) ≤ ‖z‖^2*actualParticleKinetic u i:=by
  let b:=physBasis
  have hpoint(X:κ→PhysSpace):
      ‖actualDirectionDerivative u (particleProbeInsertion i z) X‖^2≤
        ‖z‖^2*(∑ j:Fin 3,‖actualParticlePartial u i (b j) X‖^2):=by
    let L:PhysSpace→L[ℝ]E:=(fderiv ℝ u X).comp (particleProbeInsertion i)
    have hsum : L z = ∑ j, b.repr z j • L (b j):=by
      conv_lhs => rw [←b.sum_repr z]
      rw [map_sum]
      simp only [map_smul]
    have H:=norm_sum_le Finset.univ (fun j=>b.repr z j • L (b j))
    rw [←hsum] at H
    simp only [norm_smul] at H
    have hcs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j=>‖b.repr z j‖) (fun j=>‖L (b j)‖)
    have hb:(∑ j,‖b.repr z j‖^2)=‖z‖^2:=by
      rw [←EuclideanSpace.norm_sq_eq,b.repr.norm_map]
    rw [hb] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans hcs
  have hi(j:Fin 3):Integrable (fun X=>‖actualParticlePartial u i (b j) X‖^2) (particleVolume κ):=
    actual_direction_sq_integrable u hu hc (particleProbeInsertion i (b j))
  have H:=integral_mono (actual_direction_sq_integrable u hu hc _) ((integrable_finset_sum _ (fun j _=>hi j)).const_mul (‖z‖^2)) hpoint
  unfold actualDirectionEnergy actualParticleKinetic
  rw [integral_const_mul,integral_finset_sum _ (fun j _=>hi j)] at H
  exact H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_direction_energy_particle_kinetic
