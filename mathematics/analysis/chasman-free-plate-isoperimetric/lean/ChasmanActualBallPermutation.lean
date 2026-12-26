import ChasmanActualBallAffine

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 2500000

lemma actual_delta_perm {d:ℕ} (e:Equiv.Perm (Fin d)) (i j:Fin d):
    actualDelta (e i) (e j)=actualDelta i j:=by simp [actualDelta]

lemma actual_unit_perm {d:ℕ} (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i:Fin d):
    actualUnit (actualCoordinatePerm e x) (e i)=actualUnit x i:=by
  unfold actualUnit
  rw [actual_radius_perm,actual_perm_apply]

lemma actual_trial_perm {d:ℕ} (ρ:ℝ→ℝ) (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i:Fin d):
    actualRadialTrial ρ (actualCoordinatePerm e x) (e i)=actualRadialTrial ρ x i:=by
  simp [actualRadialTrial,actual_radius_perm,actual_unit_perm]

lemma actual_trial_gradient_perm {d:ℕ} (ρ A:ℝ→ℝ) (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i j:Fin d):
    actualTrialGradient ρ A (actualCoordinatePerm e x) (e i) (e j)=actualTrialGradient ρ A x i j:=by
  simp [actualTrialGradient,actual_radius_perm,actual_delta_perm,actual_unit_perm]

lemma actual_trial_hessian_perm {d:ℕ} (ρ A P:ℝ→ℝ) (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i j k:Fin d):
    actualTrialHessian ρ A P (actualCoordinatePerm e x) (e i) (e j) (e k)=actualTrialHessian ρ A P x i j k:=by
  simp [actualTrialHessian,actualTrialQ,actual_radius_perm,actual_delta_perm,actual_unit_perm]

theorem actual_plate_energy_perm {d:ℕ} (σ τ:ℝ) (ρ A P:ℝ→ℝ)
    (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i:Fin d):
    actualPlateTrialEnergy σ τ ρ A P (actualCoordinatePerm e x) (e i)=
      actualPlateTrialEnergy σ τ ρ A P x i:=by
  let z:=actualCoordinatePerm e x
  have hH:(∑ j:Fin d,∑ k:Fin d,(actualTrialHessian ρ A P z (e i) j k)^2)=
      ∑ j:Fin d,∑ k:Fin d,(actualTrialHessian ρ A P x i j k)^2:=by
    rw [← Equiv.sum_comp e (fun j=>∑ k:Fin d,(actualTrialHessian ρ A P z (e i) j k)^2)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Equiv.sum_comp e (fun k=>(actualTrialHessian ρ A P z (e i) (e j) k)^2)]
    simp only [z,actual_trial_hessian_perm]
  have hL:(∑ j:Fin d,actualTrialHessian ρ A P z (e i) j j)=
      ∑ j:Fin d,actualTrialHessian ρ A P x i j j:=by
    rw [← Equiv.sum_comp e (fun j=>actualTrialHessian ρ A P z (e i) j j)]
    simp only [z,actual_trial_hessian_perm]
  have hG:(∑ j:Fin d,(actualTrialGradient ρ A z (e i) j)^2)=
      ∑ j:Fin d,(actualTrialGradient ρ A x i j)^2:=by
    rw [← Equiv.sum_comp e (fun j=>(actualTrialGradient ρ A z (e i) j)^2)]
    simp only [z,actual_trial_gradient_perm]
  change actualPlateTrialEnergy σ τ ρ A P z (e i)=_
  unfold actualPlateTrialEnergy
  rw [hH,hL,hG]

theorem actual_plate_mass_perm {d:ℕ} (ρ:ℝ→ℝ)
    (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i:Fin d):
    actualPlateTrialMass ρ (actualCoordinatePerm e x) (e i)=actualPlateTrialMass ρ x i:=by
  simp [actualPlateTrialMass,actual_trial_perm]

/-- Each true coordinate trial has exactly the same ball form energy
by the actual Lebesgue coordinate symmetry. -/
theorem actual_ball_coordinate_energy_symmetry {d:ℕ} (σ τ:ℝ) (ρ A P:ℝ→ℝ) (i j:Fin d):
    (∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x i)=
      (∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x j):=by
  let e:=Equiv.swap i j
  have H:=actual_ball_integral_perm e (fun x=>actualPlateTrialEnergy σ τ ρ A P x j)
  have E(x:Fin d→ℝ):actualPlateTrialEnergy σ τ ρ A P (actualCoordinatePerm e x) j=
      actualPlateTrialEnergy σ τ ρ A P x i:=by
    simpa [e] using actual_plate_energy_perm σ τ ρ A P e x i
  simpa only [E] using H

theorem actual_ball_coordinate_mass_symmetry {d:ℕ} (ρ:ℝ→ℝ) (i j:Fin d):
    (∫ x in actualOriginBall d,actualPlateTrialMass ρ x i)=
      (∫ x in actualOriginBall d,actualPlateTrialMass ρ x j):=by
  let e:=Equiv.swap i j
  have H:=actual_ball_integral_perm e (fun x=>actualPlateTrialMass ρ x j)
  have E(x:Fin d→ℝ):actualPlateTrialMass ρ (actualCoordinatePerm e x) j=
      actualPlateTrialMass ρ x i:=by
    simpa [e] using actual_plate_mass_perm ρ e x i
  simpa only [E] using H

#print axioms actual_ball_coordinate_energy_symmetry
#print axioms actual_ball_coordinate_mass_symmetry
end
end ChasmanFreePlate
