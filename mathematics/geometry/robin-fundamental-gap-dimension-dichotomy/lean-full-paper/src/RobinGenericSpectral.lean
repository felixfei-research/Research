import EndoMassTrialCut
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
set_option maxHeartbeats 1000000

def compactEigenPrefix (J : H→L[ℝ]F) (hJ : Function.Injective J)
    (hC : EndoSequentialCompactLinear J) (hI : ¬FiniteDimensional ℝ H) (N : ℕ) :
    EndoEigenPrefix J N := Classical.choice (endo_eigen_prefix_nonempty J hJ hC hI N)

theorem prefix_mu_le_one {J : H→L[ℝ]F} (hn : ∀ x,‖J x‖^2≤‖x‖^2)
    {N : ℕ} (P : EndoEigenPrefix J N) (i : Fin N) :
    P.μ i≤1 := by
  have H:=hn (P.v i)
  rw [endo_gram_eigen_mass _ (P.eigen i),P.orthonormal.norm_eq_one i] at H
  simpa using H

theorem prefix_energy_trial_iff {J : H→L[ℝ]F}
    (k : ℕ) (P : EndoEigenPrefix J (k+1)) {E : ℝ} (hE : 0≤E) :
    EndoMassTrial J E (k+1) ↔ (P.μ (Fin.last k))⁻¹-1≤E := by
  have hp := P.pos (Fin.last k)
  have hE1 : 0<1+E := by linarith
  have hconv : (1+E)⁻¹≤P.μ (Fin.last k) ↔ (P.μ (Fin.last k))⁻¹-1≤E := by
    rw [sub_le_iff_le_add,add_comm E 1,←inv_le_comm₀ hp hE1]
  rw [←hconv]
  constructor
  · intro h
    let w : Fin k→H := fun i=>P.v i.castSucc
    obtain ⟨x,hx,hR,hL⟩:=endo_mass_trial_residual hE (Nat.lt_succ_self k) w h
    have hO : ∀ j : Fin (k+1), j<Fin.last k→⟪P.v j,x⟫_ℝ=0 := by
      intro j hj
      have hj' : j.val<k := hj
      have H:=(endo_residual_mem w x).1 hR ⟨j.val,hj'⟩
      simpa [w] using H
    exact le_of_mul_le_mul_right (hL.trans (P.maximal (Fin.last k) x hO))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  · intro h
    exact endo_eigs_mass_trial P hE (fun i=>h.trans (endo_eigen_prefix_antitone P (Fin.le_last i)))

#print axioms compactEigenPrefix
#print axioms prefix_energy_trial_iff
end RobinFull
