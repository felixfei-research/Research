import RubinsteinDukeSurvivalEquilibrium

open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- Actual attained one-mark decay eigenvalue and both finite survival
inequalities used in the paper's spectral-gap limit (Eqs. (7) and (8)).
The two different starts are essential. The finite one-time kernel is
the normalized physical attempted-event Poisson law; a continuous-time
martingale, invariance principle and cubic sharp limit are not asserted. -/
theorem rd_actual_one_mark_survival_spectral_sandwich (n:ℕ)(d:ℝ)(hd:0<d):
    ∃ b:ℝ,0<b ∧ ValidMarkedEigenvalue n 1 d b ∧
      (∀ c,ValidMarkedEigenvalue n 1 d c→b≤c) ∧
      ∀ t:ℝ,0≤t → rdOneMarkMeanSurvival n d t≤Real.exp (-b*t) ∧
        ∃ p:RDOneMark n,Real.exp (-b*t)≤rdOneMarkSurvival n d t p:=by
  obtain ⟨_,b,_,hb,_,hEig,_,hMin,_,_,_⟩:=actual_finite_signed_gap_unconditional n d hd
  exact ⟨b,hb,hEig,hMin,fun t ht=>⟨rd_one_mark_equilibrium_survival_le_eigenmin n d t b hd ht hMin,
    rd_one_mark_worst_survival_ge_eigen n d t b hd.le ht hEig⟩⟩

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_one_mark_survival_spectral_sandwich
