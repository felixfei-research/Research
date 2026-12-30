import ASEP1DPalmVacancyTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem ae_rightOccupied (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    ∀ᵐη ∂palmMeasure ρ hρ hρ1,∀k:ℤ,∃x≥k,η x=true:=by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  convert rightVacancyTailZero ρ hρ hρ1 k using 2
  ext η
  simp only [Set.mem_setOf_eq,not_exists,not_and]
  constructor
  · intro h x hx
    cases he:η x
    · rfl
    · exact False.elim (h x hx he)
  · intro h x hx he
    rw [h x hx] at he
    contradiction
theorem ae_leftOccupied (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    ∀ᵐη ∂palmMeasure ρ hρ hρ1,∀k:ℤ,∃x≤k,η x=true:=by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  convert leftVacancyTailZero ρ hρ hρ1 k using 2
  ext η
  simp only [Set.mem_setOf_eq,not_exists,not_and]
  constructor
  · intro h x hx
    cases he:η x
    · rfl
    · exact False.elim (h x hx he)
  · intro h x hx he
    rw [h x hx] at he
    contradiction
theorem actual_envAt_infinite (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,
       (∀k:ℤ,∃x≥k,envAt S a t x=true) ∧ (∀k:ℤ,∃x≤k,envAt S a t x=true):=by
  have h:(∀ᵐη ∂Measure.map (fun a=>envAt S a t) (pathLaw S ρ hρ hρ1 p hp),
          (∀k:ℤ,∃x≥k,η x=true) ∧ (∀k:ℤ,∃x≤k,η x=true)):=by
    rw [envAt_stationary S hS ρ hρ hρ1 p hp t]
    exact (ae_rightOccupied ρ hρ hρ1).and (ae_leftOccupied ρ hρ hρ1)
  exact ae_of_ae_map (envAt_measurable S t).aemeasurable h
#print axioms ae_rightOccupied
#print axioms ae_leftOccupied
#print axioms actual_envAt_infinite
end
end ASEP1D
