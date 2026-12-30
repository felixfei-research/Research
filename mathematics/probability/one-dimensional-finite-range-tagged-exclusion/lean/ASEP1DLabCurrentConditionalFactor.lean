import ASEP1DLabMixtureStationaryPairLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labConstantTrajectory (η:ℤ→Bool) : LabTrajectory := fun _=>η

theorem labConstantTrajectory_measurable (S:Finset ℤ) (s:NNReal):
    @Measurable _ LabTrajectory _ (labCurrentSigma S s) labConstantTrajectory := by
  intro A hA
  obtain ⟨B,hB,hBA⟩ := hA
  rw [←hBA]
  simpa [labConstantTrajectory] using hB

theorem labCurrent_factor (S:Finset ℤ) (s:NNReal) (c:LabTrajectory→ℝ)
    (hc:@Measurable _ _ (labCurrentSigma S s) _ c):
    Measurable (c ∘ labConstantTrajectory) ∧ ∀a:LabTrajectory, c a=(c ∘ labConstantTrajectory) (a s) := by
  constructor
  · exact hc.comp (labConstantTrajectory_measurable S s)
  · intro a
    have hA:=hc (measurableSet_singleton (c a))
    obtain ⟨B,hB,hBA⟩ := hA
    have h1: a s∈B := by
      change a∈(fun x:LabTrajectory=>x s) ⁻¹' B
      rw [hBA]
      simp
    have H:(labConstantTrajectory (a s))∈c ⁻¹' {c a}:=by
      rw [←hBA]
      exact h1
    simpa [Function.comp_def,eq_comm] using H
#print axioms labConstantTrajectory_measurable
#print axioms labCurrent_factor
end
end ASEP1D
