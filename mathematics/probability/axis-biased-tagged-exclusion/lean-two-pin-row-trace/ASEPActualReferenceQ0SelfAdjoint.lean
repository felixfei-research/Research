import ASEPActualReferenceQ0Positive
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceQ0Operator_selfAdjoint (n:ℕ):IsSelfAdjoint (actualReferenceQ0Operator n):=by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (actualReferenceQ0Vec n f) g=inner ℂ f (actualReferenceQ0Vec n g)
  rw [actualReferenceQ0Inner_selfadjoint n f g]
  exact (inner_conj_symm (actualReferenceQ0Vec n f) g).symm

theorem actualReferenceQ0Operator_positive (n:ℕ) (f:FiberPairLp):
    0≤(inner ℂ f ((actualReferenceQ0Operator n) f)).re:=actualReferenceQ0Inner_nonneg n f

theorem actualReferenceQ0Operator_energy (n:ℕ) (f:FiberPairLp):
    2*(inner ℂ f ((actualReferenceQ0Operator n) f)).re=(complexExchangeEnergy n f).toReal:=actualReferenceQ0Inner_energy n f

#print axioms actualReferenceQ0Operator_selfAdjoint
#print axioms actualReferenceQ0Operator_positive
#print axioms actualReferenceQ0Operator_energy
end
end ASEPTwoPin
