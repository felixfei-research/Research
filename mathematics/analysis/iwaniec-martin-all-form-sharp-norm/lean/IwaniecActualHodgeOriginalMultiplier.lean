import IwaniecActualHodgeConjugationSymbol
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal BigOperators
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W

theorem actual_complex_frequency_CAR_full (ξ:I→ℝ) (z:W) :
    actualComplexFrequencyContraction ξ (actualComplexFrequencyWedge ξ z)+
    actualComplexFrequencyWedge ξ (actualComplexFrequencyContraction ξ z)=actualFrequencySquare ξ • z := by
  rw [←actual_complex_exterior_pair_reconstruct z]
  rw [actual_complex_frequency_wedge_pair,actual_complex_frequency_contraction_pair,actual_complex_frequency_contraction_pair,
    actual_complex_frequency_wedge_pair,actual_complex_exterior_pair_add,actual_frequency_CAR,actual_frequency_CAR]
  exact (actual_complex_exterior_pair_real_smul _ _ _).symm

theorem actual_Hodge_original_exact_minus_coexact_multiplier (ξ:V) (hξ:ξ≠0) (z:W) :
    actualHodgeFrequency ξ z=(2*(‖ξ‖^2)⁻¹:ℝ) •
      actualComplexFrequencyWedge ξ.ofLp (actualComplexFrequencyContraction ξ.ofLp z)-z := by
  let A:=actualComplexFrequencyWedge ξ.ofLp (actualComplexFrequencyContraction ξ.ofLp z)
  let B:=actualComplexFrequencyContraction ξ.ofLp (actualComplexFrequencyWedge ξ.ofLp z)
  have hCAR:B+A=‖ξ‖^2 • z := by
    rw [←actual_frequency_square_norm]
    exact actual_complex_frequency_CAR_full ξ.ofLp z
  have hS:‖ξ‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  have hB:B=‖ξ‖^2 • z-A:=eq_sub_of_add_eq hCAR
  rw [actualHodgeFrequency,actualLiteralComplexHodgeSymbol,actual_frequency_square_norm]
  change ((‖ξ‖^2)⁻¹:ℝ) • (A-B)=(2*(‖ξ‖^2)⁻¹:ℝ) • A-z
  rw [hB]
  have he:A-(‖ξ‖^2 • z-A)=(2:ℝ)•A-‖ξ‖^2•z := by rw [two_smul];abel
  rw [he,smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ hS,one_smul,mul_comm ((‖ξ‖^2)⁻¹:ℝ) 2]

#print axioms IwaniecMartin.actual_complex_frequency_CAR_full
#print axioms IwaniecMartin.actual_Hodge_original_exact_minus_coexact_multiplier
end IwaniecMartin
