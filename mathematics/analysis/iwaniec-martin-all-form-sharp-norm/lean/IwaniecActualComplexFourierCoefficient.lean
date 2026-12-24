import IwaniecActualFourierHodgeAction
import Mathlib.Analysis.Fourier.FourierTransform

/-! Direct connection of the actual real cosine/sine Fourier integrals
to the original complex exponential Fourier coefficient, with true
Lebesgue integration and no formal identification assumption. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology Real Complex
open scoped RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d

def actualComplexFourierCoefficient (f : (d→ℝ)→U) (ξ : d→ℝ) (S : Finset d) : ℂ :=
  ∫ x,Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I)*(f x S:ℂ)

theorem actual_complex_exp_trig (θ : ℝ) :
    Complex.exp (-↑θ*Complex.I)= (Real.cos θ:ℂ)-(Real.sin θ:ℂ)*Complex.I := by
  rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  simp [sub_eq_add_neg]

theorem actual_Fourier_coefficient_integral
    (F : C(d→ℝ,U)) (w : (d→ℝ)→ℝ) (c : ℝ) (hc : 0≤c)
    (hF : ActualCubeSupport c F) (hw : Continuous w) (S : Finset d) :
    (∫ x,((w x*(F x S)):ℝ):ℂ)=
      ((∫ x,w x • F x) S:ℂ) := by
  let L : U→L[ℝ]ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj S)
  have hI := actual_cube_support_weight_integrable F w c hc hF hw
  have h := L.integral_comp_comm hI
  change (∫ x,((w x • F x) S:ℂ))=((∫ x,w x • F x) S:ℂ) at h
  simpa [PiLp.smul_apply,smul_eq_mul] using h

theorem actual_complex_Fourier_cos_sin (F : C(d→ℝ,U)) (ξ : d→ℝ) (c : ℝ) (hc : 0≤c)
    (hF : ActualCubeSupport c F) (S : Finset d) :
    actualComplexFourierCoefficient F ξ S=
      (actualFourierCos F ξ S:ℂ)-Complex.I*(actualFourierSin F ξ S:ℂ) := by
  have hC : Continuous (fun x : d→ℝ=>Real.cos (actualFourierPhase ξ x)) :=
    Real.continuous_cos.comp (actual_Fourier_phase_continuous ξ)
  have hS : Continuous (fun x : d→ℝ=>Real.sin (actualFourierPhase ξ x)) :=
    Real.continuous_sin.comp (actual_Fourier_phase_continuous ξ)
  let L : U→L[ℝ]ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj S)
  have hCI := L.integrable_comp (actual_cube_support_weight_integrable F _ c hc hF hC)
  have hSI := L.integrable_comp (actual_cube_support_weight_integrable F _ c hc hF hS)
  have hC' : Integrable (fun x : d→ℝ=>((Real.cos (actualFourierPhase ξ x)*F x S:ℝ):ℂ)) := by
    exact hCI
  have hS' : Integrable (fun x : d→ℝ=>((Real.sin (actualFourierPhase ξ x)*F x S:ℝ):ℂ)) := by
    exact hSI
  have hEq (x : d→ℝ) :
      Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I)*(F x S:ℂ)=
      ((Real.cos (actualFourierPhase ξ x)*F x S:ℝ):ℂ)-
        Complex.I*((Real.sin (actualFourierPhase ξ x)*F x S:ℝ):ℂ) := by
    rw [actual_complex_exp_trig]
    push_cast
    ring
  unfold actualComplexFourierCoefficient actualFourierCos actualFourierSin
  simp_rw [hEq]
  rw [integral_sub hC' (hS'.const_mul Complex.I),integral_const_mul,
    actual_Fourier_coefficient_integral F _ c hc hF hC S,
    actual_Fourier_coefficient_integral F _ c hc hF hS S]

#print axioms IwaniecMartin.actual_complex_exp_trig
#print axioms IwaniecMartin.actual_Fourier_coefficient_integral
#print axioms IwaniecMartin.actual_complex_Fourier_cos_sin
end IwaniecMartin
