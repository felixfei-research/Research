import NuclearContactActualCollinearGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/- The exact reference-normalized frequency expression, for each fixed order
with the same geometry in target and reference. No uniform-in-order physical
large-distance extraction is assumed or claimed. -/
namespace NuclearContactDispersion
noncomputable section
open Set MeasureTheory

abbrev positiveFrequencies : Measure ℝ := volume.restrict (Ioi 0)

structure HydrogenReferenceSpectrum where
  a : ℝ → ℝ
  measurable_a : Measurable a
  nonnegative_a : ∀ ω > 0, 0 ≤ a ω
  moment_integrable : ∀ n ≥ 2, Integrable (fun ω => (a ω)^n) positiveFrequencies
  moment_positive : ∀ n ≥ 2, 0 < ∫ ω, (a ω)^n ∂positiveFrequencies

def actualCycleMultiplier (m : ℕ) (t : Fin (m+2) → ℝ) : ℝ :=
  (-1:ℝ)^(m+3)*collinearCycleCoefficient m t/Real.pi

def actualCycleIntegrand (m : ℕ) (H : HydrogenReferenceSpectrum)
    (B : ℝ → ResponseTensor) (ω : ℝ) : ℝ :=
  (H.a ω)^(m+1)*actualCollinearTrace (m+2) (B ω)

def actualConnectedCoefficient (m : ℕ) (t : Fin (m+2) → ℝ)
    (H : HydrogenReferenceSpectrum) (B : ℝ → ResponseTensor) : ℝ :=
  actualCycleMultiplier m t*(∫ ω, actualCycleIntegrand m H B ω ∂positiveFrequencies)

def actualReferenceCoefficient (m : ℕ) (t : Fin (m+2) → ℝ)
    (H : HydrogenReferenceSpectrum) : ℝ :=
  actualCycleMultiplier m t*actualReferenceTrace (m+2)*
    (∫ ω, (H.a ω)^(m+2) ∂positiveFrequencies)

private theorem cycle_multiplier_ne_zero (m : ℕ) (t : Fin (m+2) → ℝ) (ht : Function.Injective t) :
    actualCycleMultiplier m t ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (collinear_cycle_coefficient_pos m t ht).ne')
    Real.pi_ne_zero

theorem actual_reference_coefficient_ne_zero (m : ℕ) (t : Fin (m+2) → ℝ)
    (ht : Function.Injective t) (H : HydrogenReferenceSpectrum) :
    actualReferenceCoefficient m t H ≠ 0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (cycle_multiplier_ne_zero m t ht)
      (abs_pos.1 (actual_reference_trace_calibration (n:=m+2) (by omega)).1)
  · exact (H.moment_positive (m+2) (by omega)).ne'

private theorem actual_cycle_integrand_domination (m : ℕ) (H : HydrogenReferenceSpectrum)
    {B : ℝ → ResponseTensor} {L : ℝ}
    (hB : ∀ᵐ ω ∂positiveFrequencies, ‖B ω‖ ≤ L*H.a ω) :
    ∀ᵐ ω ∂positiveFrequencies, ‖actualCycleIntegrand m H B ω‖ ≤
      (((5/3:ℝ)* |actualReferenceTrace (m+2)|)*L)*(H.a ω)^(m+2) := by
  filter_upwards [hB,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with ω hω hPos
  let K := (5/3:ℝ)* |actualReferenceTrace (m+2)|
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (abs_nonneg _)
  have ha := H.nonnegative_a ω hPos
  have htr : |actualCollinearTrace (m+2) (B ω)| ≤ K*(L*H.a ω) :=
    (actual_collinear_calibrated_trace_bound (n:=m+2) (by omega) (B ω)).trans
      (mul_le_mul_of_nonneg_left hω hK)
  calc
    _ = (H.a ω)^(m+1)* |actualCollinearTrace (m+2) (B ω)| := by
      rw [actualCycleIntegrand,norm_mul,Real.norm_eq_abs ((H.a ω)^(m+1)),
        Real.norm_eq_abs (actualCollinearTrace (m+2) (B ω)),abs_of_nonneg (pow_nonneg ha _)]
    _ ≤ (H.a ω)^(m+1)*(K*(L*H.a ω)) :=
      mul_le_mul_of_nonneg_left htr (pow_nonneg ha _)
    _ = _ := by
      have hPow : (H.a ω)^(m+2) = (H.a ω)^(m+1)*H.a ω := pow_succ _ _
      rw [hPow]
      unfold K
      ring

theorem actual_cycle_integrand_integrable (m : ℕ) (H : HydrogenReferenceSpectrum)
    {B : ℝ → ResponseTensor} {L : ℝ}
    (hMeas : AEMeasurable (fun ω => actualCollinearTrace (m+2) (B ω)) positiveFrequencies)
    (hB : ∀ᵐ ω ∂positiveFrequencies, ‖B ω‖ ≤ L*H.a ω) :
    Integrable (actualCycleIntegrand m H B) positiveFrequencies := by
  have hF : AEStronglyMeasurable (actualCycleIntegrand m H B) positiveFrequencies :=
    (((H.measurable_a.pow_const (m+1)).aemeasurable).mul hMeas).aestronglyMeasurable
  exact ((H.moment_integrable (m+2) (by omega)).const_mul
    (((5/3:ℝ)* |actualReferenceTrace (m+2)|)*L)).mono' hF (actual_cycle_integrand_domination m H hB)

private theorem actual_cycle_integral_bound (m : ℕ) (H : HydrogenReferenceSpectrum)
    {B : ℝ → ResponseTensor} {L : ℝ}
    (hMeas : AEMeasurable (fun ω => actualCollinearTrace (m+2) (B ω)) positiveFrequencies)
    (hB : ∀ᵐ ω ∂positiveFrequencies, ‖B ω‖ ≤ L*H.a ω) :
    |∫ ω, actualCycleIntegrand m H B ω ∂positiveFrequencies| ≤
      (((5/3:ℝ)* |actualReferenceTrace (m+2)|)*L)*(∫ ω, (H.a ω)^(m+2) ∂positiveFrequencies) := by
  let K := ((5/3:ℝ)* |actualReferenceTrace (m+2)|)*L
  have hFin := actual_cycle_integrand_integrable m H hMeas hB
  calc
    _ ≤ ∫ ω, ‖actualCycleIntegrand m H B ω‖ ∂positiveFrequencies := by
      simpa only [Real.norm_eq_abs (∫ ω, actualCycleIntegrand m H B ω ∂positiveFrequencies)] using
        norm_integral_le_integral_norm (f:=actualCycleIntegrand m H B) (μ:=positiveFrequencies)
    _ ≤ ∫ ω, K*(H.a ω)^(m+2) ∂positiveFrequencies :=
      integral_mono_ae hFin.norm ((H.moment_integrable (m+2) (by omega)).const_mul K)
        (actual_cycle_integrand_domination m H hB)
    _ = _ := integral_const_mul _ _

theorem actual_reference_normalized_coefficient_difference (m : ℕ) (t : Fin (m+2) → ℝ)
    (ht : Function.Injective t) (H : HydrogenReferenceSpectrum)
    {B₁ B₀ : ℝ → ResponseTensor} {L₁ L₀ η : ℝ}
    (hM₁ : AEMeasurable (fun ω => actualCollinearTrace (m+2) (B₁ ω)) positiveFrequencies)
    (hM₀ : AEMeasurable (fun ω => actualCollinearTrace (m+2) (B₀ ω)) positiveFrequencies)
    (hB₁ : ∀ᵐ ω ∂positiveFrequencies, ‖B₁ ω‖ ≤ L₁*H.a ω)
    (hB₀ : ∀ᵐ ω ∂positiveFrequencies, ‖B₀ ω‖ ≤ L₀*H.a ω)
    (hD : ∀ᵐ ω ∂positiveFrequencies, ‖B₁ ω-B₀ ω‖ ≤ η*H.a ω) :
    |actualConnectedCoefficient m t H B₁-actualConnectedCoefficient m t H B₀|/
        |actualReferenceCoefficient m t H| ≤ (5/3:ℝ)*η := by
  let B (ω : ℝ) := B₁ ω-B₀ ω
  have hBD : AEMeasurable (fun ω => actualCollinearTrace (m+2) (B ω)) positiveFrequencies := by
    simpa only [B,actual_collinear_trace_sub] using hM₁.sub hM₀
  have hD' : ∀ᵐ ω ∂positiveFrequencies, ‖B ω‖ ≤ η*H.a ω := hD
  have h₁ := actual_cycle_integrand_integrable m H hM₁ hB₁
  have h₀ := actual_cycle_integrand_integrable m H hM₀ hB₀
  have hEq : actualCycleIntegrand m H B =
      fun ω => actualCycleIntegrand m H B₁ ω-actualCycleIntegrand m H B₀ ω := by
    funext ω
    simp only [actualCycleIntegrand,B,actual_collinear_trace_sub,mul_sub]
  have hC : actualConnectedCoefficient m t H B₁-actualConnectedCoefficient m t H B₀ =
      actualConnectedCoefficient m t H B := by
    unfold actualConnectedCoefficient
    rw [hEq,integral_sub h₁ h₀,mul_sub]
  let J := ∫ ω, (H.a ω)^(m+2) ∂positiveFrequencies
  have hJ : 0 < J := H.moment_positive (m+2) (by omega)
  apply (div_le_iff₀ (abs_pos.2 (actual_reference_coefficient_ne_zero m t ht H))).2
  rw [hC]
  calc
    _ = |actualCycleMultiplier m t| * |∫ ω, actualCycleIntegrand m H B ω ∂positiveFrequencies| := by
      rw [actualConnectedCoefficient,abs_mul]
    _ ≤ |actualCycleMultiplier m t| * (((5/3:ℝ)* |actualReferenceTrace (m+2)|)*η*J) :=
      mul_le_mul_of_nonneg_left (actual_cycle_integral_bound m H hBD hD') (abs_nonneg _)
    _ = _ := by
      change |actualCycleMultiplier m t| * (((5/3:ℝ)* |actualReferenceTrace (m+2)|)*η*J) =
        (5/3:ℝ)*η* |actualCycleMultiplier m t*actualReferenceTrace (m+2)*J|
      rw [abs_mul,abs_mul,abs_of_nonneg hJ.le]
      ring

end
end NuclearContactDispersion

#print axioms NuclearContactDispersion.actual_reference_coefficient_ne_zero
#print axioms NuclearContactDispersion.actual_reference_normalized_coefficient_difference
