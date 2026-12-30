import IwaniecActualL2FourierNaturality
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "H" => Lp W 2 (volume:Measure V)

theorem actual_Hodge_L2_preserves_degree (k:ℕ) (f:H) (hf:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f x)) :
    ∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (actualHodgeL2 f x) := by
  apply (actual_L2_Fourier_degree_iff k (actualHodgeL2 f)).mp
  filter_upwards [actual_hodge_L2_frequency_action f,(actual_L2_Fourier_degree_iff k f).mpr hf] with x h1 h2
  rw [h1,actualHodgeFrequency]
  exact actual_literal_complex_Hodge_symbol_preserves_degree k x.ofLp _ h2

theorem actual_Hodge_L2_degree_zero (f:H) (hf:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree 0 (f x)) :
    actualHodgeL2 f= -f := by
  apply actualL2Fourier.injective
  rw [map_neg]
  apply Lp.ext
  have hn:∀ᵐ x:V ∂volume,x≠0 := by rw [ae_iff];simpa using (measure_singleton (0:V) (μ:=volume))
  filter_upwards [actual_hodge_L2_frequency_action f,(actual_L2_Fourier_degree_iff 0 f).mpr hf,
    Lp.coeFn_neg (actualL2Fourier f),hn] with x h1 h2 h3 hx
  have h':x.ofLp≠0 := by intro h;apply hx;exact WithLp.ofLp_injective 2 (show x.ofLp=(0:V).ofLp from h)
  rw [h1,h3,Pi.neg_apply,actualHodgeFrequency]
  exact actual_literal_complex_Hodge_degree_zero _ h' _ h2

theorem actual_Hodge_L2_degree_top (f:H) (hf:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree (n+1) (f x)) :
    actualHodgeL2 f=f := by
  apply actualL2Fourier.injective
  apply Lp.ext
  have hn:∀ᵐ x:V ∂volume,x≠0 := by rw [ae_iff];simpa using (measure_singleton (0:V) (μ:=volume))
  filter_upwards [actual_hodge_L2_frequency_action f,(actual_L2_Fourier_degree_iff (n+1) f).mpr hf,hn] with x h1 h2 hx
  have h':x.ofLp≠0 := by intro h;apply hx;exact WithLp.ofLp_injective 2 (show x.ofLp=(0:V).ofLp from h)
  rw [h1,actualHodgeFrequency]
  exact actual_literal_complex_Hodge_degree_top _ h' _ (by simpa using h2)

#print axioms IwaniecMartin.actual_Hodge_L2_preserves_degree
#print axioms IwaniecMartin.actual_Hodge_L2_degree_zero
#print axioms IwaniecMartin.actual_Hodge_L2_degree_top
end IwaniecMartin
