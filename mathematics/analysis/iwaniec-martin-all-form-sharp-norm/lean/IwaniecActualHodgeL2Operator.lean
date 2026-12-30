import IwaniecActualL2FrequencyIsometry
import IwaniecActualSchwartzHodgeSymbol
import IwaniecActualComplexDegreeSymbol
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "H" => Lp W 2 (volume : Measure V)

def actualHodgeFrequency (ξ : V) : W→L[ℂ]W := actualLiteralComplexHodgeSymbol ξ.ofLp

theorem actual_hodge_frequency_measurable : Measurable (actualHodgeFrequency (n:=n)) := by
  have hW : Continuous (fun ξ:V=>actualComplexFrequencyWedge ξ.ofLp) := by
    unfold actualComplexFrequencyWedge
    exact continuous_finset_sum _ (fun i _=>(Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous).smul continuous_const)
  have hC : Continuous (fun ξ:V=>actualComplexFrequencyContraction ξ.ofLp) := by
    unfold actualComplexFrequencyContraction
    exact continuous_finset_sum _ (fun i _=>(Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous).smul continuous_const)
  have hSq : Continuous (fun ξ:V=>actualFrequencySquare ξ.ofLp) := by
    unfold actualFrequencySquare
    exact continuous_finset_sum _ (fun i _=>(EuclideanSpace.proj i).continuous.pow 2)
  unfold actualHodgeFrequency actualLiteralComplexHodgeSymbol
  exact (hSq.measurable.inv).smul ((hW.clm_comp hC).sub (hC.clm_comp hW)).measurable

theorem actual_hodge_frequency_stronglyMeasurable : AEStronglyMeasurable (actualHodgeFrequency (n:=n)) volume :=
  actual_hodge_frequency_measurable.aestronglyMeasurable

theorem actual_hodge_frequency_norm_ae : ∀ᵐ ξ : V ∂volume,∀ v:W,‖actualHodgeFrequency ξ v‖=‖v‖ := by
  have hn : ∀ᵐ ξ:V ∂volume,ξ≠0 := by rw [ae_iff]; simpa using (measure_singleton (0:V) (μ:=volume))
  filter_upwards [hn] with ξ hξ v
  have h' : ξ.ofLp≠0 := by intro h;apply hξ;exact WithLp.ofLp_injective 2 (show ξ.ofLp = (0:V).ofLp from h)
  rw [actualHodgeFrequency,actual_literal_complex_Hodge_symbol_eq,actual_complex_Hodge_symbol_norm _ h']

theorem actual_hodge_frequency_involution_ae : ∀ᵐ ξ : V ∂volume,∀ v:W,
    actualHodgeFrequency ξ (actualHodgeFrequency ξ v)=v := by
  have hn : ∀ᵐ ξ:V ∂volume,ξ≠0 := by rw [ae_iff]; simpa using (measure_singleton (0:V) (μ:=volume))
  filter_upwards [hn] with ξ hξ v
  have h' : ξ.ofLp≠0 := by intro h;apply hξ;exact WithLp.ofLp_injective 2 (show ξ.ofLp = (0:V).ofLp from h)
  rw [actualHodgeFrequency,actual_literal_complex_Hodge_symbol_eq,actual_literal_complex_Hodge_symbol_eq,
    actual_complex_Hodge_symbol_involution _ h']

def actualHodgeFrequencyL2 : H≃ₗᵢ[ℂ]H := actualFrequencyL2Equiv actualHodgeFrequency
    actual_hodge_frequency_stronglyMeasurable actual_hodge_frequency_norm_ae actual_hodge_frequency_involution_ae

def actualHodgeL2 : H≃ₗᵢ[ℂ]H := actualL2Fourier.trans (actualHodgeFrequencyL2.trans actualL2Fourier.symm)

theorem actual_hodge_L2_frequency_action (f : H) :
    (actualL2Fourier (actualHodgeL2 f))=ᵐ[volume] fun ξ=>actualHodgeFrequency ξ (actualL2Fourier f ξ) := by
  change (actualL2Fourier (actualL2Fourier.symm (actualHodgeFrequencyL2 (actualL2Fourier f))))=ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact actual_frequency_L2Map_ae actualHodgeFrequency actual_hodge_frequency_stronglyMeasurable actual_hodge_frequency_norm_ae _

theorem actual_hodge_L2_involution (f : H) : actualHodgeL2 (actualHodgeL2 f)=f := by
  apply actualL2Fourier.injective
  change actualL2Fourier (actualL2Fourier.symm (actualHodgeFrequencyL2 (actualL2Fourier
    (actualL2Fourier.symm (actualHodgeFrequencyL2 (actualL2Fourier f)))))) = actualL2Fourier f
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  exact actual_frequency_L2_involution actualHodgeFrequency actual_hodge_frequency_stronglyMeasurable actual_hodge_frequency_norm_ae actual_hodge_frequency_involution_ae _

#print axioms IwaniecMartin.actual_hodge_frequency_measurable
#print axioms IwaniecMartin.actual_hodge_frequency_norm_ae
#print axioms IwaniecMartin.actual_hodge_frequency_involution_ae
#print axioms IwaniecMartin.actualHodgeL2
#print axioms IwaniecMartin.actual_hodge_L2_frequency_action
#print axioms IwaniecMartin.actual_hodge_L2_involution
end IwaniecMartin
