import IwaniecActualHodgeIntersectionAgreement
import IwaniecActualFourierL1L2Agreement
import IwaniecActualCoordinateFourierInversion
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I

theorem actual_Hodge_L2_fourier_pair (f g:V→W) (hf:Integrable f) (hg:Integrable g)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume)
    (hF:∀ ξ,𝓕 g ξ=actualHodgeFrequency ξ (𝓕 f ξ)) :
    actualHodgeL2 (hf2.toLp f)=hg2.toLp g := by
  apply actualL2Fourier.injective
  apply Lp.ext
  filter_upwards [actual_hodge_L2_frequency_action (hf2.toLp f),
    actual_L2_fourier_L1_intersection f hf hf2,actual_L2_fourier_L1_intersection g hg hg2] with ξ h1 h2 h3
  rw [h1,h2,h3,hF]

variable (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]

theorem actual_Hodge_Lp_fourier_pair (hp:2<p) (f g:V→W) (hf:Integrable f) (hg:Integrable g)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume)
    (hfp:MemLp f (ENNReal.ofReal p) volume) (hgp:MemLp g (ENNReal.ofReal p) volume)
    (hF:∀ ξ,𝓕 g ξ=actualHodgeFrequency ξ (𝓕 f ξ)) :
    actualHodgeLpUpper p hp (hfp.toLp f)=hgp.toLp g := by
  have hL2:=actual_Hodge_L2_fourier_pair f g hf hg hf2 hg2 hF
  have hA:=actual_Hodge_Lp_intersection_agreement p hp f hfp hf2
  rw [hL2] at hA
  apply Lp.ext
  exact hA.trans (hg2.coeFn_toLp.trans hgp.coeFn_toLp.symm)


#print axioms IwaniecMartin.actual_Hodge_L2_fourier_pair
#print axioms IwaniecMartin.actual_Hodge_Lp_fourier_pair
end IwaniecMartin
