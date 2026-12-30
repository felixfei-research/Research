import IwaniecActualHodgeRealCoefficientOperators
import IwaniecActualHodgeOriginalMultiplier
set_option maxHeartbeats 3300000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable (m:ℕ)
local notation "I" => Fin (m+2)
local notation "W" => ActualComplexExteriorSpace I
local notation "U" => ActualExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
variable (p:ℝ≥0∞) [Fact (1≤p)] (hp:1<p) (hpt:p≠⊤)
local notation "L" => Lp W p (volume:Measure V)
local notation "RL" => Lp U p (volume:Measure V)
local notation "T" => actualHodgeLpCanonical m p hp hpt
local notation "hT" => actual_Hodge_canonical_agreement m p hp hpt

theorem actual_Hodge_canonical_complex_degree_zero (f:actualComplexDegreeLp (n:=m+1) p 0) :
    actualCanonicalComplexDegree m p hp hpt 0 f= -f := by
  apply Subtype.ext
  change T f.1= -f.1
  exact actual_Hodge_Lp_degree_zero_of_agreement p hpt T hT _
    ((actual_complex_degree_Lp_mem_iff (n:=m+1) p 0 f.1).mp f.property)

theorem actual_Hodge_canonical_complex_degree_top (f:actualComplexDegreeLp (n:=m+1) p (m+2)) :
    actualCanonicalComplexDegree m p hp hpt (m+2) f=f := by
  apply Subtype.ext
  change T f.1=f.1
  exact actual_Hodge_Lp_degree_top_of_agreement p hpt T hT _
    ((actual_complex_degree_Lp_mem_iff (n:=m+1) p (m+2) f.1).mp f.property)

theorem actual_Hodge_canonical_real_coefficient_degree_zero (f:actualRealCoefficientDegreeLp (n:=m+1) p 0) :
    actualCanonicalRealCoefficientDegree m p hp hpt 0 f= -f := by
  apply Subtype.ext
  apply (actualRealLpEmbed (n:=m+1) p).injective
  change actualRealLpEmbed p (actualCanonicalRealCoefficientDegree m p hp hpt 0 f).1=actualRealLpEmbed p (-f.1)
  rw [actual_Hodge_real_degree_embedding_action,map_neg]
  have hD:actualRealLpEmbed p f.1∈actualRealDegreeLp p 0:=f.property
  exact actual_Hodge_Lp_degree_zero_of_agreement p hpt T hT _
    ((actual_real_degree_Lp_mem_iff (n:=m+1) p 0 _).mp hD).1

theorem actual_Hodge_canonical_real_coefficient_degree_top (f:actualRealCoefficientDegreeLp (n:=m+1) p (m+2)) :
    actualCanonicalRealCoefficientDegree m p hp hpt (m+2) f=f := by
  apply Subtype.ext
  apply (actualRealLpEmbed (n:=m+1) p).injective
  rw [actual_Hodge_real_degree_embedding_action]
  have hD:actualRealLpEmbed p f.1∈actualRealDegreeLp p (m+2):=f.property
  exact actual_Hodge_Lp_degree_top_of_agreement p hpt T hT _
    ((actual_real_degree_Lp_mem_iff (n:=m+1) p (m+2) _).mp hD).1

theorem actual_Hodge_canonical_L2_original_fourier_action (f:Lp W 2 (volume:Measure V)) :
    ∀ᵐ ξ:V ∂volume, actualL2Fourier (actualHodgeLpCanonical m 2 (by norm_num) (by simp) f) ξ=
      (2*(‖ξ‖^2)⁻¹:ℝ) • actualComplexFrequencyWedge ξ.ofLp
        (actualComplexFrequencyContraction ξ.ofLp (actualL2Fourier f ξ))-actualL2Fourier f ξ := by
  letI:InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W
  rw [actual_Hodge_canonical_L2]
  have hN:∀ᵐ ξ:V ∂volume,ξ≠0:=by rw [ae_iff];simpa using (measure_singleton (0:V) (μ:=volume))
  filter_upwards [actual_hodge_L2_frequency_action f,hN] with ξ h1 h2
  rw [h1,actual_Hodge_original_exact_minus_coexact_multiplier ξ h2]

#print axioms IwaniecMartin.actual_Hodge_canonical_complex_degree_zero
#print axioms IwaniecMartin.actual_Hodge_canonical_complex_degree_top
#print axioms IwaniecMartin.actual_Hodge_canonical_real_coefficient_degree_zero
#print axioms IwaniecMartin.actual_Hodge_canonical_real_coefficient_degree_top
#print axioms IwaniecMartin.actual_Hodge_canonical_L2_original_fourier_action
end IwaniecMartin
