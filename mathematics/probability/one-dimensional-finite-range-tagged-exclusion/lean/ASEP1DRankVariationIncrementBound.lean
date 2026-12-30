import ASEP1DActualRankVariationFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem actualRankIncrement_variationBound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,|((actualOrderRank S a t-actualOrderRank S a s:ℤ):ℝ)|≤(actualRankJumpWeight S a s t abs:ℝ):=by
  filter_upwards [actualRankValidMeshSum_eventuallyExact S hS ρ hρ hρ1 p hp hpos s t hst,actualRankJumpWeight_mesh_eventuallyExact S hS ρ hρ hρ1 p hp s t hst] with a h1 h2
  have h3:=rankMeshValid_eventually S p hpos s t hst
  have H:∀ᶠn:ℕ in atTop,|((actualOrderRank S a t-actualOrderRank S a s:ℤ):ℝ)|≤(actualRankJumpWeight S a s t abs:ℝ):=by
    filter_upwards [h1,h2,h3] with n e1 e2 e3
    rw [←e1,←e2.1]
    simp only [actualRankValidMeshSum,e3,if_true,actualRankMeshSum,actualRankAbsMeshSum]
    exact Finset.abs_sum_le_sum_abs _ _
  exact H.exists.choose_spec
theorem actualRankMartingaleIncrement_variationBound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,|actualRankMartingale S p hp t a-actualRankMartingale S p hp s a|≤
      (actualRankJumpWeight S a s t abs:ℝ)+rankDriftBound S p*((t:ℝ)-(s:ℝ)):=by
  filter_upwards [actualRankIncrement_variationBound S hS ρ hρ hρ1 p hp hpos s t hst,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a h1 h2
  have H:=actualRankDriftIntegral_add S p hp a 0 s t
  have HB:=actualRankDriftIntegral_bound S p hp a s t
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at HB
  have E:actualRankMartingale S p hp t a-actualRankMartingale S p hp s a=((actualOrderRank S a t-actualOrderRank S a s:ℤ):ℝ)-actualRankDriftIntegral S p a s t:=by
    rw [h2 t,h2 s]
    push_cast
    linarith
  rw [E]
  exact (abs_sub _ _).trans (add_le_add h1 HB)
#print axioms actualRankIncrement_variationBound
#print axioms actualRankMartingaleIncrement_variationBound
end
end ASEP1D
