import ASEP1DActualRankIntervalFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem actualRankDriftIntegral_timeLipschitz (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    LipschitzWith ⟨rankDriftBound S p,(abs_nonneg _).trans (rankDrift_bound S p hp default)⟩ (fun t:NNReal=>actualRankDriftIntegral S p a 0 t):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm,Real.norm_eq_abs,NNReal.dist_eq]
  have E:=actualRankDriftIntegral_add S p hp a 0 t s
  rw [show actualRankDriftIntegral S p a 0 s-actualRankDriftIntegral S p a 0 t=actualRankDriftIntegral S p a t s by linarith]
  exact actualRankDriftIntegral_bound S p hp a t s
theorem actualRankMartingale_cadlagAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>actualRankMartingale S p hp v.toNNReal a) (𝓝[≥] t) (𝓝 (actualRankMartingale S p hp t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃u:ℝ,Tendsto (fun v:ℝ=>actualRankMartingale S p hp v.toNNReal a) (𝓝[<] t) (𝓝 u)):=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a hA hE
  let I:=fun t:ℝ=>actualRankDriftIntegral S p a 0 t.toNNReal
  let X:=fun t:ℝ=>(↑(actualOrderRank S a t.toNNReal-actualOrderRank S a 0):ℝ)
  have hI:Continuous I:=(actualRankDriftIntegral_timeLipschitz S p hp a).continuous.comp continuous_real_toNNReal
  have he:∀t:ℝ,actualRankMartingale S p hp t.toNNReal a=X t-I t:=fun t=>hE _
  constructor
  · intro t ht
    obtain ⟨r,hr,hR⟩:=hA.2 t.toNNReal
    have hrt:t<(r:ℝ):=by rw [←Real.coe_toNNReal t ht];exact_mod_cast hr
    have hX:Tendsto X (𝓝[≥] t) (𝓝 (X t)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hrt).filter_mono nhdsWithin_le_nhds] with v hv hvr
      change t≤v at hv
      have hvr':v.toNNReal<r:=by
        exact_mod_cast (show (v.toNNReal:ℝ)<(r:ℝ) by rw [Real.coe_toNNReal v (ht.trans hv)];exact hvr)
      have hvt:t.toNNReal≤v.toNNReal:=Real.toNNReal_le_toNNReal hv
      unfold X
      rw [hR v.toNNReal hvt hvr']
    simpa only [he] using hX.sub (hI.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · intro t ht
    obtain ⟨u,hu⟩:=hA.1 t.toNNReal (Real.toNNReal_pos.mpr ht)
    obtain ⟨r,hrt,hR⟩:=hu
    have hrt':(r:ℝ)<t:=by rw [←Real.coe_toNNReal t ht.le];exact_mod_cast hrt
    have hX:Tendsto X (𝓝[<] t) (𝓝 (↑(u-actualOrderRank S a 0):ℝ)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hrt').filter_mono nhdsWithin_le_nhds] with v hv hvr
      change v<t at hv
      have hv0:0<v:=lt_of_le_of_lt (NNReal.coe_nonneg r) hvr
      have hvr':r<v.toNNReal:=by exact_mod_cast (show (r:ℝ)<(v.toNNReal:ℝ) by rwa [Real.coe_toNNReal v hv0.le])
      have hvt:v.toNNReal<t.toNNReal:=by exact_mod_cast (show (v.toNNReal:ℝ)<(t.toNNReal:ℝ) by rw [Real.coe_toNNReal v hv0.le,Real.coe_toNNReal t ht.le];exact hv)
      unfold X
      rw [hR v.toNNReal hvr' hvt]
    refine ⟨(↑(u-actualOrderRank S a 0):ℝ)-I t,?_⟩
    simpa only [he] using hX.sub (hI.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
#print axioms actualRankDriftIntegral_timeLipschitz
#print axioms actualRankMartingale_cadlagAE
end
end ASEP1D
