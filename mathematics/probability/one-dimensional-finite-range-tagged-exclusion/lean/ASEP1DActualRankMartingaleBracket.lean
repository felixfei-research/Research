import ASEP1DRankJumpSquareNaturalPast
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankMartingaleSquareMesh_energy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B) (n:ℕ):
    (∫a in B,actualRankMartingaleSquareMesh S p hp s t n a ∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,(actualRankMartingale S p hp t a)^2 ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(actualRankMartingale S p hp s a)^2 ∂pathLaw S ρ hρ hρ1 p hp):=by
  let D:=embeddedSupport S
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have H:=asep1DRestrictedMartingaleGridEnergy D μ (actualRankMartingale S p hp)
    (actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos)
    (actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos) τ hτ (n+1) B (by rwa [h0])
  rw [he,h0] at H
  exact H
theorem actualRankMartingaleSquareIncrement_energy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,(actualRankMartingale S p hp t a)^2 ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(actualRankMartingale S p hp s a)^2 ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a in B,actualRankSquareCoefficientIntegral S p a s t ∂pathLaw S ρ hρ hρ1 p hp:=by
  rcases eq_or_lt_of_le hst with rfl|h
  · simp [actualRankSquareCoefficientIntegral]
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let V:=fun a=>(actualRankJumpWeight S a s t abs:ℝ)
  let C:=rankDriftBound S p*((t:ℝ)-(s:ℝ))
  have hL:MemLp (fun a=>V a+C) 2 μ:=(actualRankVariation_L2 S hS ρ hρ hρ1 p hp hpos s t h).add (memLp_const C)
  have hI:Integrable (fun a=>(V a+C)^2) μ:=(memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>(V a+C)^2)
    (fun n=>(actualRankMartingaleSquareMesh_integrable S hS ρ hρ hρ1 p hp hpos s t n).integrableOn.aestronglyMeasurable)
    hI.integrableOn (fun n=>(ae_restrict_of_ae (Filter.Eventually.mono (actualRankMartingaleSquareMesh_boundAE S hS ρ hρ hρ1 p hp s t hst) (fun a ha=>ha n))))
    (ae_restrict_of_ae (actualRankMartingaleSquareMesh_limitAE S hS ρ hρ hρ1 p hp s t hst))
  change Tendsto (fun n=>∫a in B,actualRankMartingaleSquareMesh S p hp s t n a ∂μ) atTop (𝓝 (∫a in B,(actualRankJumpWeight S a s t (fun x=>x^2):ℝ) ∂μ)) at H
  have Hconst:Tendsto (fun n:ℕ=>(∫a in B,(actualRankMartingale S p hp t a)^2 ∂μ)-
      (∫a in B,(actualRankMartingale S p hp s a)^2 ∂μ)) atTop (𝓝 (∫a in B,(actualRankJumpWeight S a s t (fun x=>x^2):ℝ) ∂μ)):=H.congr (fun n=>actualRankMartingaleSquareMesh_energy S hS ρ hρ hρ1 p hp hpos s t hst B hB n)
  have he:=tendsto_nhds_unique tendsto_const_nhds Hconst
  rw [he]
  have HC:=actualRankJumpSquare_naturalPast_compensation S hS ρ hρ hρ1 p hp hpos s t hst B hB
  rw [integral_sub (actualRankJumpSquare_integrable S hS ρ hρ hρ1 p hp hpos s t hst).integrableOn
    (actualRankSquareCoefficientIntegral_integrable S ρ hρ hρ1 p hp s t hst).integrableOn] at HC
  exact sub_eq_zero.mp HC
def actualRankSquaredCompensated (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  (actualRankMartingale S p hp t a)^2-actualRankSquareCoefficientAdapted S p hp t a
theorem actualRankSquaredCompensated_natural (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z):
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) (actualRankSquaredCompensated S p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hL:=actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos
  have hM:=actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos
  have hI:∀t,Integrable (fun a=>(actualRankMartingale S p hp t a)^2) μ:=fun t=>(memLp_two_iff_integrable_sq (hL t).aestronglyMeasurable).mp (hL t)
  have hA:∀t,Integrable (actualRankSquareCoefficientAdapted S p hp t) μ:=by
    intro t
    apply (actualRankSquareCoefficientIntegral_integrable S ρ hρ hρ1 p hp 0 t (zero_le _)).congr
    filter_upwards [actualRankSquareCoefficientAdapted_exactAllAE S ρ hρ hρ1 p hp] with a ha
    exact (ha t).symm
  refine ⟨fun t=>(hM.1 t).pow 2 |>.sub (actualRankSquareCoefficientAdapted_measurable S p hp t),fun t=>(hI t).sub (hA t),?_⟩
  intro s t hst B hB
  have H:=actualRankMartingaleSquareIncrement_energy S hS ρ hρ hρ1 p hp hpos s t hst B hB
  have he:(fun a=>actualRankSquareCoefficientAdapted S p hp t a-actualRankSquareCoefficientAdapted S p hp s a)=ᵐ[μ]
      (fun a=>actualRankSquareCoefficientIntegral S p a s t):=by
    filter_upwards [actualRankSquareCoefficientAdapted_exactAllAE S ρ hρ hρ1 p hp] with a ha
    rw [ha t,ha s]
    linarith [actualRankSquareCoefficientIntegral_add S p hp a 0 s t]
  rw [←integral_congr_ae he.restrict,integral_sub (hA t).integrableOn (hA s).integrableOn] at H
  unfold actualRankSquaredCompensated
  rw [integral_sub (hI t).integrableOn (hA t).integrableOn,integral_sub (hI s).integrableOn (hA s).integrableOn]
  linarith
#print axioms actualRankMartingaleSquareMesh_energy
#print axioms actualRankMartingaleSquareIncrement_energy
#print axioms actualRankSquaredCompensated_natural
end
end ASEP1D
