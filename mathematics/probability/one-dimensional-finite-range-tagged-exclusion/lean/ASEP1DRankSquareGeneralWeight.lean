import ASEP1DGenericFourthMartingaleStep
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem rankMartingale_weightedSquareGeneral (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t)
    (W:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hW:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) W)
    (hWL:MemLp W 4 (pathLaw S ρ hρ hρ1 p hp)):
    (∫a,(W a)^2*(actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      (rankSquareCoefficientBound S p*((t:ℝ)-(s:ℝ)))*(∫a,(W a)^2∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let X:=actualRankMartingale S p hp s
  let Z:=actualRankMartingale S p hp t
  let Y:=fun a=>Z a-X a
  let I:=fun a=>actualRankSquareCoefficientIntegral S p a s t
  let C:=rankSquareCoefficientBound S p*((t:ℝ)-(s:ℝ))
  have hM:=actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos
  have hX:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) X:=hM.1 s
  have hXL:=actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos s
  have hZL:=actualRankMartingale_memLp4 S hS ρ hρ hρ1 p hp hpos t
  have hYL:MemLp Y 4 μ:=hZL.sub hXL
  have hX2:=asepGenericL4Square X hXL
  have hY2:=asepGenericL4Square Y hYL
  have hZ2:=asepGenericL4Square Z hZL
  have hYI:Integrable Y μ:=hYL.integrable (by norm_num)
  have h0:∀B:Set _,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B→∫a in B,Y a∂μ=0:=by
    intro B hB
    unfold Y
    rw [integral_sub (hM.2.1 t).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s t hst B hB,sub_self]
  have hI:Integrable I μ:=actualRankSquareCoefficientIntegral_integrable S ρ hρ hρ1 p hp s t hst
  have hIB:∀a,|I a|≤C:=by intro a;exact (actualRankSquareCoefficientIntegral_bound S p hp a s t).trans (by rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))])
  have hI2:MemLp I 2 μ:=MemLp.of_bound hI.aestronglyMeasurable C (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hIB a)
  have hXY:Integrable (fun a=>X a*Y a) μ:=((hXL.mono_exponent (by norm_num:2≤(4:ENNReal))).integrable_mul (hYL.mono_exponent (by norm_num:2≤(4:ENNReal))))
  have hSq0:∀B:Set _,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B→∫a in B,Y a^2-I a∂μ=0:=by
    intro B hB
    have e:=actualRankMartingaleSquareIncrement_energy S hS ρ hρ hρ1 p hp hpos s t hst B hB
    have hZ0:=actualPalmIntegrablePastMultiplierLocalizedZero (asepFiniteRangeMarkedNaturalPastLE _ s) μ Y hYI h0 X hX hXY B hB
    have hE(a):Y a^2-I a=Z a^2-X a^2-2*(X a*Y a)-I a:=by unfold Y;ring
    simp_rw [hE]
    have hP:Integrable (fun a=>Z a^2-X a^2) μ:=(hZ2.integrable (by norm_num)).sub (hX2.integrable (by norm_num))
    have hQ:Integrable (fun a=>Z a^2-X a^2-2*(X a*Y a)) μ:=hP.sub (hXY.const_mul 2)
    rw [integral_sub hQ.integrableOn hI.integrableOn,
      integral_sub hP.integrableOn (hXY.const_mul 2).integrableOn,
      integral_sub (hZ2.integrable (by norm_num)).integrableOn (hX2.integrable (by norm_num)).integrableOn,integral_const_mul,hZ0]
    change (∫a in B,Z a^2∂μ)-(∫a in B,X a^2∂μ)=∫a in B,I a∂μ at e
    change _-_ -2*0-_ =0
    linarith
  have hW2:=asepGenericL4Square W hWL
  have hD:MemLp (fun a=>Y a^2-I a) 2 μ:=hY2.sub hI2
  have hDprod:Integrable (fun a=>W a^2*(Y a^2-I a)) μ:=hW2.integrable_mul hD
  have E:=actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE _ s) μ (fun a=>Y a^2-I a)
    (hD.integrable (by norm_num)) hSq0 (fun a=>W a^2) (hW.pow 2) hDprod
  have hProd:Integrable (fun a=>W a^2*Y a^2) μ:=hW2.integrable_mul hY2
  have hProdI:Integrable (fun a=>W a^2*I a) μ:=hW2.integrable_mul hI2
  simp only [mul_sub] at E
  rw [integral_sub hProd hProdI,sub_eq_zero] at E
  change _≤_
  rw [E,←integral_const_mul]
  apply integral_mono hProdI ((hW2.integrable (by norm_num)).const_mul C)
  intro a
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hIB a)) (sq_nonneg _)).trans (by ring_nf;exact le_rfl)
#print axioms rankMartingale_weightedSquareGeneral
end
end ASEP1D
