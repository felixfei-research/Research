import ASEPActualDegreeOneTransportEnergyIntegrable
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDegreeOneTransportDenominator (lam ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):ℂ:=
  ((lam+scalarTorusSymbol z:ℝ):ℂ)-Complex.I*(actualReferenceFiberDrift ρ v z:ℂ)

def actualDegreeOneTransportMultiplier (lam ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):ℂ:=
  (actualDegreeOneTransportDenominator lam ρ v z)⁻¹

theorem actualDegreeOneTransportMultiplierNorm (lam ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    ‖actualDegreeOneTransportMultiplier lam ρ v z‖^2=actualDegreeOneTransportKernel lam ρ v z:=by
  unfold actualDegreeOneTransportMultiplier actualDegreeOneTransportKernel
  rw [Complex.sq_norm,Complex.normSq_inv,Complex.normSq_apply]
  unfold actualDegreeOneTransportDenominator
  simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,←pow_two,one_div]

theorem actualDegreeOneTransportMultiplier_measurable (lam ρ:ℝ) (v:Fin 2→ℝ):
    Measurable (actualDegreeOneTransportMultiplier lam ρ v):=by
  unfold actualDegreeOneTransportMultiplier actualDegreeOneTransportDenominator
  exact ((Complex.continuous_ofReal.comp (continuous_const.add scalarTorusSymbol_continuous)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (actualReferenceFiberDrift_continuous ρ v)))).measurable.inv

theorem actualDegreeOneTransportDifferenceDomination (lam ρ:ℝ) (hlam:0≤lam) (v:Fin 2→ℝ) (z:UnitTorus2):
    scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2≤
        4*actualTransportEnergyDominant ρ v z:=by
  have he:0≤scalarTorusSymbol z:=(mul_nonneg (by positivity) (sq_nonneg _)).trans (actualScalarSymbolRadiusBounds z).1
  by_cases hz:scalarTorusSymbol z=0
  · unfold actualTransportEnergyDominant;rw [hz,zero_mul,zero_mul,zero_mul,mul_zero]
  · have hep:0<scalarTorusSymbol z:=lt_of_le_of_ne he (Ne.symm hz)
    have hker:actualDegreeOneTransportKernel lam ρ v z≤actualDegreeOneTransportKernel 0 ρ v z:=by
      unfold actualDegreeOneTransportKernel
      rw [zero_add]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg hlam he,sq_nonneg lam])
    let M:=actualDegreeOneTransportMultiplier lam ρ v z
    let N:=actualDegreeOneTransportMultiplier 0 ρ v z
    have hn:‖M‖^2≤‖N‖^2:=by dsimp [M,N];rw [actualDegreeOneTransportMultiplierNorm,actualDegreeOneTransportMultiplierNorm];exact hker
    have hnorm:‖M-N‖≤2*‖N‖:=(norm_sub_le _ _).trans (by linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn])
    have hsq:= (sq_le_sq₀ (norm_nonneg _) (by positivity:0≤2*‖N‖)).2 hnorm
    have hw:0≤actualTransportLogWeight z:=by unfold actualTransportLogWeight;positivity
    have h:=mul_le_mul_of_nonneg_left hsq (mul_nonneg he hw)
    unfold actualTransportEnergyDominant
    rw [←actualDegreeOneTransportMultiplierNorm]
    change scalarTorusSymbol z*actualTransportLogWeight z*‖M-N‖^2≤4*(scalarTorusSymbol z*actualTransportLogWeight z*‖N‖^2)
    exact h.trans_eq (by ring)

theorem actualDegreeOneTransportDifferencePointwise (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    Tendsto (fun lam:ℝ=>ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  have he:0≤scalarTorusSymbol z:=(mul_nonneg (by positivity) (sq_nonneg _)).trans (actualScalarSymbolRadiusBounds z).1
  by_cases hz:scalarTorusSymbol z=0
  · simp only [hz,zero_mul,ENNReal.ofReal_zero]
    exact tendsto_const_nhds
  · have hden:actualDegreeOneTransportDenominator 0 ρ v z≠0:=by
      intro h
      have hRe:=congrArg Complex.re h
      simp [actualDegreeOneTransportDenominator,Complex.mul_re,Complex.sub_re] at hRe
      exact hz hRe
    have hCont:ContinuousAt (fun lam:ℝ=>actualDegreeOneTransportMultiplier lam ρ v z) 0:=by
      unfold actualDegreeOneTransportMultiplier
      have hC:ContinuousAt (fun lam:ℝ=>actualDegreeOneTransportDenominator lam ρ v z) 0:=by
        unfold actualDegreeOneTransportDenominator;fun_prop
      exact hC.inv₀ hden
    have hlim:=hCont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have hsub:=hlim.sub (tendsto_const_nhds (x:=actualDegreeOneTransportMultiplier 0 ρ v z))
    have hn:=hsub.norm.pow 2
    have hf:=(tendsto_const_nhds (x:=scalarTorusSymbol z*actualTransportLogWeight z)).mul hn
    have he':=(ENNReal.continuous_ofReal.tendsto _).comp hf
    simpa using he'

theorem actualDegreeOneTransportStrongWeightedEnergy (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0):
    Tendsto (fun lam:ℝ=>∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  have hmeas:∀lam:ℝ,Measurable (fun z:UnitTorus2=>ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
      ‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2)):=by
    intro lam
    have hw:Measurable actualTransportLogWeight:=by
      unfold actualTransportLogWeight
      exact measurable_const.add ((measurable_const.add (measurable_const.div physicalMomentumRadius_continuous.measurable)).log.pow_const 2)
    exact ((scalarTorusSymbol_continuous.measurable.mul hw).mul
      (((actualDegreeOneTransportMultiplier_measurable lam ρ v).sub (actualDegreeOneTransportMultiplier_measurable 0 ρ v)).norm.pow_const 2)).ennreal_ofReal
  let bound:=fun z:UnitTorus2=>(4:ℝ≥0∞)*ENNReal.ofReal (actualTransportEnergyDominant ρ v z)
  have hb:∀ᶠ lam:ℝ in nhdsWithin 0 (Ioi 0),∀ᵐ z:UnitTorus2 ∂volume,
      ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*
        ‖actualDegreeOneTransportMultiplier lam ρ v z-actualDegreeOneTransportMultiplier 0 ρ v z‖^2)≤bound z:=by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact ae_of_all _ (fun z=>by
      unfold bound
      rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
      exact ENNReal.ofReal_le_ofReal (actualDegreeOneTransportDifferenceDomination lam ρ (le_of_lt hlam) v z))
  have hfin:(∫⁻ z,bound z)≠⊤:=by
    unfold bound
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) (actualDegreeOneTransportEnergyDominantFinite ρ hρ v hv)
  simpa using tendsto_lintegral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) hb hfin (ae_of_all _ (actualDegreeOneTransportDifferencePointwise ρ v))

#print axioms actualDegreeOneTransportMultiplierNorm
#print axioms actualDegreeOneTransportStrongWeightedEnergy
end
end ASEPTwoPin
