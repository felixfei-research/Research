import ASEPActualDegreeOneDriftKernelIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualScalarSymbolRadiusBounds (z:UnitTorus2):
    4/Real.pi^2*(physicalMomentumRadius z)^2≤scalarTorusSymbol z ∧
    scalarTorusSymbol z≤(physicalMomentumRadius z)^2:=by
  have hR:physicalMomentumRadius z^2=(actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2:=by
    unfold physicalMomentumRadius;rw [Real.sq_sqrt (by positivity)]
  constructor
  · rw [hR];exact actualSymbol_principal_coercive z
  · rw [actualSymbol_principal,hR]
    linarith [Real.one_sub_sq_div_two_le_cos (x:=actualPrincipalCoord (z 0)),Real.one_sub_sq_div_two_le_cos (x:=actualPrincipalCoord (z 1))]

def actualDegreeOneTransportKernel (lam ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):ℝ:=
  1/((lam+scalarTorusSymbol z)^2+(actualReferenceFiberDrift ρ v z)^2)

theorem actualDegreeOneTransportKernelBall (lam ρ:ℝ) (hlam:0<lam) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0)
    (r:ℝ) (hr:0≤r) (hr1:r≤1):
    (∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤r},ENNReal.ofReal (actualDegreeOneTransportKernel lam ρ v z))≤
      ENNReal.ofReal (16*r/(Real.pi*actualDriftAmplitude ρ v*lam)):=by
  apply (lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal ?_)).trans
    (actualDegreeOneDriftKernelBallIntegral ρ hρ v hv lam r hlam hr hr1)
  unfold actualDegreeOneTransportKernel
  have he:0≤scalarTorusSymbol z:=(mul_nonneg (by positivity) (sq_nonneg _)).trans (actualScalarSymbolRadiusBounds z).1
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg hlam.le he,sq_nonneg (scalarTorusSymbol z)]

theorem actualDegreeOneTransportMassLimit (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0):
    Tendsto (fun lam:ℝ=>ENNReal.ofReal lam*(∫⁻ z:UnitTorus2,ENNReal.ofReal (actualDegreeOneTransportKernel lam ρ v z)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  let A:=actualDriftAmplitude ρ v
  have hA:0<A:=actualDriftAmplitude_pos ρ hρ v hv
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases ht:ε=⊤
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    rw [ht]
    exact le_top
  · have hεr:0<ε.toReal:=ENNReal.toReal_pos hε.ne' ht
    let r:=min 1 (ε.toReal*Real.pi*A/64)
    have hr:0<r:=lt_min zero_lt_one (by positivity)
    have hr1:r≤1:=min_le_left _ _
    have hrsmall:16*r/(Real.pi*A)≤ε.toReal/4:=by
      have h:=min_le_right (1:ℝ) (ε.toReal*Real.pi*A/64)
      change r≤_ at h
      apply (div_le_iff₀ (mul_pos Real.pi_pos hA)).mpr
      linarith only [h]
    let c:=4/Real.pi^2*r^2
    have hc:0<c:=by unfold c;positivity
    let δ:=ε.toReal*c^2/4
    have hδ:0<δ:=by unfold δ;positivity
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with lam hlam hlamδ
    have hlam':0<lam:=hlam
    let S:Set UnitTorus2:={z|physicalMomentumRadius z≤r}
    have hS:MeasurableSet S:=measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const
    let F:=fun z:UnitTorus2=>ENNReal.ofReal (actualDegreeOneTransportKernel lam ρ v z)
    have hs:(∫⁻ z:UnitTorus2 in S,F z)≤ENNReal.ofReal (16*r/(Real.pi*A*lam)):=
      actualDegreeOneTransportKernelBall lam ρ hlam' hρ v hv r hr.le hr1
    have hout:(∫⁻ z:UnitTorus2 in Sᶜ,F z)≤ENNReal.ofReal (1/c^2):=by
      calc
        _≤∫⁻ z:UnitTorus2 in Sᶜ,ENNReal.ofReal (1/c^2):=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hS.compl] with z hz
          apply ENNReal.ofReal_le_ofReal
          unfold actualDegreeOneTransportKernel
          have hz':r<physicalMomentumRadius z:=lt_of_not_ge hz
          have he:c≤scalarTorusSymbol z:=by
            unfold c
            exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mpr hz'.le) (by positivity)).trans (actualScalarSymbolRadiusBounds z).1
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg hlam'.le (hc.le.trans he),sq_nonneg (scalarTorusSymbol z)])
        _≤_:=by rw [lintegral_const,Measure.restrict_apply_univ];exact mul_le_of_le_one_right' (by simpa using (measure_mono (μ:=volume) (subset_univ Sᶜ)))
    change ENNReal.ofReal lam*(∫⁻ z:UnitTorus2,F z)≤ε
    apply le_of_lt
    rw [←lintegral_add_compl F hS,mul_add]
    apply (add_le_add (mul_le_mul_left' hs _) (mul_le_mul_left' hout _)).trans_lt
    rw [←ENNReal.ofReal_mul hlam'.le,←ENNReal.ofReal_mul hlam'.le,
      ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_toReal ht]
    apply (ENNReal.ofReal_lt_ofReal_iff hεr).mpr
    have h1:lam*(16*r/(Real.pi*A*lam))=16*r/(Real.pi*A):=by field_simp
    have h2:lam*(1/c^2)<ε.toReal/4:=by
      rw [mul_one_div]
      apply (div_lt_iff₀ (sq_pos_of_pos hc)).mpr
      change lam<δ at hlamδ; unfold δ at hlamδ; linarith only [hlamδ]
    rw [h1];linarith

#print axioms actualScalarSymbolRadiusBounds
#print axioms actualDegreeOneTransportKernelBall
#print axioms actualDegreeOneTransportMassLimit
end
end ASEPTwoPin
