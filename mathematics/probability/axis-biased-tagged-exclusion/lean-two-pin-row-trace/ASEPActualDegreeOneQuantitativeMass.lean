import ASEPActualPalmResidualPathMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualDegreeOneTransportKernelQuantitative (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0)
    (r:ℝ) (hr:0<r) (hr1:r≤1):
    (∫⁻z:UnitTorus2,ENNReal.ofReal (actualDegreeOneTransportKernel (r^5) ρ v z))≤
      ENNReal.ofReal ((16/(Real.pi*actualDriftAmplitude ρ v)+(Real.pi^2/4)^2)/r^4):=by
  let A:=actualDriftAmplitude ρ v
  have hA:0<A:=actualDriftAmplitude_pos ρ hρ v hv
  let S:Set UnitTorus2:={z|physicalMomentumRadius z≤r}
  have hS:MeasurableSet S:=measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const
  let F:=fun z:UnitTorus2=>ENNReal.ofReal (actualDegreeOneTransportKernel (r^5) ρ v z)
  have hin:(∫⁻z:UnitTorus2 in S,F z)≤ENNReal.ofReal (16*r/(Real.pi*A*r^5)):=
    actualDegreeOneTransportKernelBall (r^5) ρ (by positivity) hρ v hv r hr.le hr1
  let c:=4/Real.pi^2*r^2
  have hc:0<c:=by unfold c;positivity
  have hout:(∫⁻z:UnitTorus2 in Sᶜ,F z)≤ENNReal.ofReal (1/c^2):=by
    calc
      _≤∫⁻z:UnitTorus2 in Sᶜ,ENNReal.ofReal (1/c^2):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS.compl] with z hz
        apply ENNReal.ofReal_le_ofReal
        unfold actualDegreeOneTransportKernel
        have hz':r<physicalMomentumRadius z:=lt_of_not_ge hz
        have he:c≤scalarTorusSymbol z:=by
          unfold c
          exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mpr hz'.le) (by positivity)).trans (actualScalarSymbolRadiusBounds z).1
        apply one_div_le_one_div_of_le (by positivity)
        have hsq:(c:ℝ)^2≤(r^5+scalarTorusSymbol z)^2:=(sq_le_sq₀ hc.le (by linarith [show 0≤r^5 by positivity] : 0≤r^5+scalarTorusSymbol z)).mpr (by linarith [show 0≤r^5 by positivity])
        exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
      _≤_:=by rw [lintegral_const,Measure.restrict_apply_univ];exact mul_le_of_le_one_right' (by simpa using (measure_mono (μ:=volume) (subset_univ Sᶜ)))
  change (∫⁻z,F z)≤_
  rw [←lintegral_add_compl F hS]
  apply (add_le_add hin hout).trans_eq
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold c A
  field_simp [hr.ne',Real.pi_ne_zero,hA.ne']

theorem actualPalmTaggedCorrectorCloudQuantitativeMass (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ‖actualPalmTaggedCorrectorCloudAllMass (r^5) ρ p k‖^2≤K/r^4:=by
  let C:=∑i:Fin 4,‖actualPalmTaggedDriftCoeffWeight ρ p k i‖
  let M:=16/(Real.pi*actualDriftAmplitude ρ (actualPalmTaggedVelocity p))+(Real.pi^2/4)^2
  have hA:=actualDriftAmplitude_pos ρ hρ _ hv
  have hM:0≤M:=by unfold M;positivity
  have hC:0≤C:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  refine ⟨C^2*M,by positivity,?_⟩
  intro r hr hr1
  let lam:=r^5
  have hl:0<lam:=by unfold lam;positivity
  change ‖actualPalmTaggedCorrectorCloudAllMass lam ρ p k‖^2≤_
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [actualPalmTaggedCorrectorCloudAllMass,actualDegreeOneCloudNormSq,actualPalmTaggedCorrectorAllMass,dif_pos hl,actualPalmTaggedCorrectorSequenceMass]
  let F:=actualPalmTaggedFourierSource ρ p k
  have hbound:∀z:UnitTorus2,ENNReal.ofReal (‖actualDegreeOneTransportCorrector lam ρ (actualPalmTaggedVelocity p) F z‖^2)≤
      ENNReal.ofReal (C^2)*ENNReal.ofReal (actualDegreeOneTransportKernel lam ρ (actualPalmTaggedVelocity p) z):=by
    intro z
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold actualDegreeOneTransportCorrector
    rw [norm_mul,mul_pow,actualDegreeOneTransportMultiplierNorm,mul_comm (C^2)]
    apply mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hC).mpr (actualPalmTaggedFourierSourceBound ρ p k z))
    rw [←actualDegreeOneTransportMultiplierNorm];positivity
  apply (lintegral_mono hbound).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_left' (actualDegreeOneTransportKernelQuantitative ρ hρ _ hv r hr hr1) _).trans_eq
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change C^2*(M/r^4)=C^2*M/r^4
  ring
#print axioms actualDegreeOneTransportKernelQuantitative
#print axioms actualPalmTaggedCorrectorCloudQuantitativeMass
end
end ASEPTwoPin
