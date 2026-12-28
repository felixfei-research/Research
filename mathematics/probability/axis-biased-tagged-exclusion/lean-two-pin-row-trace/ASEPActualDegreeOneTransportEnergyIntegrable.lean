import ASEPActualDegreeOneTransportEnergyTail
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualTransportDyadicWeightSummable:
    Summable (fun k:ℕ=>((2:ℝ)^k)⁻¹*(1+((k:ℝ)+3)^2)):=by
  have h0:Summable (fun k:ℕ=>(1/2:ℝ)^k):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1:=summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)
  have h2:=summable_pow_mul_geometric_of_norm_lt_one 2 (r:=(1/2:ℝ)) (by norm_num)
  apply (summable_congr (f:=fun k:ℕ=>((k:ℝ)^2*(1/2:ℝ)^k)+6*((k:ℝ)^1*(1/2:ℝ)^k)+10*(1/2:ℝ)^k) ?_).mp
    ((h2.add (h1.mul_left 6)).add (h0.mul_left 10))
  intro k
  rw [←inv_pow,show (2:ℝ)⁻¹=1/2 by norm_num]
  ring

theorem actualTransportEnergyDominant_nonneg (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    0≤actualTransportEnergyDominant ρ v z:=by
  have he:0≤scalarTorusSymbol z:=(mul_nonneg (by positivity) (sq_nonneg _)).trans (actualScalarSymbolRadiusBounds z).1
  unfold actualTransportEnergyDominant actualTransportLogWeight actualDegreeOneTransportKernel
  positivity

theorem actualDegreeOneTransportEnergyDominantFinite (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (actualTransportEnergyDominant ρ v z))≠⊤:=by
  let A:=actualDriftAmplitude ρ v
  let F:=fun z:UnitTorus2=>ENNReal.ofReal (actualTransportEnergyDominant ρ v z)
  let S:Set UnitTorus2:={z|0<physicalMomentumRadius z ∧ physicalMomentumRadius z≤1}
  have hS:MeasurableSet S:=(measurableSet_lt measurable_const physicalMomentumRadius_continuous.measurable).inter
    (measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const)
  have hA:0<A:=actualDriftAmplitude_pos ρ hρ v hv
  have hnear:(∫⁻ z:UnitTorus2 in S,F z)≠⊤:=by
    have hsum:Summable (fun k:ℕ=>(16*Real.pi/A)*(((2:ℝ)^k)⁻¹*(1+((k:ℝ)+3)^2))):=
      actualTransportDyadicWeightSummable.mul_left _
    have hs:∑'k:ℕ,ENNReal.ofReal ((16*Real.pi/A)*((2:ℝ)^k)⁻¹*(1+((k:ℝ)+3)^2))≠⊤:=by
      simp_rw [mul_assoc]
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    apply ne_top_of_le_ne_top hs
    apply (lintegral_mono' (Measure.restrict_mono actualTransportRadialShell_cover le_rfl) le_rfl).trans
    apply (lintegral_iUnion_le actualTransportRadialShell F).trans
    exact ENNReal.tsum_le_tsum (actualTransportShellIntegral ρ hρ v hv)
  have hfar:(∫⁻ z:UnitTorus2 in Sᶜ,F z)≠⊤:=by
    let C:= (1+(Real.log 4)^2)*Real.pi^2/4
    have hC:0≤C:=by unfold C;positivity
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal C)
    calc
      _≤∫⁻ z:UnitTorus2 in Sᶜ,ENNReal.ofReal C:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS.compl] with z hz
        apply ENNReal.ofReal_le_ofReal
        have hr0:0≤physicalMomentumRadius z:=Real.sqrt_nonneg _
        by_cases hz0:physicalMomentumRadius z=0
        · have he:scalarTorusSymbol z=0:=by
            have hb:=actualScalarSymbolRadiusBounds z
            rw [hz0,zero_pow (by norm_num:2≠0),mul_zero] at hb
            exact le_antisymm hb.2 hb.1
          unfold actualTransportEnergyDominant
          rw [he,zero_mul,zero_mul]
          exact hC
        · have hr:1<physicalMomentumRadius z:=by
            by_contra! hh
            exact hz ⟨lt_of_le_of_ne hr0 (Ne.symm hz0),hh⟩
          have he:4/Real.pi^2≤scalarTorusSymbol z:=by
            apply le_trans _ (actualScalarSymbolRadiusBounds z).1
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1:ℝ)≤physicalMomentumRadius z^2 by nlinarith only [hr,sq_nonneg (physicalMomentumRadius z-1)]) (by positivity:0≤4/Real.pi^2)
          have hep:0<scalarTorusSymbol z:=(by positivity:0<4/Real.pi^2).trans_le he
          have hl:actualTransportLogWeight z≤1+(Real.log 4)^2:=by
            unfold actualTransportLogWeight
            apply add_le_add_left
            apply (sq_le_sq₀ (Real.log_nonneg (by have :=div_nonneg (by norm_num:0≤(2:ℝ)) hr0;linarith)) (Real.log_nonneg (by norm_num))).mpr
            apply Real.log_le_log (by positivity)
            have hd:2/physicalMomentumRadius z≤2:=(div_le_iff₀ (by linarith)).mpr (by linarith)
            linarith
          have hker:actualDegreeOneTransportKernel 0 ρ v z≤(scalarTorusSymbol z^2)⁻¹:=by
            unfold actualDegreeOneTransportKernel
            rw [zero_add,←one_div]
            exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
          have hd:scalarTorusSymbol z*actualDegreeOneTransportKernel 0 ρ v z≤Real.pi^2/4:=by
            apply (mul_le_mul_of_nonneg_left hker hep.le).trans
            rw [←div_eq_mul_inv,show scalarTorusSymbol z/scalarTorusSymbol z^2=(scalarTorusSymbol z)⁻¹ by field_simp]
            rw [←one_div,show Real.pi^2/4=1/(4/Real.pi^2) by field_simp]
            exact one_div_le_one_div_of_le (by positivity) he
          unfold actualTransportEnergyDominant C
          rw [mul_right_comm]
          exact (mul_le_mul hd hl (by unfold actualTransportLogWeight;positivity) (by positivity)).trans_eq (by ring)
      _≤_:=by rw [lintegral_const,Measure.restrict_apply_univ];exact mul_le_of_le_one_right' (by simpa using (measure_mono (μ:=volume) (subset_univ Sᶜ)))
  change (∫⁻ z:UnitTorus2,F z)≠⊤
  rw [←lintegral_add_compl F hS]
  exact ENNReal.add_ne_top.mpr ⟨hnear,hfar⟩

#print axioms actualDegreeOneTransportEnergyDominantFinite
end
end ASEPTwoPin
