import ASEPFiniteRangeCloudUnitPrimitiveBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCloudUnitPrimitiveMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (N:ℕ) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧
        ε < |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f j a| }≤
        ENNReal.ofReal ((N:ℝ)*‖f‖^2/ε^2):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let E:=fun j:ℕ=>{a|ε^2≤asepFiniteRangeCloudUnitEnergy D ρ hρ hρ1 f j a}
  have H (j:ℕ):μ (E j)≤ENNReal.ofReal (‖f‖^2/ε^2):=by
    obtain ⟨hI,hB⟩:=asepFiniteRangeCloudUnitEnergyMean D hD ρ hρ hρ1 p hp hpos f j
    have hA:∀a,0≤asepFiniteRangeCloudUnitEnergy D ρ hρ hρ1 f j a:=fun a=>integral_nonneg fun _=>sq_nonneg _
    have h:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hA) hI (ε^2)
    have hL:μ.real (E j)≤‖f‖^2/ε^2:=by
      apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
      change ε^2*μ.real (E j)≤_ at h
      linarith
    haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hL
  have hA:∀ᵐa ∂μ,∀j:ℕ,∀t:NNReal,(j:NNReal)≤t→t≤(j:NNReal)+1→
      (asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f j a)^2≤asepFiniteRangeCloudUnitEnergy D ρ hρ hρ1 f j a:=by
    rw [ae_all_iff]
    exact fun j=>asepFiniteRangeCloudUnitPrimitiveBound D hD ρ hρ hρ1 p hp hpos f j
  have hIncl:∀ᵐa ∂μ,a∈{a|∃j:ℕ,j<N∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧
        ε < |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f j a| }→
        a∈⋃j∈Finset.range N,E j:=by
    filter_upwards [hA] with a ha hx
    obtain ⟨j,hj,t,hjt,htj,hx⟩:=hx
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,?_⟩⟩
    have h2:ε^2≤(asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f j a)^2:=by
      simpa only [sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg _)).mpr hx.le
    exact h2.trans (ha j t hjt htj)
  apply (measure_mono_ae hIncl).trans
  apply (measure_biUnion_finset_le _ E).trans
  apply (Finset.sum_le_sum (fun j _=>H j)).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

#print axioms asepFiniteRangeCloudUnitPrimitiveMaximal
end
end ASEPTwoPin
