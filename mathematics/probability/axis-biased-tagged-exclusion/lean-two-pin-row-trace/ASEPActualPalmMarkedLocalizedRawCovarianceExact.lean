import ASEPActualPalmMarkedLocalizedRawCovarianceMesh
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem actualPalmMarkedLocalizedRawMartingaleCovarianceExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (s T:NNReal) (hst:s≤T)
    (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    (∫a in B,actualPalmMarkedCompensatedCount p i T a*actualPalmMarkedCompensatedCount p j T a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)-
    (∫a in B,actualPalmMarkedCompensatedCount p i s a*actualPalmMarkedCompensatedCount p j s a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ∫a in B,(if i=j then (actualPalmMarkedCountRegularization a T i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  obtain ⟨M,hM,H⟩:=actualPalmMarkedIntervalCountQuadraticCovariationAE ρ hρ hρ1 p hp hpos
  obtain ⟨N,hN⟩:=exists_nat_ge T
  let F:=fun n a=>actualPalmMarkedIntervalCompensatedMeshCovariation p a s T N (M*2^n) i j
  have hI:∀n,AEStronglyMeasurable (F n) μ:=by
    intro n
    let t:=actualPalmMarkedIntervalMeshTime s T (M*2^n)
    let f:=fun k:ℕ=>fun a:ActualPalmMarkedRealTimePath=>
      (actualPalmMarkedCompensatedCount p i (t (k+1)) a-actualPalmMarkedCompensatedCount p i (t k) a)*
      (actualPalmMarkedCompensatedCount p j (t (k+1)) a-actualPalmMarkedCompensatedCount p j (t k) a)
    have hF:∀k,AEStronglyMeasurable (f k) μ:=by
      intro k
      exact (((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i _).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i _)).aestronglyMeasurable.mul
        ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j _).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j _)).aestronglyMeasurable)
    have hS:∀S:Finset ℕ,AEStronglyMeasurable (fun a=>∑k∈S,f k a) μ:=by
      intro S
      induction S using Finset.induction_on with
      | empty=>simpa using (aestronglyMeasurable_const: AEStronglyMeasurable (fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)) μ)
      | insert k S hk ih=>simp_rw [Finset.sum_insert hk];exact (hF k).add ih
    exact hS (range (N*(M*2^n)))

  have hb:∀n,∀ᵐa∂μ,‖F n a‖≤actualPalmMarkedRawMeshMajorant p T i j a:=by
    intro n
    have HA:∀ᵐa∂μ,∀l:Fin 4,∀s:NNReal,actualPalmMarkedAdaptedCumulativeRate p l s a=actualPalmMarkedIntegratedRate p l 0 s a:=by
      rw [ae_all_iff];intro l;exact actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos l
    filter_upwards [HA] with a ha
    rw [Real.norm_eq_abs]
    exact actualPalmMarkedIntervalCompensatedMeshCovariationBound p hp a s T hst N (M*2^n) i j hN (by positivity) ha
  have hLim:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (if i=j then (actualPalmMarkedCountRegularization a T i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0)):=by
    filter_upwards [H] with a ha
    exact ha N s T hst hN i j
  have hD:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (actualPalmMarkedRawMeshMajorant p T i j) (fun n=>(hI n).mono_measure Measure.restrict_le_self)
    (actualPalmMarkedRawMeshMajorantIntegrable ρ hρ hρ1 p hp hpos T i j).integrableOn (fun n=>ae_restrict_of_ae (hb n)) (ae_restrict_of_ae hLim)
  have hConst:Tendsto (fun n=>∫a in B,F n a ∂μ) atTop (𝓝 ((∫a in B,actualPalmMarkedCompensatedCount p i T a*actualPalmMarkedCompensatedCount p j T a ∂μ)-
    (∫a in B,actualPalmMarkedCompensatedCount p i s a*actualPalmMarkedCompensatedCount p j s a ∂μ))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    exact (actualPalmMarkedLocalizedRawCovarianceMesh ρ hρ hρ1 p hp hpos i j s T hst N (M*2^n) hN (by positivity) B hB).symm
  exact tendsto_nhds_unique hConst hD

#print axioms actualPalmMarkedLocalizedRawMartingaleCovarianceExact
end
end ASEPTwoPin
