import ASEPFiniteRangeMarkedLocalizedRawCovarianceMesh
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedLocalizedRawMartingaleCovarianceExact (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (i j:{z:Site // z∈D}) (s T:NNReal) (hst:s≤T)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B):
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i T a*asepFiniteRangeMarkedCompensatedCount D p j T a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i s a*asepFiniteRangeMarkedCompensatedCount D p j s a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫a in B,(if i=j then (asepFiniteRangeMarkedCountRegularization D a T i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) else 0) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  obtain ⟨M,hM,H⟩:=asepFiniteRangeMarkedIntervalCountQuadraticCovariationAE D ρ hρ hρ1 p hp
  obtain ⟨N,hN⟩:=exists_nat_ge T
  let F:=fun n a=>asepFiniteRangeMarkedIntervalCompensatedMeshCovariation D p a s T N (M*2^n) i j
  have hI:∀n,AEStronglyMeasurable (F n) μ:=by
    intro n
    let t:=asepFiniteRangeMarkedIntervalMeshTime D s T (M*2^n)
    let f:=fun k:ℕ=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>
      (asepFiniteRangeMarkedCompensatedCount D p i (t (k+1)) a-asepFiniteRangeMarkedCompensatedCount D p i (t k) a)*
      (asepFiniteRangeMarkedCompensatedCount D p j (t (k+1)) a-asepFiniteRangeMarkedCompensatedCount D p j (t k) a)
    have hF:∀k,AEStronglyMeasurable (f k) μ:=by
      intro k
      exact (((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i _).sub (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i _)).aestronglyMeasurable.mul
        ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j _).sub (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j _)).aestronglyMeasurable)
    have hS:∀S:Finset ℕ,AEStronglyMeasurable (fun a=>∑k∈S,f k a) μ:=by
      intro S
      induction S using Finset.induction_on with
      | empty=>simpa using (aestronglyMeasurable_const: AEStronglyMeasurable (fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(0:ℝ)) μ)
      | insert k S hk ih=>simp_rw [Finset.sum_insert hk];exact (hF k).add ih
    exact hS (range (N*(M*2^n)))

  have hb:∀n,∀ᵐa∂μ,‖F n a‖≤asepFiniteRangeMarkedRawMeshMajorant D p T i j a:=by
    intro n
    have HA:∀ᵐa∂μ,∀l:{z:Site // z∈D},∀s:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p l s a=asepFiniteRangeMarkedIntegratedRate D p l 0 s a:=by
      rw [ae_all_iff];intro l;exact asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp l
    filter_upwards [HA] with a ha
    rw [Real.norm_eq_abs]
    exact asepFiniteRangeMarkedIntervalCompensatedMeshCovariationBound D p hp a s T hst N (M*2^n) i j hN (by positivity) ha
  have hLim:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (if i=j then (asepFiniteRangeMarkedCountRegularization D a T i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) else 0)):=by
    filter_upwards [H] with a ha
    exact ha N s T hst hN i j
  have hD:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (asepFiniteRangeMarkedRawMeshMajorant D p T i j) (fun n=>(hI n).mono_measure Measure.restrict_le_self)
    (asepFiniteRangeMarkedRawMeshMajorantIntegrable D ρ hρ hρ1 p hp T i j).integrableOn (fun n=>ae_restrict_of_ae (hb n)) (ae_restrict_of_ae hLim)
  have hConst:Tendsto (fun n=>∫a in B,F n a ∂μ) atTop (𝓝 ((∫a in B,asepFiniteRangeMarkedCompensatedCount D p i T a*asepFiniteRangeMarkedCompensatedCount D p j T a ∂μ)-
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i s a*asepFiniteRangeMarkedCompensatedCount D p j s a ∂μ))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    exact (asepFiniteRangeMarkedLocalizedRawCovarianceMesh D ρ hρ hρ1 p hp i j s T hst N (M*2^n) hN (by positivity) B hB).symm
  exact tendsto_nhds_unique hConst hD

#print axioms asepFiniteRangeMarkedLocalizedRawMartingaleCovarianceExact
end
end ASEPTwoPin
