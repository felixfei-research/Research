import ASEPActualPalmMarkedTaggedKVTerminalL2Limit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedRawPastRawIncrementZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (s t:NNReal) (hst:s≤t):
    (∫a,actualPalmMarkedCompensatedCount p i s a*(actualPalmMarkedCompensatedCount p j t a-actualPalmMarkedCompensatedCount p j s a)
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompensatedCount p i s
  let N:=fun a=>actualPalmMarkedCompensatedCount p j t a-actualPalmMarkedCompensatedCount p j s a
  have hI:Integrable N μ:=(actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos j t).sub
    (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos j s)
  have h0:∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos j t).integrableOn
      (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos j s).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedCompensatedCountMartingale ρ hρ hρ1 p hp hpos j).2.2 s t hst B hB)
  exact actualPalmIntegrablePastMultiplierZero (actualPalmMarkedNaturalPastLE s) μ N hI h0 M
    (actualPalmMarkedCompensatedCountAdapted p i s) ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s).integrable_mul
      ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j t).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j s)))

theorem actualPalmMarkedRawMartingaleCovarianceAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (s t:NNReal) (hst:s≤t):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a,actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedCompensatedCount p j t a ∂μ)=
    (∫a,actualPalmMarkedCompensatedCount p i s a*actualPalmMarkedCompensatedCount p j s a ∂μ)+
    ∫a,(actualPalmMarkedCompensatedCount p i t a-actualPalmMarkedCompensatedCount p i s a)*
       (actualPalmMarkedCompensatedCount p j t a-actualPalmMarkedCompensatedCount p j s a) ∂μ:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompensatedCount p i s
  let N:=actualPalmMarkedCompensatedCount p j s
  let M':=actualPalmMarkedCompensatedCount p i t
  let N':=actualPalmMarkedCompensatedCount p j t
  have hM:=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s
  have hN:=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j s
  have hM':=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i t
  have hN':=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j t
  have hMN:Integrable (fun a=>M a*N a) μ:=hM.integrable_mul hN
  have h1:Integrable (fun a=>M a*(N' a-N a)) μ:=hM.integrable_mul (hN'.sub hN)
  have h2:Integrable (fun a=>N a*(M' a-M a)) μ:=hN.integrable_mul (hM'.sub hM)
  have h3:Integrable (fun a=>(M' a-M a)*(N' a-N a)) μ:=(hM'.sub hM).integrable_mul (hN'.sub hN)
  have H1:=actualPalmMarkedRawPastRawIncrementZero ρ hρ hρ1 p hp hpos i j s t hst
  have H2:=actualPalmMarkedRawPastRawIncrementZero ρ hρ hρ1 p hp hpos j i s t hst
  change (∫a,M a*(N' a-N a) ∂μ)=0 at H1
  change (∫a,N a*(M' a-M a) ∂μ)=0 at H2
  calc
    _=∫a,M a*N a+M a*(N' a-N a)+N a*(M' a-M a)+(M' a-M a)*(N' a-N a) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by dsimp [M,N,M',N'];ring)
    _=(∫a,M a*N a ∂μ)+(∫a,M a*(N' a-N a) ∂μ)+(∫a,N a*(M' a-M a) ∂μ)+(∫a,(M' a-M a)*(N' a-N a) ∂μ):=by
      have Hsum:Integrable (fun a=>M a*N a+M a*(N' a-N a)) μ:=hMN.add h1
      have Hsum':Integrable (fun a=>M a*N a+M a*(N' a-N a)+N a*(M' a-M a)) μ:=Hsum.add h2
      rw [integral_add Hsum' h3,integral_add Hsum h2,integral_add hMN h1]
    _=_:=by rw [H1,H2,add_zero,add_zero]

theorem actualPalmMarkedRawMartingaleInitialZeroAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,actualPalmMarkedCompensatedCount p i 0 a=0:=by
  filter_upwards [actualPalmMarkedCountInitialZeroAE ρ hρ hρ1 p hp,
    actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i] with a h0 ha
  simp [actualPalmMarkedCompensatedCount,h0,ha 0,actualPalmMarkedIntegratedRate]

theorem actualPalmMarkedRawMartingaleCovarianceMesh (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (T:NNReal) (N n:ℕ) (hN:T≤N) (hn:0<n):
    (∫a,actualPalmMarkedCompensatedMeshCovariation p a T N n i j ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ∫a,actualPalmMarkedCompensatedCount p i T a*actualPalmMarkedCompensatedCount p j T a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let t:=actualPalmMarkedClippedMeshTime T n
  let f:=fun k:ℕ=>∫a,actualPalmMarkedCompensatedCount p i (t k) a*actualPalmMarkedCompensatedCount p j (t k) a ∂μ
  unfold actualPalmMarkedCompensatedMeshCovariation
  rw [integral_finset_sum]
  · have he:∀k:ℕ,(∫a,(actualPalmMarkedCompensatedCount p i (t (k+1)) a-actualPalmMarkedCompensatedCount p i (t k) a)*
        (actualPalmMarkedCompensatedCount p j (t (k+1)) a-actualPalmMarkedCompensatedCount p j (t k) a) ∂μ)=f (k+1)-f k:=by
      intro k
      have H:=actualPalmMarkedRawMartingaleCovarianceAdd ρ hρ hρ1 p hp hpos i j (t k) (t (k+1)) (actualPalmMarkedClippedMeshTimeMono T n (Nat.le_succ k))
      change f (k+1)=f k+_ at H
      linarith
    change (∑k∈range (N*n),∫a,(actualPalmMarkedCompensatedCount p i (t (k+1)) a-actualPalmMarkedCompensatedCount p i (t k) a)*
        (actualPalmMarkedCompensatedCount p j (t (k+1)) a-actualPalmMarkedCompensatedCount p j (t k) a) ∂μ)=_
    simp_rw [he]
    rw [Finset.sum_range_sub]
    unfold f t
    rw [actualPalmMarkedClippedMeshTimeEnd T N n hN hn,actualPalmMarkedClippedMeshTimeZero]
    have H0:(∫a,actualPalmMarkedCompensatedCount p i 0 a*actualPalmMarkedCompensatedCount p j 0 a ∂μ)=0:=by
      rw [←integral_zero (μ:=μ) (G:=ℝ)];apply integral_congr_ae
      filter_upwards [actualPalmMarkedRawMartingaleInitialZeroAE ρ hρ hρ1 p hp hpos i] with a ha
      simp [ha]
    rw [H0,sub_zero]
  · intro k _
    exact ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (t (k+1))).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (t k))).integrable_mul
      ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j (t (k+1))).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j (t k)))

#print axioms actualPalmMarkedRawPastRawIncrementZero
#print axioms actualPalmMarkedRawMartingaleCovarianceAdd
#print axioms actualPalmMarkedRawMartingaleInitialZeroAE
#print axioms actualPalmMarkedRawMartingaleCovarianceMesh
end
end ASEPTwoPin
