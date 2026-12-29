import ASEPActualPalmMarkedMeshCompensatedCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedCompensatedMeshCovariation (p:Fin 4→ℝ) (a:ActualPalmMarkedRealTimePath) (t:NNReal) (N n:ℕ) (i j:Fin 4):ℝ:=
  ∑k∈range (N*n),
    (actualPalmMarkedCompensatedCount p i (actualPalmMarkedClippedMeshTime t n (k+1)) a-
      actualPalmMarkedCompensatedCount p i (actualPalmMarkedClippedMeshTime t n k) a)*
    (actualPalmMarkedCompensatedCount p j (actualPalmMarkedClippedMeshTime t n (k+1)) a-
      actualPalmMarkedCompensatedCount p j (actualPalmMarkedClippedMeshTime t n k) a)

theorem actualPalmMarkedCompensatedMeshCovariationExact (p:Fin 4→ℝ) (a:ActualPalmMarkedRealTimePath) (t:NNReal) (N n:ℕ) (i j:Fin 4)
    (ha:∀l:Fin 4,∀s:NNReal,actualPalmMarkedAdaptedCumulativeRate p l s a=actualPalmMarkedIntegratedRate p l 0 s a):
    actualPalmMarkedCompensatedMeshCovariation p a t N n i j=
      ∑k∈range (N*n),(actualPalmMarkedMeshCountInc a t n k i-actualPalmMarkedMeshRateInc p a t n k i)*
        (actualPalmMarkedMeshCountInc a t n k j-actualPalmMarkedMeshRateInc p a t n k j):=by
  unfold actualPalmMarkedCompensatedMeshCovariation
  apply Finset.sum_congr rfl
  intro k _
  unfold actualPalmMarkedCompensatedCount actualPalmMarkedMeshCountInc actualPalmMarkedMeshRateInc
  simp_rw [ha]
  ring

theorem actualPalmMarkedCountQuadraticCovariationAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∃M:ℕ,0<M∧∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀N:ℕ,∀t:NNReal,t≤N→∀i j:Fin 4,
        Tendsto (fun k:ℕ=>actualPalmMarkedCompensatedMeshCovariation p a t N (M*2^k) i j) atTop
          (𝓝 (if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0)):=by
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  obtain ⟨M,hM⟩:=exists_nat_gt (2*C+1)
  have hM0:0<M:=by
    have H:0<(M:ℝ):=lt_of_le_of_lt (by positivity) hM
    exact_mod_cast H
  have hsmall:C/(M:ℝ)≤1/2:=by apply (div_le_iff₀ (by positivity:(0:ℝ)<M)).mpr;linarith
  refine ⟨M,hM0,?_⟩
  have HD:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀N:ℕ,∀ᶠk:ℕ in atTop,a∉actualPalmMarkedDoubleMeshEvent N (M*2^k):=by
    rw [ae_all_iff]
    intro N
    exact actualPalmMarkedDoubleDyadicMeshEventuallyAE ρ hρ hρ1 p hp N M hM0 hsmall
  have HA:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀i:Fin 4,∀s:NNReal,actualPalmMarkedAdaptedCumulativeRate p i s a=actualPalmMarkedIntegratedRate p i 0 s a:=by
    rw [ae_all_iff]
    intro i
    exact actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i
  filter_upwards [HD,HA,actualPalmMarkedCountInitialZeroAE ρ hρ hρ1 p hp] with a hd ha h0
  intro N t hN i j
  let B:ℝ:=(actualPalmMarkedCountRegularization a t i:ℝ)*p j+(actualPalmMarkedCountRegularization a t j:ℝ)*p i+(t:ℝ)*p i*p j
  have hT:Tendsto (fun k:ℕ=>B/((M*2^k:ℕ):ℝ)) atTop (𝓝 0):=by
    have H:Tendsto (fun k:ℕ=>(M:ℝ)*(2:ℝ)^k) atTop atTop:=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop (H.congr' (Eventually.of_forall fun k=>by push_cast;rfl))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK⟩:=eventually_atTop.mp (hd N)
  obtain ⟨L,hL⟩:=eventually_atTop.mp (hT.eventually (Iio_mem_nhds hε))
  refine ⟨max K L,fun k hk=>?_⟩
  have hkK:K≤k:=(le_max_left _ _).trans hk
  have hkL:L≤k:=(le_max_right _ _).trans hk
  rw [Real.dist_eq,actualPalmMarkedCompensatedMeshCovariationExact p a t N (M*2^k) i j ha]
  exact (actualPalmMarkedMeshCompensatedCovarianceError p hp a t N (M*2^k) hN (Nat.mul_pos hM0 (by positivity)) h0 (hK k hkK) i j).trans_lt (hL k hkL)

#print axioms actualPalmMarkedCompensatedMeshCovariationExact
#print axioms actualPalmMarkedCountQuadraticCovariationAE
end
end ASEPTwoPin
