import ASEPFiniteRangeMarkedIntervalMeshCovarianceError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepFiniteRangeMarkedIntervalCompensatedMeshCovariation (D:Finset Site) (p:Site→ℝ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (N n:ℕ) (i j:{z:Site // z∈D}):ℝ:=
  ∑k∈range (N*n),
    (asepFiniteRangeMarkedCompensatedCount D p i (asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1)) a-
      asepFiniteRangeMarkedCompensatedCount D p i (asepFiniteRangeMarkedIntervalMeshTime D s t n k) a)*
    (asepFiniteRangeMarkedCompensatedCount D p j (asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1)) a-
      asepFiniteRangeMarkedCompensatedCount D p j (asepFiniteRangeMarkedIntervalMeshTime D s t n k) a)

theorem asepFiniteRangeMarkedIntervalCompensatedMeshCovariationExact (D:Finset Site) (p:Site→ℝ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (N n:ℕ) (i j:{z:Site // z∈D})
    (ha:∀l:{z:Site // z∈D},∀s:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p l s a=asepFiniteRangeMarkedIntegratedRate D p l 0 s a):
    asepFiniteRangeMarkedIntervalCompensatedMeshCovariation D p a s t N n i j=
      ∑k∈range (N*n),(asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k i-asepFiniteRangeMarkedIntervalMeshRateInc D p a s t n k i)*
        (asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k j-asepFiniteRangeMarkedIntervalMeshRateInc D p a s t n k j):=by
  unfold asepFiniteRangeMarkedIntervalCompensatedMeshCovariation
  apply Finset.sum_congr rfl
  intro k _
  unfold asepFiniteRangeMarkedCompensatedCount asepFiniteRangeMarkedIntervalMeshCountInc asepFiniteRangeMarkedIntervalMeshRateInc
  simp_rw [ha]
  ring

theorem asepFiniteRangeMarkedIntervalCountQuadraticCovariationAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    :
    ∃M:ℕ,0<M∧∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀N:ℕ,∀s t:NNReal,s≤t→t≤N→∀i j:{z:Site // z∈D},
        Tendsto (fun k:ℕ=>asepFiniteRangeMarkedIntervalCompensatedMeshCovariation D p a s t N (M*2^k) i j) atTop
          (𝓝 (if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) else 0)):=by
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  obtain ⟨M,hM⟩:=exists_nat_gt (2*C+1)
  have hM0:0<M:=by
    have H:0<(M:ℝ):=lt_of_le_of_lt (by positivity) hM
    exact_mod_cast H
  have hsmall:C/(M:ℝ)≤1/2:=by apply (div_le_iff₀ (by positivity:(0:ℝ)<M)).mpr;linarith
  refine ⟨M,hM0,?_⟩
  have HD:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀N:ℕ,∀ᶠk:ℕ in atTop,a∉asepFiniteRangeMarkedDoubleMeshEvent D N (M*2^k):=by
    rw [ae_all_iff]
    intro N
    exact asepFiniteRangeMarkedDoubleDyadicMeshEventuallyAE D ρ hρ hρ1 p hp N M hM0 hsmall
  have HA:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀i:{z:Site // z∈D},∀s:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p i s a=asepFiniteRangeMarkedIntegratedRate D p i 0 s a:=by
    rw [ae_all_iff]
    intro i
    exact asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i
  filter_upwards [HD,HA] with a hd ha
  intro N s t hst hN i j
  let B:ℝ:=(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)*p j+(asepFiniteRangeMarkedCountRegularization D a t j:ℝ)*p i+(t:ℝ)*p i*p j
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
  rw [Real.dist_eq,asepFiniteRangeMarkedIntervalCompensatedMeshCovariationExact D p a s t N (M*2^k) i j ha]
  exact (asepFiniteRangeMarkedIntervalMeshCompensatedCovarianceError D p hp a s t hst N (M*2^k) hN (Nat.mul_pos hM0 (by positivity)) (hK k hkK) i j).trans_lt (hL k hkL)


#print axioms asepFiniteRangeMarkedIntervalCompensatedMeshCovariationExact
#print axioms asepFiniteRangeMarkedIntervalCountQuadraticCovariationAE
end
end ASEPTwoPin
