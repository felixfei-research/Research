import ASEP1DSpatialGridExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem spatialMax_scaledLimit {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (X:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (B:ℝ) (hB0:0≤B) (hB:∀i a,|X i a|≤B)
    (V:ℝ) (hV:0≤V) (hVar:∀n,(∫a,(spatialPartial X n a)^2∂μ)≤V*(n:ℝ)):
    Tendsto (fun N:ℕ=>(∫a,spatialMax X N a∂μ)/(N:ℝ)) atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun N=>ha.trans_le (div_nonneg (integral_nonneg (spatialMax_nonneg X N)) (Nat.cast_nonneg _))
  · intro ε hε
    obtain ⟨K,hK⟩:=exists_nat_gt (4*B/ε+1)
    have hK0:0<K:=by
      have H:0≤4*B/ε:=div_nonneg (by positivity) hε.le
      by_contra! h
      have :K=0:=by omega
      simp [this] at hK
      linarith
    have hKr:0<(K:ℝ):=by exact_mod_cast hK0
    have hKB:B<(K:ℝ)*ε/4:=by
      have H:4*B/ε<(K:ℝ):=by linarith
      have HH:4*B<(K:ℝ)*ε:=(div_lt_iff₀ hε).1 H
      linarith
    obtain ⟨L,hL⟩:=exists_nat_gt (max (K:ℝ) (max (4*B/ε+1) (32*(((K+1:ℕ):ℝ)^2)*V/ε^2+1)))
    filter_upwards [eventually_ge_atTop L] with N hN
    have hLN:(L:ℝ)≤(N:ℝ):=by exact_mod_cast hN
    have hNK:(K:ℝ)≤(N:ℝ):=(le_max_left _ _).trans (hL.le.trans hLN)
    have hN0:0<(N:ℝ):=hKr.trans_le hNK
    have hNB:4*B/ε+1<(N:ℝ):=(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hL.trans_le hLN))
    have hNV:32*(((K+1:ℕ):ℝ)^2)*V/ε^2+1<(N:ℝ):=(le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hL.trans_le hLN))
    have hBsmall:B<(N:ℝ)*ε/4:=by
      have H:4*B/ε<(N:ℝ):=by linarith
      have HH:4*B<(N:ℝ)*ε:=(div_lt_iff₀ hε).1 H
      linarith
    have hdiv:((N/K:ℕ):ℝ)≤(N:ℝ)/(K:ℝ):=by
      apply (le_div_iff₀ hKr).2
      exact_mod_cast Nat.div_mul_le_self N K
    have hdivB:((N/K:ℕ):ℝ)*B≤(N:ℝ)*B/(K:ℝ):=by
      calc
        _≤((N:ℝ)/(K:ℝ))*B:=mul_le_mul_of_nonneg_right hdiv hB0
        _=_:=by ring
    have hdivB':(N:ℝ)*B/(K:ℝ)<(N:ℝ)*ε/4:=by
      apply (div_lt_iff₀ hKr).2
      nlinarith only [mul_lt_mul_of_pos_left hKB hN0]
    have hN2:32*(((K+1:ℕ):ℝ)^2)*V<(N:ℝ)*ε^2:=(div_lt_iff₀ (sq_pos_of_pos hε)).1 (by linarith)
    have hroot:=Real.sq_sqrt (show 0≤V*((N+K:ℕ):ℝ) by positivity)
    have hQ:(((K+1:ℕ):ℝ)*Real.sqrt (V*((N+K:ℕ):ℝ)))^2 < ((N:ℝ)*ε/4)^2:=by
      rw [mul_pow,hroot]
      have hA:V*((N+K:ℕ):ℝ)≤V*(2*(N:ℝ)):=mul_le_mul_of_nonneg_left (by push_cast;linarith) hV
      have hA2:=mul_le_mul_of_nonneg_left hA (sq_nonneg ((K+1:ℕ):ℝ))
      have hA3:=mul_lt_mul_of_pos_left hN2 hN0
      nlinarith only [hA2,hA3]
    have hQ2:((K+1:ℕ):ℝ)*Real.sqrt (V*((N+K:ℕ):ℝ)) < (N:ℝ)*ε/4:=by
      have hPos:0<(N:ℝ)*ε/4:=by positivity
      nlinarith only [hQ,sq_nonneg (((K+1:ℕ):ℝ)*Real.sqrt (V*((N+K:ℕ):ℝ))-(N:ℝ)*ε/4),hPos,
        mul_nonneg (show 0≤((K+1:ℕ):ℝ) by positivity) (Real.sqrt_nonneg (V*((N+K:ℕ):ℝ)))]
    apply (div_lt_iff₀ hN0).2
    have H:=spatialMax_gridExpected μ X hX B hB0 hB V hV hVar N K hK0
    push_cast at H hQ2
    nlinarith only [H,hQ2,hdivB,hdivB',hBsmall,mul_pos hN0 hε]
#print axioms spatialMax_scaledLimit
end
end ASEP1D
