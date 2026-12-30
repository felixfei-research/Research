import ASEPGenericMartingaleCharacteristicUnweight
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericCompensatedCharacteristicLimit {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (x d:ℕ→ℕ→Ω→ℝ) (N:ℕ→ℕ) (B Q:ℝ) (hQ:Q≤B) (hB:0≤B)
    (past:ℕ→ℕ→MeasurableSpace Ω) (hpast:∀m k,past m k≤‹MeasurableSpace Ω›)
    (hx:∀m k,k<N m→Integrable (x m k) μ)
    (hd:∀m k,k<N m→Integrable (d m k) μ)
    (hx2:∀m k,k<N m→Integrable (fun a=>(x m k a)^2) μ)
    (herr:∀m k,k<N m→Integrable (fun a=>4*|x m k a|^3+4*d m k a*|x m k a|+(d m k a)^2) μ)
    (hd0:∀m k,k<N m→∀ᵐa∂μ,0≤d m k a∧d m k a≤1)
    (hMean:∀m k,k<N m→∀A:Set Ω,@MeasurableSet Ω (past m k) A→∫a in A,x m k a ∂μ=0)
    (hVar:∀m k,k<N m→∀A:Set Ω,@MeasurableSet Ω (past m k) A→∫a in A,d m k a-(x m k a)^2/2 ∂μ=0)
    (hF:∀m k,k≤N m→@StronglyMeasurable Ω ℂ _ (past m k) (asepCompensatedCharacteristicRow (x m) (d m) k))
    (hSum:∀m k,k≤N m→∀ᵐa∂μ,∑j∈Finset.range k,d m j a≤B)
    (hχ:∀m,AEStronglyMeasurable (fun a=>asepCharacteristicPhase (∑k∈Finset.range (N m),x m k a)) μ)
    (hq:∀m,AEStronglyMeasurable (fun a=>∑k∈Finset.range (N m),d m k a) μ)
    (hE:∀m,Integrable (fun a=>|(∑k∈Finset.range (N m),d m k a)-Q|) μ)
    (hError:Tendsto (fun m=>∑k∈Finset.range (N m),∫a,4*|x m k a|^3+4*d m k a*|x m k a|+(d m k a)^2 ∂μ) atTop (𝓝 0))
    (hBracket:Tendsto (fun m=>∫a,|(∑k∈Finset.range (N m),d m k a)-Q| ∂μ) atTop (𝓝 0)):
    Tendsto (fun m=>∫a,asepCharacteristicPhase (∑k∈Finset.range (N m),x m k a) ∂μ) atTop (𝓝 (Real.exp (-Q):ℂ)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun m=>Real.exp (-Q)*(Real.exp B*
    (∑k∈Finset.range (N m),∫a,4*|x m k a|^3+4*d m k a*|x m k a|+(d m k a)^2 ∂μ)+Real.exp B*
    (∫a,|(∑k∈Finset.range (N m),d m k a)-Q| ∂μ)))
  · intro m
    have H:=asepGenericCharacteristicUnweight μ _ _ (hχ m) (hq m)
      (Filter.Eventually.of_forall fun a=>asepCharacteristicPhaseNorm _) B Q hQ (hSum m _ le_rfl) (hE m)
    have R:=asepGenericCompensatedRowError μ (x m) (d m) (N m) B hB (past m) (hpast m)
      (hx m) (hd m) (hx2 m) (herr m) (hd0 m) (hMean m) (hVar m) (hF m) (hSum m)
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right R _) (Real.exp_nonneg _))
  · simpa using (((hError.const_mul (Real.exp B)).add (hBracket.const_mul (Real.exp B))).const_mul (Real.exp (-Q)))

#print axioms asepGenericCompensatedCharacteristicLimit
end
end ASEPTwoPin
