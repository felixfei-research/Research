import ASEP1DGenericCharacteristicInitialUnweight
open Classical Finset BigOperators MeasureTheory Set Filter Topology ProbabilityTheory ENNReal
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem genericCompensatedCharacteristicInitialLimit {Ω:Type*} [MeasurableSpace Ω]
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
    (Z:ℕ→Ω→ℂ) (hZ:∀m k,@StronglyMeasurable Ω ℂ _ (past m k) (Z m)) (hZn:∀m,∀ᵐa∂μ,‖Z m a‖≤1)
    (hBracket:Tendsto (fun m=>∫a,|(∑k∈Finset.range (N m),d m k a)-Q| ∂μ) atTop (𝓝 0)):
    Tendsto (fun m=>‖(∫a,Z m a*asepCharacteristicPhase (∑k∈Finset.range (N m),x m k a)∂μ)-(Real.exp (-Q):ℂ)*(∫a,Z m a∂μ)‖) atTop (𝓝 0):=by
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun m=>Real.exp (-Q)*(Real.exp B*
    (∑k∈Finset.range (N m),∫a,4*|x m k a|^3+4*d m k a*|x m k a|+(d m k a)^2 ∂μ)+Real.exp B*
    (∫a,|(∑k∈Finset.range (N m),d m k a)-Q| ∂μ)))
  · intro m
    have hZm:AEStronglyMeasurable (Z m) μ:=((hZ m 0).mono (hpast m 0)).aestronglyMeasurable
    have hZI:Integrable (Z m) μ:=Integrable.of_bound hZm 1 (hZn m)
    have H:=genericCharacteristicInitialUnweight μ (fun a=>Z m a*asepCharacteristicPhase (∑k∈Finset.range (N m),x m k a)) _ (hZm.mul (hχ m)) (hq m)
      (by filter_upwards [hZn m] with a ha;rw [norm_mul,asepCharacteristicPhaseNorm,mul_one];exact ha) (Z m) hZI B Q hQ (hSum m _ le_rfl) (hE m)
    have R:=genericCompensatedRowInitialError μ (x m) (d m) (N m) B hB (past m) (hpast m)
      (hx m) (hd m) (hx2 m) (herr m) (hd0 m) (hMean m) (hVar m) (hF m) (Z m) (hZ m) (hZn m) (hSum m)
    simp only [asepCompensatedCharacteristicRow] at R
    simp only [mul_assoc,Complex.ofReal_sum] at H R ⊢
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right R _) (Real.exp_nonneg _))
  · simpa using (((hError.const_mul (Real.exp B)).add (hBracket.const_mul (Real.exp B))).const_mul (Real.exp (-Q)))

#print axioms genericCompensatedCharacteristicInitialLimit
end
end ASEP1D
