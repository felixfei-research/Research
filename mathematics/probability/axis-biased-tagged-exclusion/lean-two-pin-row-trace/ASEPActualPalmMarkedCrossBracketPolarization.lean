import ASEPActualPalmMarkedBracketUniformScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedNaturalMartingaleCongrAE (μ:Measure ActualPalmMarkedRealTimePath)
    (f g:NNReal→ActualPalmMarkedRealTimePath→ℝ) (hf:actualPalmMarkedNaturalMartingaleProperty μ f)
    (hAd:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (g t))
    (h:∀t,f t=ᵐ[μ]g t):actualPalmMarkedNaturalMartingaleProperty μ g:=by
  refine ⟨hAd,fun t=>(hf.2.1 t).congr (h t),?_⟩
  intro s t hst B hB
  rw [←integral_congr_ae (ae_restrict_of_ae (h t)),←integral_congr_ae (ae_restrict_of_ae (h s))]
  exact hf.2.2 s t hst B hB

theorem actualPalmMarkedCrossBracketPolarization (μ:Measure ActualPalmMarkedRealTimePath)
    (M N D B C E:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hM:actualPalmMarkedNaturalMartingaleProperty μ M) (hN:actualPalmMarkedNaturalMartingaleProperty μ N)
    (hB:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (B t))
    (hC:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (C t))
    (hE:∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (E t))
    (hMB:actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(M t a)^2-B t a))
    (hNC:actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(N t a)^2-C t a))
    (hDE:actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(D t a)^2-E t a))
    (hD:∀t,D t=ᵐ[μ]fun a=>M t a-N t a):
    actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>M t a*N t a-(B t a+C t a-E t a)/2):=by
  let f:=fun t a=>((M t a)^2-B t a)+((N t a)^2-C t a)-((D t a)^2-E t a)
  have hf:actualPalmMarkedNaturalMartingaleProperty μ f:=by
    have H:=actualPalmMarkedNaturalMartingaleAdd μ _ _
      (actualPalmMarkedNaturalMartingaleAdd μ _ _ hMB hNC)
      (actualPalmMarkedNaturalMartingaleScale μ _ hDE (-1))
    convert H using 1
    funext t a
    unfold f
    ring
  apply actualPalmMarkedNaturalMartingaleCongrAE μ (fun t a=>(1/2:ℝ)*f t a) _
    (actualPalmMarkedNaturalMartingaleScale μ f hf (1/2))
  · intro t
    have H:=((hB t).add (hC t)).sub (hE t)
    have hConst:@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (fun _:ActualPalmMarkedRealTimePath=>(2:ℝ)⁻¹):=stronglyMeasurable_const
    simpa only [div_eq_mul_inv] using ((hM.1 t).mul (hN.1 t)).sub (H.mul hConst)
  · intro t
    filter_upwards [hD t] with a ha
    unfold f
    rw [ha]
    ring

#print axioms actualPalmMarkedNaturalMartingaleCongrAE
#print axioms actualPalmMarkedCrossBracketPolarization
end
end ASEPTwoPin
