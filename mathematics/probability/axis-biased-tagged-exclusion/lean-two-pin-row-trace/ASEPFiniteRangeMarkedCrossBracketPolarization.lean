import ASEPFiniteRangeMarkedNaturalMartingaleLinear
import ASEPActualPalmMarkedBracketUniformScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeMarkedNaturalMartingaleCongrAE (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D))
    (f g:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hf:asepFiniteRangeMarkedNaturalMartingaleProperty D μ f)
    (hAd:∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (g t))
    (h:∀t,f t=ᵐ[μ]g t):asepFiniteRangeMarkedNaturalMartingaleProperty D μ g:=by
  refine ⟨hAd,fun t=>(hf.2.1 t).congr (h t),?_⟩
  intro s t hst B hB
  rw [←integral_congr_ae (ae_restrict_of_ae (h t)),←integral_congr_ae (ae_restrict_of_ae (h s))]
  exact hf.2.2 s t hst B hB

theorem asepFiniteRangeMarkedCrossBracketPolarization (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D))
    (M N W B C E:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M) (hN:asepFiniteRangeMarkedNaturalMartingaleProperty D μ N)
    (hB:∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (B t))
    (hC:∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (C t))
    (hE:∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (E t))
    (hMB:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(M t a)^2-B t a))
    (hNC:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(N t a)^2-C t a))
    (hDE:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(W t a)^2-E t a))
    (hD:∀t,W t=ᵐ[μ]fun a=>M t a-N t a):
    asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>M t a*N t a-(B t a+C t a-E t a)/2):=by
  let f:=fun t a=>((M t a)^2-B t a)+((N t a)^2-C t a)-((W t a)^2-E t a)
  have hf:asepFiniteRangeMarkedNaturalMartingaleProperty D μ f:=by
    have H:=asepFiniteRangeMarkedNaturalMartingaleAdd D μ _ _
      (asepFiniteRangeMarkedNaturalMartingaleAdd D μ _ _ hMB hNC)
      (asepFiniteRangeMarkedNaturalMartingaleScale D μ _ hDE (-1))
    convert H using 1
    funext t a
    unfold f
    ring
  apply asepFiniteRangeMarkedNaturalMartingaleCongrAE D μ (fun t a=>(1/2:ℝ)*f t a) _
    (asepFiniteRangeMarkedNaturalMartingaleScale D μ f hf (1/2))
  · intro t
    have H:=((hB t).add (hC t)).sub (hE t)
    have hConst:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D t) (fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(2:ℝ)⁻¹):=stronglyMeasurable_const
    simpa only [div_eq_mul_inv] using ((hM.1 t).mul (hN.1 t)).sub (H.mul hConst)
  · intro t
    filter_upwards [hD t] with a ha
    unfold f
    rw [ha]
    ring

#print axioms asepFiniteRangeMarkedNaturalMartingaleCongrAE
#print axioms asepFiniteRangeMarkedCrossBracketPolarization
end
end ASEPTwoPin
