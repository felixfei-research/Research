import ASEPGenericScaledEndpointMomentBound
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
def asepScaledBlockIncrement {Ω:Type*} (F:Fin 2→NNReal→Ω→ℝ) (T:ℕ→NNReal) (m:ℕ) (r:ℝ) (z:Ω) (i:Fin m×Fin 2):ℝ:=
  r⁻¹*(F i.2 ((r^2).toNNReal*T (i.1.val+1)) z-F i.2 ((r^2).toNNReal*T i.1.val) z)
theorem asepScaledBlockIncrementMomentBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F:Fin 2→NNReal→Ω→ℝ) (hF:∀k t,MemLp (F k t) 2 μ) (h0:∀k,∀ᵐz∂μ,F k 0 z=0)
    (c:Fin 2→ℝ) (hc:∀k,0≤c k) (hM:∀k,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F k T z)^2 ∂μ)) atTop (𝓝 (c k)))
    (m:ℕ)(T:ℕ→NNReal):
    (∀r i,MemLp (fun z=>asepScaledBlockIncrement F T m r z i) 2 μ)∧
    ∃C:ℝ,0≤C∧∀ᶠr:ℝ in atTop,(∑i:Fin m×Fin 2,∫z,(asepScaledBlockIncrement F T m r z i)^2 ∂μ)≤C:=by
  have hL(r:ℝ)(i:Fin m×Fin 2):MemLp (fun z=>asepScaledBlockIncrement F T m r z i) 2 μ:=((hF _ _).sub (hF _ _)).const_mul _
  refine ⟨hL,∑i:Fin m×Fin 2,2*((T (i.1.val+1):ℝ)+(T i.1.val:ℝ))*(c i.2+1),Finset.sum_nonneg fun i _=>by have H:=hc i.2;positivity,?_⟩
  have H(i:Fin m×Fin 2):∀ᶠr:ℝ in atTop,(∫z,(asepScaledBlockIncrement F T m r z i)^2 ∂μ)≤2*((T (i.1.val+1):ℝ)+(T i.1.val:ℝ))*(c i.2+1):=by
    have h1:=asepGenericScaledEndpointMomentBound μ (F i.2) (h0 i.2) (c i.2) (hc i.2) (hM i.2) (T (i.1.val+1))
    have h2:=asepGenericScaledEndpointMomentBound μ (F i.2) (h0 i.2) (c i.2) (hc i.2) (hM i.2) (T i.1.val)
    filter_upwards [h1,h2] with r hr hs
    let A:=fun z=>r⁻¹*F i.2 ((r^2).toNNReal*T (i.1.val+1)) z
    let B:=fun z=>r⁻¹*F i.2 ((r^2).toNNReal*T i.1.val) z
    have hAI:Integrable (fun z=>(A z)^2) μ:=(memLp_two_iff_integrable_sq ((hF _ _).const_mul _).aestronglyMeasurable).mp ((hF _ _).const_mul _)
    have hBI:Integrable (fun z=>(B z)^2) μ:=(memLp_two_iff_integrable_sq ((hF _ _).const_mul _).aestronglyMeasurable).mp ((hF _ _).const_mul _)
    calc
      _≤∫z,2*((A z)^2+(B z)^2) ∂μ:=by
        apply integral_mono ((memLp_two_iff_integrable_sq (hL r i).aestronglyMeasurable).mp (hL r i)) ((hAI.add hBI).const_mul _)
        intro z
        change (asepScaledBlockIncrement F T m r z i)^2≤2*((A z)^2+(B z)^2)
        have he:asepScaledBlockIncrement F T m r z i=A z-B z:=by unfold asepScaledBlockIncrement A B;ring
        rw [he]
        nlinarith [sq_nonneg (A z+B z)]
      _=2*((∫z,(A z)^2 ∂μ)+(∫z,(B z)^2 ∂μ)):=by rw [integral_const_mul,integral_add hAI hBI]
      _≤_:=by change (∫z,(A z)^2 ∂μ)≤_ at hr;change (∫z,(B z)^2 ∂μ)≤_ at hs;nlinarith
  have HH:∀ᶠr:ℝ in atTop,∀i:Fin m×Fin 2,(∫z,(asepScaledBlockIncrement F T m r z i)^2 ∂μ)≤2*((T (i.1.val+1):ℝ)+(T i.1.val:ℝ))*(c i.2+1):=by rw [eventually_all];exact H
  exact HH.mono fun r hr=>Finset.sum_le_sum fun i _=>hr i
#print axioms asepScaledBlockIncrementMomentBound
end
end ASEPTwoPin
