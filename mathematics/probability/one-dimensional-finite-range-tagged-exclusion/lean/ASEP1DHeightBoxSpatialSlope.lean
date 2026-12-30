import ASEP1DHeightStepIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
theorem heightBoxTimeSlope_weightedEndpoints (N:ℕ) (y c:ℝ) (V:Finset ℤ) (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (f:ℤ→ℝ):
    ∑k∈V,heightBoxTimeSlope N y c k*f k=c*(f (⌊y⌋+(N:ℤ))-f ⌊y⌋)/N:=by
  have hm:⌊y⌋∈V:=hV (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hb:⌊y⌋+(N:ℤ)∈V:=hV (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  simp_rw [heightBoxTimeSlope_floor]
  have he(k:ℤ):c*((if k=⌊y⌋+(N:ℤ) then 1 else 0)-(if k=⌊y⌋ then 1 else 0))/N*f k=
      c/N*((if k=⌊y⌋+(N:ℤ) then f k else 0)-(if k=⌊y⌋ then f k else 0)):=by
    split_ifs <;> ring
  simp_rw [he]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos hb,Finset.sum_ite_eq',if_pos hm]
  ring
theorem heightBoxTimeSlope_centeredDerivative (S V:Finset ℤ) (N:ℕ) (hN:0<N) (ρ:ℝ) (p:ℤ→ℝ)
    (y c:ℝ) (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (hs:∀x z:ℤ,x≤z→actualCenteredHeight S ρ p a z t-actualCenteredHeight S ρ p a x t=
      -(∑k∈Finset.Ioc x z,labCenteredOcc ρ (actualLabOccupation S a t) k)):
    ∑k∈V,heightBoxTimeSlope N y c k*actualCenteredHeight S ρ p a k t=
      -c*(∑k∈V,heightBoxDerivativeWeight N y k*labCenteredOcc ρ (actualLabOccupation S a t) k):=by
  rw [heightBoxTimeSlope_weightedEndpoints N y c V hV,hs ⌊y⌋ (⌊y⌋+(N:ℤ)) (by omega)]
  have he: ∑k∈V,heightBoxDerivativeWeight N y k*labCenteredOcc ρ (actualLabOccupation S a t) k=
      (1/(N:ℝ))*(∑k∈Finset.Ioc ⌊y⌋ (⌊y⌋+(N:ℤ)),labCenteredOcc ρ (actualLabOccupation S a t) k):=by
    rw [Finset.mul_sum]
    have hh:Finset.Ioc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V:=fun k hk=>hV (Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hk).1.le,(Finset.mem_Ioc.mp hk).2⟩)
    rw [←Finset.sum_subset hh (fun k _ hk=>by rw [heightBoxDerivativeWeight,if_neg (fun h=>hk (Finset.mem_Ioc.mpr h)),zero_mul])]
    apply Finset.sum_congr rfl
    intro k hk
    rw [heightBoxDerivativeWeight,if_pos (Finset.mem_Ioc.mp hk)]
  rw [he]
  ring
#print axioms heightBoxTimeSlope_weightedEndpoints
#print axioms heightBoxTimeSlope_centeredDerivative
end
end ASEP1D
