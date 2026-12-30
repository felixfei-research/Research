import ASEP1DLeftVacancyFrontStopReadyLower
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem leftVacancyFront_deterministicReady (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hm:(∑z∈S,p z*(z:ℝ))<0)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q N K R:ℕ)
    (hQ:2*L<(Q:ℤ)) (hQR:Q≤R) (hNK:N<K) (hKR:K≤R)
    (T h:NNReal) (hT:0<T) (hh:0<h) (hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B)
    (hinit:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,solidNeighborhood Q (actualAmbientOrderEnvAdapted S 0 ω)∧vacancyFrontNat R (reflectConfig (actualAmbientOrderEnvAdapted S 0 ω))=N):
    (1/2:ℝ)*(1-(N:ℝ)/K-(N:ℝ)/(-(∑z∈S,p z*(z:ℝ))*(T:ℝ)))*(pathLaw S ρ hρ hρ1 p hp).real B≤
      ∑k∈Finset.range (⌈(T:ℝ)/(h:ℝ)⌉₊+1),∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S ((k:NNReal)*h) ω) ∂pathLaw S ρ hρ hρ1 p hp:=by
  have hK0:0<(K:ℝ):=by exact_mod_cast (show 0<K by omega)
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  let C:ℝ:=1+1/(K:ℝ)+1/(-(∑z∈S,p z*(z:ℝ))*(T:ℝ))
  have hC:0<C:=by unfold C;have H:0< -(∑z∈S,p z*(z:ℝ))*(T:ℝ):=mul_pos (neg_pos.mpr hm) hT0;positivity
  apply _root_.le_of_forall_pos_le_add
  intro ε hε
  have H:=leftVacancyFrontStop_readyLower S hS ρ hρ hρ1 p hp hpos hm L hL hZ Q N K R hQ hQR hNK hKR T hT B hB hinit (ε/C) (div_pos hε hC)
  obtain ⟨n,hn⟩:=H.exists
  have H2:=ambientCoarseReady_transfer S hS ρ hρ hρ1 p hp hpos Q L (by omega) hZ (leftVacancyFrontGoodSet Q K R) (leftVacancyFrontGoodSet_measurable Q K R) T h hh hsmall n B hB
  change _-ε/C*C≤_ at hn
  rw [div_mul_cancel₀ _ hC.ne'] at hn
  linarith
#print axioms leftVacancyFront_deterministicReady
end
end ASEP1D
