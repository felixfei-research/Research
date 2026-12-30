import ASEP1DLargeGapDeterministicReady
import ASEP1DLargeGapStopReadyLowerAnyDirection
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem largeGap_deterministicReady_general (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (z₀:ℤ) (h1:z₀∈S) (hp1:0<p z₀)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (a N K R Q:ℕ)
    (ha:2*L<(a:ℤ)) (haN:a≤N) (hNK:N<K) (hQ:a≤Q) (hR:(K:ℤ)+L≤R) (hR2:R≤2*K)
    (T h:NNReal) (hT:0<T) (hh:0<h) (hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B)
    (hinit:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,actualAmbientGapAdapted S 0 ω 0=N):
    (1/2:ℝ)*(1-(N:ℝ)/K-(N:ℝ)*(2*K-N)/(p z₀*(T:ℝ)))*(pathLaw S ρ hρ hρ1 p hp).real B≤
      ∑k∈Finset.range (⌈(T:ℝ)/(h:ℝ)⌉₊+1),∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S ((k:NNReal)*h) ω) ∂pathLaw S ρ hρ hρ1 p hp:=by
  have hK0:0<(K:ℝ):=by exact_mod_cast (show 0<K by omega)
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  let C:ℝ:=1+1/(K:ℝ)+1/(p z₀*(T:ℝ))
  have hC:0<C:=by unfold C;positivity
  apply _root_.le_of_forall_pos_le_add
  intro ε hε
  have H:=largeGapStop_readyLower_general S hS ρ hρ hρ1 p hp hpos z₀ h1 hp1 L hL hZ a N K R Q ha haN hNK hQ hR hR2 T hT B hB hinit (ε/C) (div_pos hε hC)
  obtain ⟨n,hn⟩:=H.exists
  have H2:=ambientCoarseReady_transfer S hS ρ hρ hρ1 p hp hpos Q L (by omega) hZ (centralGapGoodSet a K) (centralGapGoodSet_measurable a K) T h hh hsmall n B hB
  change _-ε/C*C≤_ at hn
  rw [div_mul_cancel₀ _ hC.ne'] at hn
  linarith
#print axioms largeGap_deterministicReady_general
end
end ASEP1D
