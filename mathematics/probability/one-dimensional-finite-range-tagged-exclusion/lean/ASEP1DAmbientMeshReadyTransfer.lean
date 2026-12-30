import ASEP1DGridStopReadyPartition
import ASEP1DLargeGapStopReadyLower
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1600000
theorem ambientMeshReady_transfer (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (Q:ℕ) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n M:ℕ)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B)
    (v:ℕ→NNReal) (c:ℕ→ℕ) (hc:∀i≤n+1,c i≤M)
    (hv:∀i≤n+1,rankMeshTime 0 (rankMeshWidth 0 T n) i≤v (c i))
    (hh:∀i≤n+1,anchorReadyGeneratorBound S p Q L*((v (c i):ℝ)-(rankMeshTime 0 (rankMeshWidth 0 T n) i:ℝ))≤1/2):
    (1/2:ℝ)*(∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S G T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp)≤
      ∑k∈Finset.range (M+1),∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (v k) ω) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  let good:=fun i (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>actualAmbientOrderEnvAdapted S (τ i) ω∈G
  let j:=gridStop good (n+1)
  let ready:=fun i=>{ω|actualAmbientOrderEnvAdapted S (τ i) ω∈anchorReadySet Q}
  let later:=fun k ω=>anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (v k) ω)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hgood:∀i≤n+1,MeasurableSet {ω|good i ω}:=fun i hi=>((actualAmbientOrderEnvAdapted_measurable S (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl) hG
  have hready:∀i,MeasurableSet (ready i):=fun i=>((actualAmbientOrderEnvAdapted_measurable S (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl) (anchorReadySet_measurable Q)
  have hLater:∀k,Integrable (later k) μ:=fun k=>Integrable.of_bound ((anchorReadyIndicator_measurable Q).comp ((actualAmbientOrderEnvAdapted_measurable S (v k)).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact anchorReadyIndicator_bound Q _)
  have hLater0:∀k ω,0≤later k ω:=by intro k ω;unfold later anchorReadyIndicator;by_cases h:actualAmbientOrderEnvAdapted S (v k) ω∈anchorReadySet Q <;> simp [h]
  have hHold:∀i≤n+1,(1/2:ℝ)*μ.real (B∩(j⁻¹'{i})∩ready i)≤∫ω in B∩(j⁻¹'{i})∩ready i,later (c i) ω ∂μ:=by
    intro i hi
    letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)
    have hB0:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) B:=asepFiniteRangeMarkedNaturalPastMono _ (zero_le _) _ hB
    have hJ:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) (j⁻¹'{i}):=by
      apply gridStop_fiberMeasurable good (n+1) i hi
      intro k hk
      exact ((actualAmbientOrderEnvAdapted_measurable S (τ k)).mono (asepFiniteRangeMarkedNaturalPastMono _ (hτ hk)) le_rfl) hG
    have hR:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) (ready i):=(actualAmbientOrderEnvAdapted_measurable S (τ i)) (anchorReadySet_measurable Q)
    have he:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) (B∩(j⁻¹'{i})∩ready i):=(hB0.inter hJ).inter hR
    apply anchorReady_shortHold S hS ρ hρ hρ1 p hp hpos Q L hL hZ (τ i) (v (c i)) (hv i hi) _ he _ (hh i hi)
    have he0:=asepFiniteRangeMarkedNaturalPastLE (embeddedSupport S) (τ i) _ he
    exact (ae_restrict_mem he0).mono fun ω hω=>hω.2
  have H:=finiteStop_readyTransfer μ B (asepFiniteRangeMarkedNaturalPastLE _ _ _ hB) j (n+1) M (gridStop_le good (n+1)) (gridStop_measurable good (n+1) hgood) ready hready later hLater hLater0 c hc hHold
  convert H using 2
#print axioms ambientMeshReady_transfer
end
end ASEP1D
