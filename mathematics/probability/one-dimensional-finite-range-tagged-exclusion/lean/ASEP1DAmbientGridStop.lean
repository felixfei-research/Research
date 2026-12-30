import ASEP1DGridStopExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem ambientCylinder_gridStop_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (N:ℕ) (G:Set (ℤ→Bool)) (hG:MeasurableSet G)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ 0)) B):
    let good:=fun i a=>actualAmbientOrderEnvAdapted S (τ i) a∈G
    (∫a in B,F (actualAmbientOrderEnvAdapted S (τ (gridStop good N a)) a)-F (actualAmbientOrderEnvAdapted S (τ 0) a) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∑i∈Finset.range N,∫a in B∩{a|gridAlive good i a},(∫v in (τ i:ℝ)..(τ (i+1):ℝ),orderEnvGenerator S p R L F (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp:=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let good:=fun i a=>actualAmbientOrderEnvAdapted S (τ i) a∈G
  let f:=fun i a=>F (actualAmbientOrderEnvAdapted S (τ i) a)
  let g:=fun i a=>∫v in (τ i:ℝ)..(τ (i+1):ℝ),orderEnvGenerator S p R L F (actualAmbientOrderEnvAdapted S v.toNNReal a)
  change (∫a in B,f (gridStop good N a) a-f 0 a ∂μ)=∑i∈Finset.range N,∫a in B∩{a|gridAlive good i a},g i a ∂μ
  have hGood(i:ℕ):@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) {a|good i a}:=
    actualAmbientOrderEnvAdapted_measurable S (τ i) hG
  have hAlive(i:ℕ):@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) {a|gridAlive good i a}:=by
    letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)
    exact gridAlive_measurable good i (fun j hj=>asepFiniteRangeMarkedNaturalPastMono _ (hτ hj) _ (hGood j))
  apply gridStop_expectation μ good f g N B (asepFiniteRangeMarkedNaturalPastLE _ _ _ hB)
  · exact fun i hi=>asepFiniteRangeMarkedNaturalPastLE _ _ _ (hGood i)
  · intro i hi
    exact Integrable.of_bound (hM.comp ((actualAmbientOrderEnvAdapted_measurable S (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _)
  · intro i hi
    have hBi:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) B:=asepFiniteRangeMarkedNaturalPastMono _ (hτ (Nat.zero_le i)) _ hB
    have hE:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ i)) (B∩{a|gridAlive good i a}):=hBi.inter (hAlive i)
    have H:=actualAmbientCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC (τ i) (τ (i+1)) (hτ (Nat.le_succ i)) _ hE
    have he:(fun a=>actualAmbientCylinder S F a (τ (i+1))-actualAmbientCylinder S F a (τ i))=ᵐ[μ](fun a=>f (i+1) a-f i a):=by
      filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
      unfold f
      rw [ha (τ (i+1)),ha (τ i)]
      rfl
    have he2:(fun a=>∫v in (τ i:ℝ)..(τ (i+1):ℝ),orderEnvGenerator S p R L F (actualAmbientOrderEnv S a v.toNNReal))=ᵐ[μ] g i:=by
      filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
      exact intervalIntegral.integral_congr fun v hv=>by rw [ha v.toNNReal]
    rw [integral_congr_ae (ae_restrict_of_ae he),integral_congr_ae (ae_restrict_of_ae he2)] at H
    exact H
#print axioms ambientCylinder_gridStop_Dynkin
end
end ASEP1D
