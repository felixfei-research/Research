import ASEP1DGenericCondExpOrthogonality
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def ambientCurrentSigma (S:Finset ℤ) (s:NNReal):MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=
  MeasurableSpace.comap (actualAmbientOrderEnvAdapted S s) inferInstance
theorem ambientCurrentSigma_lePast (S:Finset ℤ) (s:NNReal):
    ambientCurrentSigma S s≤asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s:=
  MeasurableSpace.comap_le_iff_le_map.mpr (actualAmbientOrderEnvAdapted_measurable S s)
theorem ambientCurrentEval_measurable (S:Finset ℤ) (s:NNReal):
    @Measurable _ _ (ambientCurrentSigma S s) _ (actualAmbientOrderEnvAdapted S s):=by
  unfold ambientCurrentSigma
  intro B hB
  exact ⟨B,hB,rfl⟩
theorem actualAmbientMarkov_cylinder (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (m:ℕ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport (ambientRadius L m) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫a in B,F (actualAmbientOrderEnvAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp)
      =∫a,@clippedConditional _ MeasurableSpace.pi (ambientCurrentSigma S s) (pathLaw S ρ hρ hρ1 p hp) B a*F (actualAmbientOrderEnvAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let σ:=ambientCurrentSigma S s
  let f:=B.indicator (fun _=>(1:ℝ))
  let c:=@clippedConditional _ MeasurableSpace.pi σ μ B
  let g:=fun a=>f a-c a
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hσ:σ≤asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s:=ambientCurrentSigma_lePast S s
  have hσ0:σ ≤ (MeasurableSpace.pi:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):=hσ.trans (asepFiniteRangeMarkedNaturalPastLE _ s)
  have hB0:@MeasurableSet _ MeasurableSpace.pi B:=asepFiniteRangeMarkedNaturalPastLE _ s B hB
  have hf:@Measurable _ ℝ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) _ f:=measurable_const.indicator hB
  have hc:@Measurable _ ℝ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) _ c:=(@clippedConditional_measurable _ MeasurableSpace.pi σ μ B).mono hσ le_rfl
  have hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g:=(hf.sub hc).stronglyMeasurable
  have hgK:∀a,|g a|≤1:=by
    intro a
    obtain ⟨h0,h1⟩:=@clippedConditional_bounds _ MeasurableSpace.pi σ μ B a
    change |f a-c a|≤1
    rw [abs_le]
    change 0≤c a at h0
    change c a≤1 at h1
    unfold f
    by_cases h:a∈B<;>simp [h]<;>constructor<;>linarith
  have hs:∀n:ℕ,∀G:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L n) G→Measurable G→∀E:ℝ,(∀η,|G η|≤E)→ambientWeightedMean S ρ hρ hρ1 p hp g G s=0:=by
    intro n G hG hGM E hE
    exact @clippedConditional_orthogonal _ MeasurableSpace.pi σ hσ0 μ _ B hB0 (fun a=>G (actualAmbientOrderEnvAdapted S s a)) (hGM.comp (ambientCurrentEval_measurable S s)).stronglyMeasurable E (fun a=>hE _)
  have H:=ambientWeightedMean_globalZero S hS ρ hρ hρ1 p hp hpos L hL hZ s t hst g hg 1 (by norm_num) hgK hs m F hF hM C hC
  have hFt:Integrable (fun a=>F (actualAmbientOrderEnvAdapted S t a)) μ:=
    Integrable.of_bound (hM.comp ((actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  have hfBound:∀ᵐa∂μ,‖f a‖≤1:=Eventually.of_forall fun a=>by unfold f;by_cases h:a∈B<;>simp [h]
  have hfI:Integrable (fun a=>f a*F (actualAmbientOrderEnvAdapted S t a)) μ:=hFt.bdd_mul' (hf.mono (asepFiniteRangeMarkedNaturalPastLE _ s) le_rfl).stronglyMeasurable.aestronglyMeasurable hfBound
  have hcI:Integrable (fun a=>c a*F (actualAmbientOrderEnvAdapted S t a)) μ:=hFt.bdd_mul' (hc.mono (asepFiniteRangeMarkedNaturalPastLE _ s) le_rfl).stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (@clippedConditional_bounds _ MeasurableSpace.pi σ μ B a).1]; exact (@clippedConditional_bounds _ MeasurableSpace.pi σ μ B a).2)
  change (∫a,(f a-c a)*F (actualAmbientOrderEnvAdapted S t a) ∂μ)=0 at H
  simp_rw [sub_mul] at H
  rw [integral_sub hfI hcI] at H
  have H':(∫a,f a*F (actualAmbientOrderEnvAdapted S t a) ∂μ)=∫a in B,F (actualAmbientOrderEnvAdapted S t a) ∂μ:=by
    rw [←integral_indicator hB0]
    apply integral_congr_ae
    exact Eventually.of_forall fun a=>by unfold f;by_cases h:a∈B<;>simp [h]
  exact (H'.symm.trans (sub_eq_zero.mp H))
#print axioms ambientCurrentSigma_lePast
#print axioms ambientCurrentEval_measurable
#print axioms actualAmbientMarkov_cylinder
end
end ASEP1D
