import ASEP1DActualGapGeneratorLimit
import ASEP1DAmbientWeightedMeanDynkin

open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualAmbientGapCylinder_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F)
    (hM:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,F (actualAmbientGapAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,F (actualAmbientGapAdapted S s a) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a in B,(∫v in (s:ℝ)..(t:ℝ),orderGapGenerator S p L V F (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let fn:=fun (N:ℕ) (η:ℤ→Bool)=>F (gapSequence (orderClamp N η))
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hMfn(N:ℕ):Measurable (fn N):=hM.comp (gapSequence_measurable.comp (orderClamp_measurable N))
  have hcfn(N:ℕ):∀η,|fn N η|≤C:=fun η=>hC _
  have hI(N:ℕ)(v:NNReal):Integrable (fun a=>fn N (actualAmbientOrderEnvAdapted S v a)) μ:=by
    apply Integrable.of_bound ((hMfn N).comp ((actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl)).stronglyMeasurable.aestronglyMeasurable C
    exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hcfn N _
  have H(N:ℕ):(∫a in B,fn N (actualAmbientOrderEnvAdapted S t a) ∂μ)-(∫a in B,fn N (actualAmbientOrderEnvAdapted S s a) ∂μ)=
      ∫a in B,(∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p N L (fn N) (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ:=by
    have E:=ambientCylinder_adapted_Dynkin S hS ρ hρ hρ1 p hp hpos N L (Int.natCast_nonneg _) hL hZ (fn N) (orderClamp_cylinder N (F ∘ gapSequence)) (hMfn N) C (hcfn N) s t hst B hB
    let A:ℝ:=(∑z∈S,p z)*((2*V.card+3)*(2*L+1).toNat:ℕ)*(2*C)
    have hJ:Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p N L (fn N) (actualAmbientOrderEnvAdapted S v.toNNReal a)) μ:=by
      apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>orderEnvGenerator S p N L (fn N) (actualAmbientOrderEnvAdapted S v a))
        ((orderEnvGenerator_measurable S p N L _ (hMfn N)).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable (A*|(t:ℝ)-(s:ℝ)|)
      exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs];exact orderGapClampGenerator_bound S p hp N L (Int.natCast_nonneg _) hZ V F hF C hC _)
    change (∫a in B,((fun a=>fn N (actualAmbientOrderEnvAdapted S t a))-(fun a=>fn N (actualAmbientOrderEnvAdapted S s a))) a-(∫v in (s:ℝ)..(t:ℝ),orderEnvGenerator S p N L (fn N) (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂μ)=0 at E
    rw [integral_sub ((hI N t).sub (hI N s)).integrableOn hJ.integrableOn] at E
    simp only [Pi.sub_apply] at E
    rw [integral_sub (hI N t).integrableOn (hI N s).integrableOn] at E
    exact sub_eq_zero.mp E
  have h1:=ambientGapCylinder_clampMean_tendsto S hS ρ hρ hρ1 p hp V F hF hM C hC t B
  have h2:=ambientGapCylinder_clampMean_tendsto S hS ρ hρ hρ1 p hp V F hF hM C hC s B
  have h3:=actualGapGenerator_expectation_tendsto S hS ρ hρ hρ1 p hp L hL hZ V F hF hM C hC s t hst B
  have h4:=(h1.sub h2).congr' (Eventually.of_forall H)
  exact tendsto_nhds_unique h4 h3
#print axioms actualAmbientGapCylinder_Dynkin
end
end ASEP1D
