import ASEPFiniteRangeMarkedEnvironmentHistoryDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedSupIntegrated (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in 0..(d:ℝ),(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re

theorem asepFiniteRangeMarkedSupIntegratedMeasurable (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (s d:NNReal):
    StronglyMeasurable (asepFiniteRangeMarkedSupIntegrated D G s d):=by
  unfold asepFiniteRangeMarkedSupIntegrated
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (d:ℝ)))
    (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s G).stronglyMeasurable

theorem asepFiniteRangeMarkedSupIntegratedBound (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    |asepFiniteRangeMarkedSupIntegrated D G s d a|≤(d:ℝ)*‖G‖:=by
  unfold asepFiniteRangeMarkedSupIntegrated
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(d:ℝ)) (C:=‖G‖) (f:=fun v=>(G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re)
    (fun v _=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  have hd:0≤(d:ℝ):=d.2
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hd,mul_comm] using H

theorem asepFiniteRangeMarkedSupIntegratedIntegrable (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (G:(asepFiniteRangeMarkedSupClosure D)) (s d:NNReal):
    Integrable (asepFiniteRangeMarkedSupIntegrated D G s d) μ:=
  Integrable.of_bound (asepFiniteRangeMarkedSupIntegratedMeasurable D G s d).aestronglyMeasurable ((d:ℝ)*‖G‖)
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact asepFiniteRangeMarkedSupIntegratedBound D G s d a)

def asepFiniteRangeMarkedEnvDynkinIncrement (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  (F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re-
    asepFiniteRangeMarkedSupIntegrated D G s d a

theorem asepFiniteRangeMarkedEnvDynkinIncrementIntegrable (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal):
    Integrable (asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d) μ:=
  ((asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ _ _).sub (asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ _ _)).sub
    (asepFiniteRangeMarkedSupIntegratedIntegrable D μ _ _ _)

theorem asepFiniteRangeMarkedPastEventEnvDynkin (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:B∈asepFiniteRangeMarkedPastEvents D s):
    (∫a in B,asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  have H:=asepFiniteRangeMarkedHistoryEnvCylinderDynkin D ρ hρ hρ1 p hp hpos (actualPalmMarkedTimeSize S)
    (actualPalmMarkedTimeGrid S ⟨s,hs⟩) (actualPalmMarkedTimeGrid S ⟨s,hs⟩).strictMono d A hA V g hG
  dsimp only at H
  rw [actualPalmMarkedTimeGridLast S s hs hS] at H
  let B:=asepFiniteRangeMarkedHistoryEval D S ⟨s,hs⟩ ⁻¹' A
  let f1:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re
  let f2:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let G' :=asepFiniteRangeMarkedSupIntegrated D G s d
  change (∫a in B,G' a ∂μ)=(∫a in B,f1 a ∂μ)-(∫a in B,f2 a ∂μ) at H
  change (∫a in B,((f1-f2)-G') a ∂μ)=0
  have H1:Integrable f1 (μ.restrict B):=asepFiniteRangeMarkedRegularizedSupRealIntegrable D _ F _
  have H2:Integrable f2 (μ.restrict B):=asepFiniteRangeMarkedRegularizedSupRealIntegrable D _ F _
  have HG:Integrable G' (μ.restrict B):=asepFiniteRangeMarkedSupIntegratedIntegrable D _ G _ _
  calc
    _=(∫a in B,(f1-f2) a ∂μ)-(∫a in B,G' a ∂μ):=integral_sub (H1.sub H2) HG
    _=(∫a in B,f1 a ∂μ)-(∫a in B,f2 a ∂μ)-(∫a in B,G' a ∂μ):=congrArg (fun x:ℝ=>x-(∫a in B,G' a ∂μ)) (integral_sub H1 H2)
    _=0:=sub_eq_zero.mpr H.symm

theorem asepFiniteRangeMarkedNaturalPastEnvDynkin (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B):
    (∫a in B,asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d
  have hI:Integrable f μ:=asepFiniteRangeMarkedEnvDynkinIncrementIntegrable D μ ρ p V g s d
  have h0:(∫a,f a ∂μ)=0:=by
    have H:=asepFiniteRangeMarkedPastEventEnvDynkin D ρ hρ hρ1 p hp hpos V g hG s d univ (asepFiniteRangeMarkedPastEventsUniv D s)
    simpa only [Measure.restrict_univ] using H
  change (∫a in B,f a ∂μ)=0
  apply @MeasurableSpace.induction_on_inter (ASEPFiniteRangeMarkedRealTimePath D) (asepFiniteRangeMarkedNaturalPast D s) (fun B _=>(∫a in B,f a ∂μ)=0)
    (asepFiniteRangeMarkedPastEvents D s) rfl (asepFiniteRangeMarkedPastEventsPiSystem D s) _ _ _ _ B hB
  · simp
  · intro B hB
    exact asepFiniteRangeMarkedPastEventEnvDynkin D ρ hρ hρ1 p hp hpos V g hG s d B hB
  · intro B hB H
    have hM:MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE D s B hB
    have E:=integral_add_compl hM hI
    rw [H,zero_add,h0] at E
    exact E
  · intro C hC hM H
    rw [integral_iUnion (fun j=>asepFiniteRangeMarkedNaturalPastLE D s _ (hM j)) hC hI.integrableOn]
    simp_rw [H,tsum_zero]

#print axioms asepFiniteRangeMarkedSupIntegratedMeasurable
#print axioms asepFiniteRangeMarkedSupIntegratedBound
#print axioms asepFiniteRangeMarkedSupIntegratedIntegrable
#print axioms asepFiniteRangeMarkedEnvDynkinIncrementIntegrable
#print axioms asepFiniteRangeMarkedPastEventEnvDynkin
#print axioms asepFiniteRangeMarkedNaturalPastEnvDynkin
end
end ASEPTwoPin
