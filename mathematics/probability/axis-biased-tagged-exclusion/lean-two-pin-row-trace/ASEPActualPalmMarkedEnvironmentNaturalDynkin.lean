import ASEPActualPalmMarkedEnvironmentHistoryDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedSupIntegrated (G:actualPalmMarkedSupClosure) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∫v in 0..(d:ℝ),(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re

theorem actualPalmMarkedSupIntegratedMeasurable (G:actualPalmMarkedSupClosure) (s d:NNReal):
    StronglyMeasurable (actualPalmMarkedSupIntegrated G s d):=by
  unfold actualPalmMarkedSupIntegrated
  have hd:0≤(d:ℝ):=d.2
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (d:ℝ)))
    (actualPalmMarkedJointSupTimeEvalMeasurable s G).stronglyMeasurable

theorem actualPalmMarkedSupIntegratedBound (G:actualPalmMarkedSupClosure) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    |actualPalmMarkedSupIntegrated G s d a|≤(d:ℝ)*‖G‖:=by
  unfold actualPalmMarkedSupIntegrated
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(d:ℝ)) (C:=‖G‖) (f:=fun v=>(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re)
    (fun v _=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  have hd:0≤(d:ℝ):=d.2
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hd,mul_comm] using H

theorem actualPalmMarkedSupIntegratedIntegrable (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (G:actualPalmMarkedSupClosure) (s d:NNReal):
    Integrable (actualPalmMarkedSupIntegrated G s d) μ:=
  Integrable.of_bound (actualPalmMarkedSupIntegratedMeasurable G s d).aestronglyMeasurable ((d:ℝ)*‖G‖)
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact actualPalmMarkedSupIntegratedBound G s d a)

def actualPalmMarkedEnvDynkinIncrement (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  (F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re-
    actualPalmMarkedSupIntegrated G s d a

theorem actualPalmMarkedEnvDynkinIncrementIntegrable (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal):
    Integrable (actualPalmMarkedEnvDynkinIncrement ρ p V g s d) μ:=
  ((actualPalmMarkedRegularizedSupRealIntegrable μ _ _).sub (actualPalmMarkedRegularizedSupRealIntegrable μ _ _)).sub
    (actualPalmMarkedSupIntegratedIntegrable μ _ _ _)

theorem actualPalmMarkedPastEventEnvDynkin (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal)
    (B:Set ActualPalmMarkedRealTimePath) (hB:B∈actualPalmMarkedPastEvents s):
    (∫a in B,actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  have H:=actualPalmMarkedHistoryEnvCylinderDynkin ρ hρ hρ1 p hp hpos (actualPalmMarkedTimeSize S)
    (actualPalmMarkedTimeGrid S ⟨s,hs⟩) (actualPalmMarkedTimeGrid S ⟨s,hs⟩).strictMono d A hA V g hG
  dsimp only at H
  rw [actualPalmMarkedTimeGridLast S s hs hS] at H
  let B:=actualPalmMarkedHistoryEval S ⟨s,hs⟩ ⁻¹' A
  let f1:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re
  let f2:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a s)).re
  let G' :=actualPalmMarkedSupIntegrated G s d
  change (∫a in B,G' a ∂μ)=(∫a in B,f1 a ∂μ)-(∫a in B,f2 a ∂μ) at H
  change (∫a in B,((f1-f2)-G') a ∂μ)=0
  have H1:Integrable f1 (μ.restrict B):=actualPalmMarkedRegularizedSupRealIntegrable _ F _
  have H2:Integrable f2 (μ.restrict B):=actualPalmMarkedRegularizedSupRealIntegrable _ F _
  have HG:Integrable G' (μ.restrict B):=actualPalmMarkedSupIntegratedIntegrable _ G _ _
  calc
    _=(∫a in B,(f1-f2) a ∂μ)-(∫a in B,G' a ∂μ):=integral_sub (H1.sub H2) HG
    _=(∫a in B,f1 a ∂μ)-(∫a in B,f2 a ∂μ)-(∫a in B,G' a ∂μ):=congrArg (fun x:ℝ=>x-(∫a in B,G' a ∂μ)) (integral_sub H1 H2)
    _=0:=sub_eq_zero.mpr H.symm

theorem actualPalmMarkedNaturalPastEnvDynkin (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal)
    (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    (∫a in B,actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let f:=actualPalmMarkedEnvDynkinIncrement ρ p V g s d
  have hI:Integrable f μ:=actualPalmMarkedEnvDynkinIncrementIntegrable μ ρ p V g s d
  have h0:(∫a,f a ∂μ)=0:=by
    have H:=actualPalmMarkedPastEventEnvDynkin ρ hρ hρ1 p hp hpos V g hG s d univ (actualPalmMarkedPastEventsUniv s)
    simpa only [Measure.restrict_univ] using H
  change (∫a in B,f a ∂μ)=0
  apply @MeasurableSpace.induction_on_inter ActualPalmMarkedRealTimePath (actualPalmMarkedNaturalPast s) (fun B _=>(∫a in B,f a ∂μ)=0)
    (actualPalmMarkedPastEvents s) rfl (actualPalmMarkedPastEventsPiSystem s) _ _ _ _ B hB
  · simp
  · intro B hB
    exact actualPalmMarkedPastEventEnvDynkin ρ hρ hρ1 p hp hpos V g hG s d B hB
  · intro B hB H
    have hM:MeasurableSet B:=actualPalmMarkedNaturalPastLE s B hB
    have E:=integral_add_compl hM hI
    rw [H,zero_add,h0] at E
    exact E
  · intro C hC hM H
    rw [integral_iUnion (fun j=>actualPalmMarkedNaturalPastLE s _ (hM j)) hC hI.integrableOn]
    simp_rw [H,tsum_zero]

#print axioms actualPalmMarkedSupIntegratedMeasurable
#print axioms actualPalmMarkedSupIntegratedBound
#print axioms actualPalmMarkedSupIntegratedIntegrable
#print axioms actualPalmMarkedEnvDynkinIncrementIntegrable
#print axioms actualPalmMarkedPastEventEnvDynkin
#print axioms actualPalmMarkedNaturalPastEnvDynkin
end
end ASEPTwoPin
