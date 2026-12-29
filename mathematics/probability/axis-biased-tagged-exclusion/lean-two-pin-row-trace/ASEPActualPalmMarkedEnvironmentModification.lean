import ASEPActualPalmMarkedEnvironmentRegularity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmNonnegClampPositive (a:ActualPalmRealTimePath) (t:ℝ) (ht:0≤t) (x:Site):
    actualPalmNonnegClamp (actualPalmNonnegPathRestrict a) (t,x)=a (t,x):=by
  unfold actualPalmNonnegClamp actualPalmNonnegPathRestrict
  change a (↑t.toNNReal,x)=a (t,x)
  rw [Real.coe_toNNReal _ ht]

theorem actualPalmNonnegClampRightValue (a:ActualPalmRealTimePath) (t:ℝ) (ht:0≤t) (x:Site):
    actualPalmRightValue (actualPalmNonnegClamp (actualPalmNonnegPathRestrict a)) t x=actualPalmRightValue a t x:=by
  have he:actualPalmRightTrue t x (actualPalmNonnegClamp (actualPalmNonnegPathRestrict a))↔actualPalmRightTrue t x a:=by
    unfold actualPalmRightTrue
    constructor
    · rintro ⟨u,hu,h⟩
      refine ⟨u,hu,fun q hq hqu=>?_⟩
      rw [←actualPalmNonnegClampPositive a (q:ℝ) (ht.trans hq.le) x]
      exact h q hq hqu
    · rintro ⟨u,hu,h⟩
      refine ⟨u,hu,fun q hq hqu=>?_⟩
      rw [actualPalmNonnegClampPositive a (q:ℝ) (ht.trans hq.le) x]
      exact h q hq hqu
  unfold actualPalmRightValue
  rw [he]

theorem actualPalmMarkedEnvCoordinateModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:NNReal) (x:Site):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,actualPalmMarkedEnvRegularization a t x=(actualPalmMarkedPathState a t).1 x:=by
  let A:Set ActualPalmRealTimePath:={a|actualPalmRightValue a (t:ℝ) x=a ((t:ℝ),x)}
  have hm:MeasurableSet A:=by
    let f:=fun a:ActualPalmRealTimePath=>(actualPalmRightValue a (t:ℝ) x,a ((t:ℝ),x))
    have hf:Measurable f:=(actualPalmRightValueMeasurable _ _).prodMk (measurable_pi_apply _)
    exact hf (MeasurableSet.of_discrete (s:={b:Bool×Bool|b.1=b.2}))
  have he:∀a:ActualPalmRealTimePath, (actualPalmNonnegClamp∘actualPalmNonnegPathRestrict) a∈A↔a∈A:=by
    intro a
    change actualPalmRightValue (actualPalmNonnegClamp (actualPalmNonnegPathRestrict a)) (t:ℝ) x=
      actualPalmNonnegClamp (actualPalmNonnegPathRestrict a) ((t:ℝ),x) ↔ actualPalmRightValue a (t:ℝ) x=a ((t:ℝ),x)
    rw [actualPalmNonnegClampRightValue a (t:ℝ) t.2 x,actualPalmNonnegClampPositive a (t:ℝ) t.2 x]
  have H:=congrArg (fun μ:Measure ActualPalmRealTimePath=>μ A) (actualPalmMarkedClampedEnvLaw ρ hρ hρ1 p hp)
  change (Measure.map actualPalmMarkedClampedEnv _) A=(Measure.map (actualPalmNonnegClamp∘actualPalmNonnegPathRestrict) _) A at H
  rw [Measure.map_apply actualPalmMarkedClampedEnvMeasurable hm,Measure.map_apply (actualPalmNonnegClampMeasurable.comp actualPalmNonnegPathRestrictMeasurable) hm] at H
  have he':(actualPalmNonnegClamp∘actualPalmNonnegPathRestrict) ⁻¹' A=A:=Set.ext he
  rw [he'] at H
  haveI:=actualPalmRealTimeProbability ρ hρ hρ1 p hp
  haveI:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have hA:actualPalmRealTimeMeasure ρ hρ hρ1 p hp A=1:=
    (ae_iff_prob_eq_one (measurableSet_setOf.mp hm)).1 (actualPalmRightValueModification ρ hρ hρ1 p hp hpos (t:ℝ) x)
  rw [hA] at H
  have h:= (ae_iff_prob_eq_one (measurableSet_setOf.mp (hm.preimage actualPalmMarkedClampedEnvMeasurable))).2 H
  filter_upwards [h] with a ha
  change actualPalmRightValue (actualPalmMarkedClampedEnv a) (t:ℝ) x=actualPalmMarkedClampedEnv a ((t:ℝ),x) at ha
  change actualPalmMarkedEnvRegularization a t x=actualPalmMarkedEnvPath a (((t:ℝ).toNNReal),x) at ha
  simpa [actualPalmMarkedEnvPath] using ha

theorem actualPalmMarkedEnvModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,actualPalmMarkedEnvRegularization a t=(actualPalmMarkedPathState a t).1:=by
  have H:∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀x:Site,
      actualPalmMarkedEnvRegularization a t x=(actualPalmMarkedPathState a t).1 x:=by
    rw [ae_all_iff]
    exact actualPalmMarkedEnvCoordinateModification ρ hρ hρ1 p hp hpos t
  filter_upwards [H] with a ha
  funext x;exact ha x

#print axioms actualPalmNonnegClampPositive
#print axioms actualPalmNonnegClampRightValue
#print axioms actualPalmMarkedEnvCoordinateModification
#print axioms actualPalmMarkedEnvModification
end
end ASEPTwoPin
