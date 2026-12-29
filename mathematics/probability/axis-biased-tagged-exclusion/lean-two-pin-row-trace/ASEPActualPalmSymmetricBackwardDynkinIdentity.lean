import ASEPActualPalmBackwardDynkinMaximal
import ASEPActualPalmSymmetricRateTrueForm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmEnvObsIntervalIntegrable (F:actualPalmCylinderSupClosure) (a:ActualPalmMarkedRealTimePath) (l u:ℝ):
    IntervalIntegrable (fun v=>actualPalmMarkedEnvRealObs F a v.toNNReal) volume l u:=by
  have hm:Measurable (fun v:ℝ=>actualPalmMarkedEnvRealObs F a v.toNNReal):=by
    have hP:Measurable (fun v:ℝ=>(a,v)):=measurable_const.prodMk measurable_id
    change Measurable ((fun z:ActualPalmMarkedRealTimePath×ℝ=>actualPalmMarkedEnvRealObs F z.1 z.2.toNNReal) ∘ (fun v:ℝ=>(a,v)))
    exact (actualPalmMarkedEnvRealObsJointMeasurable F).comp hP
  have H:∀x y:ℝ,x≤y→IntervalIntegrable (fun v=>actualPalmMarkedEnvRealObs F a v.toNNReal) volume x y:=by
    intro x y hxy; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun v=>by
      rw [Real.norm_eq_abs];exact actualPalmMarkedEnvRealObsBound F a _)
  rcases le_total l u with h|h
  · exact H l u h
  · exact (H u l h).symm

theorem actualPalmEnvObsPrimitiveContinuous (F:actualPalmCylinderSupClosure) (a:ActualPalmMarkedRealTimePath):
    Continuous (fun t:ℝ=>∫v in 0..t,actualPalmMarkedEnvRealObs F a v.toNNReal):=
  intervalIntegral.continuous_primitive (actualPalmEnvObsIntervalIntegrable F a) 0

theorem actualPalmCylinderSymmetricGeneratorPointwise (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (B:Finset Site):
    actualPalmCylinderGenerator ρ (actualPalmSymmetricRate p) V g B=
      (1/2:ℂ)*(actualPalmCylinderGenerator ρ p V g B+actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g B):=by
  unfold actualPalmCylinderGenerator actualPalmSymmetricRate
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def actualPalmEnvGeneratorObs (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)

theorem actualPalmEnvSymmetricGeneratorObsAverage (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (a:ActualPalmMarkedRealTimePath) (t:NNReal):
    actualPalmMarkedEnvRealObs (actualPalmEnvGeneratorObs ρ (actualPalmSymmetricRate p) V g) a t=
    (actualPalmMarkedEnvRealObs (actualPalmEnvGeneratorObs ρ p V g) a t+
      actualPalmMarkedEnvRealObs (actualPalmEnvGeneratorObs ρ (actualPalmReflectRate p) V g) a t)/2:=by
  unfold actualPalmMarkedEnvRealObs actualPalmEnvGeneratorObs
  change (actualCylinderEval ρ _ _ (actualPalmCylinderGenerator ρ (actualPalmSymmetricRate p) V g) _).re=
    ((actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) (actualPalmMarkedEnvRegularization a t)).re+
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g) (actualPalmMarkedEnvRegularization a t)).re)/2
  rw [show actualPalmCylinderGenerator ρ (actualPalmSymmetricRate p) V g=(fun B=>(1/2:ℂ)*(actualPalmCylinderGenerator ρ p V g B+actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g B)) from funext (actualPalmCylinderSymmetricGeneratorPointwise ρ p V g)]
  rw [actualCylinderEvalScale,actualCylinderEvalAdd]
  simp [Complex.mul_re,Complex.add_re]
  ring

def actualPalmSymmetricCylinderAdditive (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (s:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  -(∫v in 0..(s:ℝ),actualPalmMarkedEnvRealObs (actualPalmEnvGeneratorObs ρ (actualPalmSymmetricRate p) V g) a v.toNNReal)

theorem actualPalmSymmetricCylinderAdditiveRightContinuous (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (a:ActualPalmMarkedRealTimePath) (t:ℝ) (ht:0≤t):
    Tendsto (fun v:ℝ=>actualPalmSymmetricCylinderAdditive ρ p V g v.toNNReal a) (𝓝[≥] t)
      (𝓝 (actualPalmSymmetricCylinderAdditive ρ p V g t.toNNReal a)):=by
  have h:=((actualPalmEnvObsPrimitiveContinuous (actualPalmEnvGeneratorObs ρ (actualPalmSymmetricRate p) V g) a).neg.comp
    (NNReal.continuous_coe.comp continuous_real_toNNReal))
  exact h.continuousAt.continuousWithinAt

theorem actualPalmSymmetricCylinderBackwardIdentityAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (T s:NNReal) (hs:s≤T):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      2*actualPalmSymmetricCylinderAdditive ρ p V g s a=
      actualPalmMarkedEnvMartingale ρ p V g s a+
        actualPalmBackwardEnvDynkin ρ p V g T T a-actualPalmBackwardEnvDynkin ρ p V g T (T-s) a:=by
  filter_upwards [actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a ha
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmEnvGeneratorObs ρ p V g
  let R:=actualPalmEnvGeneratorObs ρ (actualPalmReflectRate p) V g
  have hM:actualPalmMarkedEnvMartingale ρ p V g s a=
      actualPalmMarkedEnvRealObs F a s-actualPalmMarkedEnvRealObs F a 0-
      ∫v in 0..(s:ℝ),actualPalmMarkedEnvRealObs G a v.toNNReal:=by
    unfold actualPalmMarkedEnvMartingale
    dsimp only
    rw [ha s,actualPalmMarkedEnvCylinderEval,actualPalmMarkedEnvCylinderEval]
    congr 1
    unfold actualPalmMarkedSupIntegrated
    simp only [zero_add]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [actualPalmMarkedEnvCylinderEval]
    rfl
  have hts:T-(T-s)=s:=tsub_tsub_cancel_of_le hs
  have hI:∫v in 0..(T:ℝ),actualPalmMarkedEnvRealObs R a v.toNNReal=
      (∫v in 0..(s:ℝ),actualPalmMarkedEnvRealObs R a v.toNNReal)+(∫v in (s:ℝ)..(T:ℝ),actualPalmMarkedEnvRealObs R a v.toNNReal):=
    (intervalIntegral.integral_add_adjacent_intervals (actualPalmEnvObsIntervalIntegrable R a _ _) (actualPalmEnvObsIntervalIntegrable R a _ _)).symm
  have hS:2*actualPalmSymmetricCylinderAdditive ρ p V g s a=
      -(∫v in 0..(s:ℝ),actualPalmMarkedEnvRealObs G a v.toNNReal)-
      (∫v in 0..(s:ℝ),actualPalmMarkedEnvRealObs R a v.toNNReal):=by
    unfold actualPalmSymmetricCylinderAdditive
    have hE:∀v:ℝ,actualPalmMarkedEnvRealObs (actualPalmEnvGeneratorObs ρ (actualPalmSymmetricRate p) V g) a v.toNNReal=
      (1/2:ℝ)*(actualPalmMarkedEnvRealObs G a v.toNNReal+actualPalmMarkedEnvRealObs R a v.toNNReal):=by
      intro v
      rw [actualPalmEnvSymmetricGeneratorObsAverage]
      unfold G R
      ring
    simp_rw [hE]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (actualPalmEnvObsIntervalIntegrable G a _ _) (actualPalmEnvObsIntervalIntegrable R a _ _)]
    ring
  rw [hM,hS]
  unfold actualPalmBackwardEnvDynkin
  dsimp only
  simp only [tsub_self,hts,sub_self,NNReal.coe_sub hs]
  have hreal:(T:ℝ)-((T:ℝ)-(s:ℝ))=(s:ℝ):=by ring
  rw [hreal]
  change _=actualPalmMarkedEnvRealObs F a s-actualPalmMarkedEnvRealObs F a 0-(∫v in 0..(s:ℝ),actualPalmMarkedEnvRealObs G a v.toNNReal)+
    (actualPalmMarkedEnvRealObs F a 0-actualPalmMarkedEnvRealObs F a T-(∫v in 0..(T:ℝ),actualPalmMarkedEnvRealObs R a v.toNNReal))-
    (actualPalmMarkedEnvRealObs F a s-actualPalmMarkedEnvRealObs F a T-(∫v in (s:ℝ)..(T:ℝ),actualPalmMarkedEnvRealObs R a v.toNNReal))
  rw [hI]
  ring

#print axioms actualPalmEnvObsIntervalIntegrable
#print axioms actualPalmEnvObsPrimitiveContinuous
#print axioms actualPalmCylinderSymmetricGeneratorPointwise
#print axioms actualPalmEnvSymmetricGeneratorObsAverage
#print axioms actualPalmSymmetricCylinderAdditiveRightContinuous
#print axioms actualPalmSymmetricCylinderBackwardIdentityAE
end
end ASEPTwoPin
