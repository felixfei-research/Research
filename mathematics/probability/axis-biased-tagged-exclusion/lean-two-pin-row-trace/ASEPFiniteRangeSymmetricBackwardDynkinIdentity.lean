import ASEPFiniteRangeBackwardDynkinMaximal
import ASEPActualPalmSymmetricRateTrueForm
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def asepFiniteRangeSymmetricRate (p:Site→ℝ):Site→ℝ:=fun z=>(p z+p (-z))/2

theorem asepFiniteRangeEnvObsIntervalIntegrable (D:Finset Site) (F:actualPalmCylinderSupClosure) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (l u:ℝ):
    IntervalIntegrable (fun v=>asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal) volume l u:=by
  have hm:Measurable (fun v:ℝ=>asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal):=by
    have hP:Measurable (fun v:ℝ=>(a,v)):=measurable_const.prodMk measurable_id
    change Measurable ((fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeMarkedEnvRealObs D F z.1 z.2.toNNReal) ∘ (fun v:ℝ=>(a,v)))
    exact (asepFiniteRangeMarkedEnvRealObsJointMeasurable D F).comp hP
  have H:∀x y:ℝ,x≤y→IntervalIntegrable (fun v=>asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal) volume x y:=by
    intro x y hxy; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun v=>by
      rw [Real.norm_eq_abs];exact asepFiniteRangeMarkedEnvRealObsBound D F a _)
  rcases le_total l u with h|h
  · exact H l u h
  · exact (H u l h).symm

theorem asepFiniteRangeEnvObsPrimitiveContinuous (D:Finset Site) (F:actualPalmCylinderSupClosure) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    Continuous (fun t:ℝ=>∫v in 0..t,asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal):=
  intervalIntegral.continuous_primitive (asepFiniteRangeEnvObsIntervalIntegrable D F a) 0

theorem asepFiniteRangeCylinderSymmetricGeneratorPointwise (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (B:Finset Site):
    asepFiniteRangeCylinderGenerator ρ D (asepFiniteRangeSymmetricRate p) V g B=
      (1/2:ℂ)*(asepFiniteRangeCylinderGenerator ρ D p V g B+asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g B):=by
  unfold asepFiniteRangeCylinderGenerator asepFiniteRangeSymmetricRate
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def asepFiniteRangeEnvGeneratorObs (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)

theorem asepFiniteRangeEnvSymmetricGeneratorObsAverage (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):
    asepFiniteRangeMarkedEnvRealObs D (asepFiniteRangeEnvGeneratorObs D ρ (asepFiniteRangeSymmetricRate p) V g) a t=
    (asepFiniteRangeMarkedEnvRealObs D (asepFiniteRangeEnvGeneratorObs D ρ p V g) a t+
      asepFiniteRangeMarkedEnvRealObs D (asepFiniteRangeEnvGeneratorObs D ρ (fun z=>p (-z)) V g) a t)/2:=by
  unfold asepFiniteRangeMarkedEnvRealObs asepFiniteRangeEnvGeneratorObs
  change (actualCylinderEval ρ _ _ (asepFiniteRangeCylinderGenerator ρ D (asepFiniteRangeSymmetricRate p) V g) _).re=
    ((actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g) (asepFiniteRangeMarkedEnvRegularization D a t)).re+
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g) (asepFiniteRangeMarkedEnvRegularization D a t)).re)/2
  rw [show asepFiniteRangeCylinderGenerator ρ D (asepFiniteRangeSymmetricRate p) V g=(fun B=>(1/2:ℂ)*(asepFiniteRangeCylinderGenerator ρ D p V g B+asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g B)) from funext (asepFiniteRangeCylinderSymmetricGeneratorPointwise D ρ p V g)]
  rw [actualCylinderEvalScale,actualCylinderEvalAdd]
  simp [Complex.mul_re,Complex.add_re]
  ring

def asepFiniteRangeSymmetricCylinderAdditive (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (s:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  -(∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D (asepFiniteRangeEnvGeneratorObs D ρ (asepFiniteRangeSymmetricRate p) V g) a v.toNNReal)

theorem asepFiniteRangeSymmetricCylinderAdditiveRightContinuous (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:ℝ) (ht:0≤t):
    Tendsto (fun v:ℝ=>asepFiniteRangeSymmetricCylinderAdditive D ρ p V g v.toNNReal a) (𝓝[≥] t)
      (𝓝 (asepFiniteRangeSymmetricCylinderAdditive D ρ p V g t.toNNReal a)):=by
  have h:=((asepFiniteRangeEnvObsPrimitiveContinuous D (asepFiniteRangeEnvGeneratorObs D ρ (asepFiniteRangeSymmetricRate p) V g) a).neg.comp
    (NNReal.continuous_coe.comp continuous_real_toNNReal))
  exact h.continuousAt.continuousWithinAt

theorem asepFiniteRangeSymmetricCylinderBackwardIdentityAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (T s:NNReal) (hs:s≤T):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      2*asepFiniteRangeSymmetricCylinderAdditive D ρ p V g s a=
      asepFiniteRangeMarkedEnvMartingale D ρ p V g s a+
        asepFiniteRangeBackwardEnvDynkin D ρ p V g T T a-asepFiniteRangeBackwardEnvDynkin D ρ p V g T (T-s) a:=by
  filter_upwards [asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a ha
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=asepFiniteRangeEnvGeneratorObs D ρ p V g
  let R:=asepFiniteRangeEnvGeneratorObs D ρ (fun z=>p (-z)) V g
  have hM:asepFiniteRangeMarkedEnvMartingale D ρ p V g s a=
      asepFiniteRangeMarkedEnvRealObs D F a s-asepFiniteRangeMarkedEnvRealObs D F a 0-
      ∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D G a v.toNNReal:=by
    unfold asepFiniteRangeMarkedEnvMartingale
    dsimp only
    rw [ha s,asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedEnvCylinderEval]
    congr 1
    unfold asepFiniteRangeMarkedSupIntegrated
    simp only [zero_add]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [asepFiniteRangeMarkedEnvCylinderEval]
    rfl
  have hts:T-(T-s)=s:=tsub_tsub_cancel_of_le hs
  have hI:∫v in 0..(T:ℝ),asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal=
      (∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal)+(∫v in (s:ℝ)..(T:ℝ),asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal):=
    (intervalIntegral.integral_add_adjacent_intervals (asepFiniteRangeEnvObsIntervalIntegrable D R a _ _) (asepFiniteRangeEnvObsIntervalIntegrable D R a _ _)).symm
  have hS:2*asepFiniteRangeSymmetricCylinderAdditive D ρ p V g s a=
      -(∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D G a v.toNNReal)-
      (∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal):=by
    unfold asepFiniteRangeSymmetricCylinderAdditive
    have hE:∀v:ℝ,asepFiniteRangeMarkedEnvRealObs D (asepFiniteRangeEnvGeneratorObs D ρ (asepFiniteRangeSymmetricRate p) V g) a v.toNNReal=
      (1/2:ℝ)*(asepFiniteRangeMarkedEnvRealObs D G a v.toNNReal+asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal):=by
      intro v
      rw [asepFiniteRangeEnvSymmetricGeneratorObsAverage]
      unfold G R
      ring
    simp_rw [hE]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (asepFiniteRangeEnvObsIntervalIntegrable D G a _ _) (asepFiniteRangeEnvObsIntervalIntegrable D R a _ _)]
    ring
  rw [hM,hS]
  unfold asepFiniteRangeBackwardEnvDynkin
  dsimp only
  simp only [tsub_self,hts,sub_self,NNReal.coe_sub hs]
  have hreal:(T:ℝ)-((T:ℝ)-(s:ℝ))=(s:ℝ):=by ring
  rw [hreal]
  change _=asepFiniteRangeMarkedEnvRealObs D F a s-asepFiniteRangeMarkedEnvRealObs D F a 0-(∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D G a v.toNNReal)+
    (asepFiniteRangeMarkedEnvRealObs D F a 0-asepFiniteRangeMarkedEnvRealObs D F a T-(∫v in 0..(T:ℝ),asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal))-
    (asepFiniteRangeMarkedEnvRealObs D F a s-asepFiniteRangeMarkedEnvRealObs D F a T-(∫v in (s:ℝ)..(T:ℝ),asepFiniteRangeMarkedEnvRealObs D R a v.toNNReal))
  rw [hI]
  ring

#print axioms asepFiniteRangeEnvObsIntervalIntegrable
#print axioms asepFiniteRangeEnvObsPrimitiveContinuous
#print axioms asepFiniteRangeCylinderSymmetricGeneratorPointwise
#print axioms asepFiniteRangeEnvSymmetricGeneratorObsAverage
#print axioms asepFiniteRangeSymmetricCylinderAdditiveRightContinuous
#print axioms asepFiniteRangeSymmetricCylinderBackwardIdentityAE
end
end ASEPTwoPin
