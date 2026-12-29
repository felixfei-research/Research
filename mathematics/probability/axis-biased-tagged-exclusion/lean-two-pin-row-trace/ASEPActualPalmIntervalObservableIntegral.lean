import ASEPActualPalmMarkedEnvIntervalReversal
import ASEPActualPalmMarkedEnvironmentAdaptedIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

def actualPalmIntervalEval (r:NNReal) (s:NNReal) (hs:s≤r) (b:ActualPalmIntervalPath r):ActualPalmConfig:=
  fun x=>b (⟨s,hs⟩,x)

theorem actualPalmIntervalEvalMeasurable (r s:NNReal) (hs:s≤r):Measurable (actualPalmIntervalEval r s hs):=
  measurable_pi_lambda _ fun x=>measurable_pi_apply _

def actualPalmIntervalMeshObservable (F:actualPalmCylinderSupClosure) (r:NNReal) (n:ℕ) (b:ActualPalmIntervalPath r) (v:ℝ):ℝ:=
  (F.1 (actualPalmIntervalEval r (actualPalmMarkedPastMeshTime r n v) (actualPalmMarkedPastMeshTimeLE r n v) b)).re

theorem actualPalmIntervalMeshObservableMeasurable (F:actualPalmCylinderSupClosure) (r:NNReal) (n:ℕ):
    Measurable (Function.uncurry (actualPalmIntervalMeshObservable F r n)):=by
  let k:=fun v:ℝ=>⌈max 0 v*((n:ℝ)+1)⌉₊
  have hk:Measurable k:=(Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_const.max measurable_id).mul measurable_const)
  let G:=fun j:ℕ=>fun b:ActualPalmIntervalPath r=>(F.1 (actualPalmIntervalEval r (min r (actualPalmMarkedMeshTime (n+1) j)) (min_le_left _ _) b)).re
  have hG:∀j,Measurable (G j):=fun j=>Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp (actualPalmIntervalEvalMeasurable _ _ _))
  change Measurable (fun z:ActualPalmIntervalPath r×ℝ=>G (k z.2) z.1)
  intro A hA
  have he:(fun z:ActualPalmIntervalPath r×ℝ=>G (k z.2) z.1) ⁻¹' A=
    ⋃j:ℕ,((fun z:ActualPalmIntervalPath r×ℝ=>k z.2) ⁻¹' {j})∩((fun z:ActualPalmIntervalPath r×ℝ=>G j z.1) ⁻¹' A):=by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · exact fun h=>⟨k z.2,rfl,h⟩
    · rintro ⟨j,hj,h⟩;simpa [hj] using h
  rw [he]
  exact MeasurableSet.iUnion fun j=>(MeasurableSet.singleton j |>.preimage (hk.comp measurable_snd)).inter (hA.preimage ((hG j).comp measurable_fst))

def actualPalmIntervalObservable (F:actualPalmCylinderSupClosure) (r:NNReal) (b:ActualPalmIntervalPath r) (v:ℝ):ℝ:=
  limsup (fun n:ℕ=>actualPalmIntervalMeshObservable F r n b v) atTop

theorem actualPalmIntervalObservableMeasurable (F:actualPalmCylinderSupClosure) (r:NNReal):
    Measurable (Function.uncurry (actualPalmIntervalObservable F r)):=
  Measurable.limsup (fun n=>actualPalmIntervalMeshObservableMeasurable F r n)

def actualPalmIntervalObservableIntegral (F:actualPalmCylinderSupClosure) (r s:NNReal) (b:ActualPalmIntervalPath r):ℝ:=
  ∫v in 0..(s:ℝ),actualPalmIntervalObservable F r b v

theorem actualPalmIntervalObservableIntegralMeasurable (F:actualPalmCylinderSupClosure) (r s:NNReal):
    Measurable (actualPalmIntervalObservableIntegral F r s):=by
  unfold actualPalmIntervalObservableIntegral
  have he:(fun b:ActualPalmIntervalPath r=>∫v in 0..(s:ℝ),actualPalmIntervalObservable F r b v)=(fun b=>∫v in Ioc 0 (s:ℝ),actualPalmIntervalObservable F r b v):=by funext b;exact intervalIntegral.integral_of_le (show 0≤(s:ℝ) from s.2)
  rw [he]
  exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (s:ℝ))) (actualPalmIntervalObservableMeasurable F r).stronglyMeasurable).measurable

theorem actualPalmActualIntervalObservableExactAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀v:ℝ,0≤v→v≤r→
      actualPalmIntervalObservable F r (actualPalmMarkedEnvIntervalPath r a) v=actualPalmMarkedEnvRealObs F a v.toNNReal:=by
  dsimp only
  filter_upwards [actualPalmMarkedPastEnvCylinderExactAE ρ hρ hρ1 p hp hpos V g] with a ha
  intro v hv hvr
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have H:=ha r v hv hvr
  have he:∀n,actualPalmIntervalMeshObservable F r n (actualPalmMarkedEnvIntervalPath r a) v=
      ((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a (actualPalmMarkedPastMeshTime r n v))).re:=by
    intro n
    unfold actualPalmIntervalMeshObservable
    rw [actualPalmMarkedEnvCylinderEval]
    rfl
  change actualPalmIntervalObservable F r (actualPalmMarkedEnvIntervalPath r a) v=_
  unfold actualPalmIntervalObservable
  simp_rw [he]
  rw [show limsup (fun n=>((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a (actualPalmMarkedPastMeshTime r n v))).re) atTop=
    actualPalmMarkedPastSup (actualPalmMarkedEnvCylinder ρ V g) r a v from rfl,H,actualPalmMarkedEnvCylinderEval]
  rfl

#print axioms actualPalmIntervalEvalMeasurable
#print axioms actualPalmIntervalMeshObservableMeasurable
#print axioms actualPalmIntervalObservableMeasurable
#print axioms actualPalmIntervalObservableIntegralMeasurable
#print axioms actualPalmActualIntervalObservableExactAE
end
end ASEPTwoPin
