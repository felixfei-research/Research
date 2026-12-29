import ASEPActualPalmCloudBernoulliL2Map
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudBernoulliRealLpNormLE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    ‖actualPalmCloudBernoulliRealLp ρ hρ hρ1 f‖≤‖f‖:=by
  have hz:actualPalmCloudBernoulliRealLp ρ hρ hρ1 0=0:=by
    have H:=actualPalmCloudBernoulliRealLpSub ρ hρ hρ1 (0:GlobalCloudL2) 0
    simpa only [sub_self] using H
  simpa only [hz,sub_zero] using actualPalmCloudBernoulliRealLpDistance ρ hρ hρ1 f 0

def actualPalmCloudEnvObs (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (a:ActualPalmMarkedRealTimePath) (t:NNReal):ℝ:=
  actualPalmCloudBernoulliRealLp ρ hρ hρ1 f (actualPalmMarkedEnvRegularization a t)

theorem actualPalmCloudEnvObsJointMeasurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    Measurable (fun z:ActualPalmMarkedRealTimePath×ℝ=>actualPalmCloudEnvObs ρ hρ hρ1 f z.1 z.2.toNNReal):=
  (Lp.stronglyMeasurable _).measurable.comp (actualPalmMarkedEnvRegularizationJointMeasurable.comp (measurable_fst.prodMk (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd)))

theorem actualPalmMarkedEnvStationaryMeasurePreserving (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:NNReal):
    MeasurePreserving (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedEnvRegularization a t)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) (actualPalmBernoulliMeasure ρ hρ hρ1):=
  ⟨actualPalmMarkedEnvRegularizationMeasurable t,actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos t⟩

theorem actualPalmCloudEnvObsMemLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (t:NNReal):
    MemLp (fun a=>actualPalmCloudEnvObs ρ hρ hρ1 f a t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (Lp.memLp _).comp_measurePreserving (actualPalmMarkedEnvStationaryMeasurePreserving ρ hρ hρ1 p hp hpos t)

theorem actualPalmCloudEnvObsSquareMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (t:NNReal):
    (∫a,(actualPalmCloudEnvObs ρ hρ hρ1 f a t)^2 ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ‖actualPalmCloudBernoulliRealLp ρ hρ hρ1 f‖^2:=by
  let u:=actualPalmCloudBernoulliRealLp ρ hρ hρ1 f
  unfold actualPalmCloudEnvObs
  change (∫a,u (actualPalmMarkedEnvRegularization a t)^2 ∂_)=‖u‖^2
  let H:=fun η:ActualPalmConfig=>u η^2
  have hH:Measurable H:=(Lp.stronglyMeasurable u).measurable.pow_const 2
  calc
    _=∫η,H η ∂Measure.map (actualPalmMarkedEnvRegularization · t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
      (integral_map (actualPalmMarkedEnvRegularizationMeasurable t).aemeasurable hH.stronglyMeasurable.aestronglyMeasurable).symm
    _=_:=by
      rw [actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos t]
      unfold H
      rw [←actualPalmRealLpSquareIntegral _ _ (Lp.memLp u),Lp.toLp_coeFn]

theorem actualPalmCloudEnvObsSubFixedAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f g:GlobalCloudL2) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,actualPalmCloudEnvObs ρ hρ hρ1 (f-g) a t=
      actualPalmCloudEnvObs ρ hρ hρ1 f a t-actualPalmCloudEnvObs ρ hρ hρ1 g a t:=by
  let F:=actualPalmCloudBernoulliRealLp ρ hρ hρ1 f
  let G:=actualPalmCloudBernoulliRealLp ρ hρ hρ1 g
  have hA:∀ᵐη ∂actualPalmBernoulliMeasure ρ hρ hρ1,
    actualPalmCloudBernoulliRealLp ρ hρ hρ1 (f-g) η=F η-G η:=by
    rw [actualPalmCloudBernoulliRealLpSub]
    exact Lp.coeFn_sub F G
  have hMeas:MeasurableSet {η:ActualPalmConfig|actualPalmCloudBernoulliRealLp ρ hρ hρ1 (f-g) η=F η-G η}:=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable ((Lp.stronglyMeasurable F).measurable.sub (Lp.stronglyMeasurable G).measurable)
  let E:= {η:ActualPalmConfig|actualPalmCloudBernoulliRealLp ρ hρ hρ1 (f-g) η=F η-G η}
  change ∀ᵐη ∂actualPalmBernoulliMeasure ρ hρ hρ1,η∈E at hA
  rw [←actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos t] at hA
  exact (ae_map_iff (actualPalmMarkedEnvRegularizationMeasurable t).aemeasurable hMeas).mp hA

theorem actualPalmCloudEnvObsSupFixedAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) a t=actualPalmMarkedEnvRealObs F a t:=by
  have hA:∀ᵐη ∂actualPalmBernoulliMeasure ρ hρ hρ1,
    actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) η=(F.1 η).re:=by
    rw [actualPalmCloudBernoulliRealLpSup]
    exact (actualPalmBernoulliSupRealMemLp ρ hρ hρ1 F).coeFn_toLp
  have hMeas:MeasurableSet {η:ActualPalmConfig|actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) η=(F.1 η).re}:=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F))
  let E:={η:ActualPalmConfig|actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) η=(F.1 η).re}
  change ∀ᵐη ∂actualPalmBernoulliMeasure ρ hρ hρ1,η∈E at hA
  rw [←actualPalmMarkedEnvRegularizedStationary ρ hρ hρ1 p hp hpos t] at hA
  exact (ae_map_iff (actualPalmMarkedEnvRegularizationMeasurable t).aemeasurable hMeas).mp hA

#print axioms actualPalmCloudBernoulliRealLpNormLE
#print axioms actualPalmCloudEnvObsJointMeasurable
#print axioms actualPalmMarkedEnvStationaryMeasurePreserving
#print axioms actualPalmCloudEnvObsMemLp
#print axioms actualPalmCloudEnvObsSquareMean
#print axioms actualPalmCloudEnvObsSubFixedAE
#print axioms actualPalmCloudEnvObsSupFixedAE
end
end ASEPTwoPin
