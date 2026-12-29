import ASEPFiniteRangeSupEnergyDualAdditiveMaximal
import ASEPActualPalmCloudEnvObservable
import ASEPActualPalmCloudBernoulliL2Map
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def asepFiniteRangeCloudEnvObs (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):ℝ:=
  actualPalmCloudBernoulliRealLp ρ hρ hρ1 f (asepFiniteRangeMarkedEnvRegularization D a t)

theorem asepFiniteRangeCloudEnvObsJointMeasurable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f z.1 z.2.toNNReal):=
  (Lp.stronglyMeasurable _).measurable.comp ((asepFiniteRangeMarkedEnvRegularizationJointMeasurable D).comp (measurable_fst.prodMk (actualPalmMarkedRealTimeClampMeasurable.comp measurable_snd)))

theorem asepFiniteRangeMarkedEnvStationaryMeasurePreserving (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (t:NNReal):
    MeasurePreserving (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedEnvRegularization D a t)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) (actualPalmBernoulliMeasure ρ hρ hρ1):=
  ⟨asepFiniteRangeMarkedEnvRegularizationMeasurable D t,asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t⟩

theorem asepFiniteRangeCloudEnvObsMemLp (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (t:NNReal):
    MemLp (fun a=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (Lp.memLp _).comp_measurePreserving (asepFiniteRangeMarkedEnvStationaryMeasurePreserving D hD ρ hρ hρ1 p hp hpos t)

theorem asepFiniteRangeCloudEnvObsSquareMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (t:NNReal):
    (∫a,(asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ‖actualPalmCloudBernoulliRealLp ρ hρ hρ1 f‖^2:=by
  let u:=actualPalmCloudBernoulliRealLp ρ hρ hρ1 f
  unfold asepFiniteRangeCloudEnvObs
  change (∫a,u (asepFiniteRangeMarkedEnvRegularization D a t)^2 ∂_)=‖u‖^2
  let H:=fun η:ActualPalmConfig=>u η^2
  have hH:Measurable H:=(Lp.stronglyMeasurable u).measurable.pow_const 2
  calc
    _=∫η,H η ∂Measure.map (asepFiniteRangeMarkedEnvRegularization D · t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
      (integral_map (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).aemeasurable hH.stronglyMeasurable.aestronglyMeasurable).symm
    _=_:=by
      rw [asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t]
      unfold H
      rw [←actualPalmRealLpSquareIntegral _ _ (Lp.memLp u),Lp.toLp_coeFn]

theorem asepFiniteRangeCloudEnvObsSubFixedAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f g:GlobalCloudL2) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (f-g) a t=
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t-asepFiniteRangeCloudEnvObs D ρ hρ hρ1 g a t:=by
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
  rw [←asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t] at hA
  exact (ae_map_iff (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).aemeasurable hMeas).mp hA

theorem asepFiniteRangeCloudEnvObsSupFixedAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) a t=asepFiniteRangeMarkedEnvRealObs D F a t:=by
  have hA:∀ᵐη ∂actualPalmBernoulliMeasure ρ hρ hρ1,
    actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) η=(F.1 η).re:=by
    rw [actualPalmCloudBernoulliRealLpSup]
    exact (actualPalmBernoulliSupRealMemLp ρ hρ hρ1 F).coeFn_toLp
  have hMeas:MeasurableSet {η:ActualPalmConfig|actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) η=(F.1 η).re}:=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Complex.continuous_re.measurable.comp (actualPalmSupObservableMeasurable F))
  let E:={η:ActualPalmConfig|actualPalmCloudBernoulliRealLp ρ hρ hρ1 (actualPalmSupClosureL2Map ρ hρ hρ1 F) η=(F.1 η).re}
  change ∀ᵐη ∂actualPalmBernoulliMeasure ρ hρ hρ1,η∈E at hA
  rw [←asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp t] at hA
  exact (ae_map_iff (asepFiniteRangeMarkedEnvRegularizationMeasurable D t).aemeasurable hMeas).mp hA

#print axioms asepFiniteRangeCloudEnvObsJointMeasurable
#print axioms asepFiniteRangeMarkedEnvStationaryMeasurePreserving
#print axioms asepFiniteRangeCloudEnvObsMemLp
#print axioms asepFiniteRangeCloudEnvObsSquareMean
#print axioms asepFiniteRangeCloudEnvObsSubFixedAE
#print axioms asepFiniteRangeCloudEnvObsSupFixedAE
end
end ASEPTwoPin
