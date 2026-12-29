import ASEPActualPalmCadlagModificationUnique
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmCloudGraphM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):NNReal→ActualPalmMarkedRealTimePath→ℝ:=
  (actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos q hq).choose

def actualPalmCloudGraphEndpoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a+actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0+
    actualPalmCloudEnvAdditive ρ hρ hρ1 q.2 t a

theorem actualPalmCloudGraphEndpointFixedAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure) (t:NNReal):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq t a=actualPalmCloudEnvObs ρ hρ hρ1 q.1 a t:=by
  have H:∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
    actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a=actualPalmCloudEnvObs ρ hρ hρ1 q.1 a t-
      actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0-actualPalmCloudEnvAdditive ρ hρ hρ1 q.2 t a:=
    (actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.1 t
  filter_upwards [H] with a ha
  unfold actualPalmCloudGraphEndpoint
  rw [ha];ring

theorem actualPalmCloudGraphMRightContinuousAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t.toNNReal a)):=by
  filter_upwards [(actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.2] with a ha
  exact ha.1

theorem actualPalmCloudGraphEndpointRightContinuousAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq t.toNNReal a)):=by
  filter_upwards [actualPalmCloudGraphMRightContinuousAE ρ hρ hρ1 p hp hpos q hq,
    actualPalmCloudEnvAdditiveContinuousAE ρ hρ hρ1 p hp hpos q.2] with a hm ha
  intro t ht
  unfold actualPalmCloudGraphEndpoint
  exact ((hm t ht).add tendsto_const_nhds).add
    (((ha.comp continuous_real_toNNReal).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

theorem actualPalmCloudGraphMMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a| }≤
      ENNReal.ofReal (2*(T:ℝ)*actualPalmGraphEnergy q/ε^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq
  have H:actualPalmMarkedNaturalMartingaleProperty μ M∧(∀t,MemLp (M t) 2 μ)∧
    (∀t,(∫a,(M t a)^2 ∂μ)≤2*(t:ℝ)*actualPalmGraphEnergy q) :=by
    have h:=(actualPalmCloudGraphDynkinMartingale ρ hρ hρ1 p hp hpos q hq).choose_spec
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hDiff:∀s t,s≤t→∀B,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,M t a-M s a ∂μ=0:=by
    intro s t hst B hB
    rw [integral_sub (H.1.2.1 t).integrableOn (H.1.2.1 s).integrableOn,H.1.2.2 s t hst B hB,sub_self]
  apply (actualPalmL2RightContinuousMaximal μ actualPalmMarkedNaturalPast actualPalmMarkedNaturalPastMono actualPalmMarkedNaturalPastLE M H.2.1 H.1.1 hDiff
    (actualPalmCloudGraphMRightContinuousAE ρ hρ hρ1 p hp hpos q hq) ε hε T).trans
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (H.2.2 T) (sq_nonneg _))

#print axioms actualPalmCloudGraphM
#print axioms actualPalmCloudGraphEndpoint
#print axioms actualPalmCloudGraphEndpointFixedAE
#print axioms actualPalmCloudGraphMRightContinuousAE
#print axioms actualPalmCloudGraphEndpointRightContinuousAE
#print axioms actualPalmCloudGraphMMaximal
end
end ASEPTwoPin
