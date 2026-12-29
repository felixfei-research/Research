import ASEPActualPalmCadlagModificationUnique
import ASEPFiniteRangeCloudGraphDynkinMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeCloudGraphM (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ:=
  (asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos q hq).choose

def asepFiniteRangeCloudGraphEndpoint (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a+asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0+
    asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 q.2 t a

theorem asepFiniteRangeCloudGraphEndpointFixedAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq t a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a t:=by
  have H:∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
    asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a t-
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 q.2 t a:=
    (asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.1 t
  filter_upwards [H] with a ha
  unfold asepFiniteRangeCloudGraphEndpoint
  rw [ha];ring

theorem asepFiniteRangeCloudGraphMRightContinuousAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t.toNNReal a)):=by
  filter_upwards [(asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos q hq).choose_spec.2.2.2.2] with a ha
  exact ha.1

theorem asepFiniteRangeCloudGraphEndpointRightContinuousAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq t.toNNReal a)):=by
  filter_upwards [asepFiniteRangeCloudGraphMRightContinuousAE D hD ρ hρ hρ1 p hp hpos q hq,
    asepFiniteRangeCloudEnvAdditiveContinuousAE D hD ρ hρ hρ1 p hp hpos q.2] with a hm ha
  intro t ht
  unfold asepFiniteRangeCloudGraphEndpoint
  exact ((hm t ht).add tendsto_const_nhds).add
    (((ha.comp continuous_real_toNNReal).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

theorem asepFiniteRangeCloudGraphMMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a| }≤
      ENNReal.ofReal (2*(T:ℝ)*actualPalmGraphEnergy q/ε^2):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq
  have H:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M∧(∀t,MemLp (M t) 2 μ)∧
    (∀t,(∫a,(M t a)^2 ∂μ)≤2*(t:ℝ)*actualPalmGraphEnergy q) :=by
    have h:=(asepFiniteRangeCloudGraphDynkinMartingale D hD ρ hρ hρ1 p hp hpos q hq).choose_spec
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hDiff:∀s t,s≤t→∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,M t a-M s a ∂μ=0:=by
    intro s t hst B hB
    rw [integral_sub (H.1.2.1 t).integrableOn (H.1.2.1 s).integrableOn,H.1.2.2 s t hst B hB,sub_self]
  apply (actualPalmL2RightContinuousMaximal μ (asepFiniteRangeMarkedNaturalPast D) (asepFiniteRangeMarkedNaturalPastMono D) (asepFiniteRangeMarkedNaturalPastLE D) M H.2.1 H.1.1 hDiff
    (asepFiniteRangeCloudGraphMRightContinuousAE D hD ρ hρ hρ1 p hp hpos q hq) ε hε T).trans
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (H.2.2 T) (sq_nonneg _))

#print axioms asepFiniteRangeCloudGraphM
#print axioms asepFiniteRangeCloudGraphEndpoint
#print axioms asepFiniteRangeCloudGraphEndpointFixedAE
#print axioms asepFiniteRangeCloudGraphMRightContinuousAE
#print axioms asepFiniteRangeCloudGraphEndpointRightContinuousAE
#print axioms asepFiniteRangeCloudGraphMMaximal
end
end ASEPTwoPin
