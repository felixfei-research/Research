import ASEPActualPalmCloudGraphEndpointLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudGraphMartingaleSubAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (q r:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure) (hr:r∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudGraphM ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t a=
      actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a-actualPalmCloudGraphM ρ hρ hρ1 p hp hpos r hr t a:=by
  filter_upwards [actualPalmCloudGraphEndpointSubAE ρ hρ hρ1 p hp hpos q r hq hr,
    actualPalmCloudEnvObsSubFixedAE ρ hρ hρ1 p hp hpos q.1 r.1 0,
    actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos q.2 r.2] with a hX hY hZ
  intro t
  have H:=hX t
  unfold actualPalmCloudGraphEndpoint at H
  change actualPalmCloudEnvObs ρ hρ hρ1 (q.1-r.1) a 0=_ at hY
  simp only [Prod.fst_sub,Prod.snd_sub] at H
  rw [hY,hZ t] at H
  linarith

theorem actualPalmCloudGraphMartingaleSubMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (q r:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure) (hr:r∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε <
      |actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a-actualPalmCloudGraphM ρ hρ hρ1 p hp hpos r hr t a|}
      ≤ENNReal.ofReal (2*(T:ℝ)*actualPalmGraphEnergy (q-r)/ε^2):=by
  apply (measure_mono_ae (show ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
    a∈{a|∃t:NNReal,t≤T∧ε < |actualPalmCloudGraphM ρ hρ hρ1 p hp hpos q hq t a-actualPalmCloudGraphM ρ hρ hρ1 p hp hpos r hr t a|}→
    a∈{a|∃t:NNReal,t≤T∧ε < |actualPalmCloudGraphM ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t a|} from by
      filter_upwards [actualPalmCloudGraphMartingaleSubAE ρ hρ hρ1 p hp hpos q r hq hr] with a ha he
      obtain ⟨t,ht,hε'⟩:=he
      exact ⟨t,ht,by rwa [ha t]⟩)).trans
  exact actualPalmCloudGraphMMaximal ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) T ε hε

#print axioms actualPalmCloudGraphMartingaleSubAE
#print axioms actualPalmCloudGraphMartingaleSubMaximal
end
end ASEPTwoPin
