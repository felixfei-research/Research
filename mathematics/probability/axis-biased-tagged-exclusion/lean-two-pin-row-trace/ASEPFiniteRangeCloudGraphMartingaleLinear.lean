import ASEPFiniteRangeCloudGraphEndpointLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeCloudGraphMartingaleSubAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q r:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (hr:r∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t a=
      asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a-asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a:=by
  filter_upwards [asepFiniteRangeCloudGraphEndpointSubAE D hD ρ hρ hρ1 p hp hpos q r hq hr,
    asepFiniteRangeCloudEnvObsSubFixedAE D hD ρ hρ hρ1 p hp hpos q.1 r.1 0,
    asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos q.2 r.2] with a hX hY hZ
  intro t
  have H:=hX t
  unfold asepFiniteRangeCloudGraphEndpoint at H
  change asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (q.1-r.1) a 0=_ at hY
  simp only [Prod.fst_sub,Prod.snd_sub] at H
  rw [hY,hZ t] at H
  linarith

theorem asepFiniteRangeCloudGraphMartingaleSubMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q r:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (hr:r∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε <
      |asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a-asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a|}
      ≤ENNReal.ofReal (2*(T:ℝ)*actualPalmGraphEnergy (q-r)/ε^2):=by
  apply (measure_mono_ae (show ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
    a∈{a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos q hq t a-asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos r hr t a|}→
    a∈{a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t a|} from by
      filter_upwards [asepFiniteRangeCloudGraphMartingaleSubAE D hD ρ hρ hρ1 p hp hpos q r hq hr] with a ha he
      obtain ⟨t,ht,hε'⟩:=he
      exact ⟨t,ht,by rwa [ha t]⟩)).trans
  exact asepFiniteRangeCloudGraphMMaximal D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) T ε hε

#print axioms asepFiniteRangeCloudGraphMartingaleSubAE
#print axioms asepFiniteRangeCloudGraphMartingaleSubMaximal
end
end ASEPTwoPin
