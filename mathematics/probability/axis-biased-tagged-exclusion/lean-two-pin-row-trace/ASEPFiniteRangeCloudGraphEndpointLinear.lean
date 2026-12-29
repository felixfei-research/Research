import ASEPFiniteRangeCloudUnitPrimitiveMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCloudGraphEndpointSubAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q r:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (hr:r∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t a=
      asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq t a-asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos r hr t a:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let X:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq
  let Y:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos r hr
  let W:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr)
  have hRC:∀ᵐa ∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a-Y v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a-Y t.toNNReal a)):=by
    filter_upwards [asepFiniteRangeCloudGraphEndpointRightContinuousAE D hD ρ hρ hρ1 p hp hpos q hq,
      asepFiniteRangeCloudGraphEndpointRightContinuousAE D hD ρ hρ hρ1 p hp hpos r hr] with a hx hy
    exact fun t ht=>(hx t ht).sub (hy t ht)
  apply actualPalmRightContinuousFixedAEAllAE μ W (fun t a=>X t a-Y t a)
    (asepFiniteRangeCloudGraphEndpointRightContinuousAE D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr)) hRC
  intro t
  filter_upwards [asepFiniteRangeCloudGraphEndpointFixedAE D hD ρ hρ hρ1 p hp hpos q hq t,
    asepFiniteRangeCloudGraphEndpointFixedAE D hD ρ hρ hρ1 p hp hpos r hr t,
    asepFiniteRangeCloudGraphEndpointFixedAE D hD ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t,
    asepFiniteRangeCloudEnvObsSubFixedAE D hD ρ hρ hρ1 p hp hpos q.1 r.1 t] with a hq' hr' hd hsub
  change W t a= X t a-Y t a
  unfold W X Y
  rw [hq',hr',hd]
  exact hsub

theorem asepFiniteRangeCloudGraphCylinderEndpointBoundAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
    let hq:= (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg).2
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      |asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq t a|≤‖actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g‖:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
  let hq:= (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg).2
  let X:=asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hB (t:NNReal):∀ᵐa ∂μ,|X t a|≤‖F‖:=by
    have H:=asepFiniteRangeCloudEnvObsSupFixedAE D hD ρ hρ hρ1 p hp hpos F t
    have he:actualPalmSupClosureL2Map ρ hρ hρ1 F=q.1:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg
    rw [he] at H
    filter_upwards [asepFiniteRangeCloudGraphEndpointFixedAE D hD ρ hρ hρ1 p hp hpos q hq t,H] with a hx hF
    change |asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos q hq t a|≤_
    rw [hx,hF]
    exact asepFiniteRangeMarkedEnvRealObsBound D F a t
  have hQ:∀ᵐa ∂μ,∀(N:ℕ) (r:ℚ),|X (min (N:NNReal) (r:ℝ).toNNReal) a|≤‖F‖:=by
    rw [ae_all_iff];intro N;rw [ae_all_iff];intro r;exact hB _
  have hN:∀ᵐa ∂μ,∀N:ℕ,|X (N:NNReal) a|≤‖F‖:=by rw [ae_all_iff];intro N;exact hB _
  filter_upwards [hQ,hN,asepFiniteRangeCloudGraphEndpointRightContinuousAE D hD ρ hρ hρ1 p hp hpos q hq] with a hq' hn hx
  intro t
  by_contra! h
  obtain ⟨N,hN⟩:=exists_nat_ge t
  obtain ⟨s,hs,hS⟩:=(actualPalmDenseMaximalTimesHit X a (N:NNReal) ‖F‖ hx).mp ⟨t,hN,h⟩
  rcases hs with hs|hs
  · obtain ⟨r,rfl⟩:=hs
    exact (not_lt_of_ge (hq' N r)) hS
  · have hs':s.1=(N:NNReal):=congrArg Subtype.val hs
    rw [hs'] at hS
    exact (not_lt_of_ge (hn N)) hS

#print axioms asepFiniteRangeCloudGraphEndpointSubAE
#print axioms asepFiniteRangeCloudGraphCylinderEndpointBoundAE
end
end ASEPTwoPin
