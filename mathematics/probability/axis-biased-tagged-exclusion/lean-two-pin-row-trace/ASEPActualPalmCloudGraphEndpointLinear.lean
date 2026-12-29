import ASEPActualPalmCloudUnitPrimitiveMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCloudGraphEndpointSubAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q r:GlobalCloudL2×GlobalCloudL2)
    (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure) (hr:r∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t a=
      actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq t a-actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos r hr t a:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let X:=actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq
  let Y:=actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos r hr
  let D:=actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr)
  have hRC:∀ᵐa ∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a-Y v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a-Y t.toNNReal a)):=by
    filter_upwards [actualPalmCloudGraphEndpointRightContinuousAE ρ hρ hρ1 p hp hpos q hq,
      actualPalmCloudGraphEndpointRightContinuousAE ρ hρ hρ1 p hp hpos r hr] with a hx hy
    exact fun t ht=>(hx t ht).sub (hy t ht)
  apply actualPalmRightContinuousFixedAEAllAE μ D (fun t a=>X t a-Y t a)
    (actualPalmCloudGraphEndpointRightContinuousAE ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr)) hRC
  intro t
  filter_upwards [actualPalmCloudGraphEndpointFixedAE ρ hρ hρ1 p hp hpos q hq t,
    actualPalmCloudGraphEndpointFixedAE ρ hρ hρ1 p hp hpos r hr t,
    actualPalmCloudGraphEndpointFixedAE ρ hρ hρ1 p hp hpos (q-r) (Submodule.sub_mem _ hq hr) t,
    actualPalmCloudEnvObsSubFixedAE ρ hρ hρ1 p hp hpos q.1 r.1 t] with a hq' hr' hd hsub
  change D t a= X t a-Y t a
  unfold D X Y
  rw [hq',hr',hd]
  exact hsub

theorem actualPalmCloudGraphCylinderEndpointBoundAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
    let hq:= (actualPalmMarkedCylinderGraphVector ρ p V g hg).2
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      |actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq t a|≤‖actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g‖:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
  let hq:= (actualPalmMarkedCylinderGraphVector ρ p V g hg).2
  let X:=actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hB (t:NNReal):∀ᵐa ∂μ,|X t a|≤‖F‖:=by
    have H:=actualPalmCloudEnvObsSupFixedAE ρ hρ hρ1 p hp hpos F t
    have he:actualPalmSupClosureL2Map ρ hρ hρ1 F=q.1:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg
    rw [he] at H
    filter_upwards [actualPalmCloudGraphEndpointFixedAE ρ hρ hρ1 p hp hpos q hq t,H] with a hx hF
    change |actualPalmCloudGraphEndpoint ρ hρ hρ1 p hp hpos q hq t a|≤_
    rw [hx,hF]
    exact actualPalmMarkedEnvRealObsBound F a t
  have hQ:∀ᵐa ∂μ,∀(N:ℕ) (r:ℚ),|X (min (N:NNReal) (r:ℝ).toNNReal) a|≤‖F‖:=by
    rw [ae_all_iff];intro N;rw [ae_all_iff];intro r;exact hB _
  have hN:∀ᵐa ∂μ,∀N:ℕ,|X (N:NNReal) a|≤‖F‖:=by rw [ae_all_iff];intro N;exact hB _
  filter_upwards [hQ,hN,actualPalmCloudGraphEndpointRightContinuousAE ρ hρ hρ1 p hp hpos q hq] with a hq' hn hx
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

#print axioms actualPalmCloudGraphEndpointSubAE
#print axioms actualPalmCloudGraphCylinderEndpointBoundAE
end
end ASEPTwoPin
