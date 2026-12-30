import ASEP1DGenericAdditiveEnergyBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labResidual_energyBoth (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t):
    let E:=∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1
    let δ:ℝ:=(t:ℝ)-(s:ℝ)
    (∫a,(labForwardResidual S p R L F s t a)^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤δ*E ∧
    (∫a,(labBackwardResidual S p R L F s t a)^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤δ*E:=by
  dsimp only
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  let J2:ℝ:=(∑z∈S,p z)*(2*((R+3*L:ℤ):ℝ)+1)*(2*J)
  let E:=∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1
  let M:=fun s t:NNReal=>∫a,(labForwardResidual S p R L F s t a)^2∂μ
  let N:=fun s t:NNReal=>∫a,(labBackwardResidual S p R L F s t a)^2∂μ
  let δ:ℝ:=(t:ℝ)-(s:ℝ)
  have Hb(e:ℝ)(he:0<e)(r u:NNReal)(hru:r≤u):M r u≤((1+e)*E)*((u:ℝ)-(r:ℝ))+((1+e)*2*C*J2+(1+1/e)*J^2)*((u:ℝ)-(r:ℝ))^2 ∧
      N r u≤((1+e)*E)*((u:ℝ)-(r:ℝ))+((1+e)*2*C*J2+(1+1/e)*J^2)*((u:ℝ)-(r:ℝ))^2:=by
    have H:=labResidual_shortEnergyBoth S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC r u hru e he
    convert H using 2 <;> ring
  have hMAdd:∀r u v:NNReal,r≤u→u≤v→M r v=M r u+M u v:=fun r u v hru huv=>labForwardResidual_energyAdd S hS hSym ρ hρ hρ1 p hp hpos r u v hru huv R L hR hL hZ F hF hM C hC
  have hNAdd:∀r u v:NNReal,r≤u→u≤v→N r v=N r u+N u v:=fun r u v hru huv=>labBackwardResidual_energyAdd S hS hSym ρ hρ hρ1 p hp hpos r u v hru huv R L hR hL hZ F hF hM C hC
  have H(e:ℝ)(he:0<e):M s t≤((1+e)*E)*δ∧N s t≤((1+e)*E)*δ:=by
    let B:=((1+e)*2*C*J2+(1+1/e)*J^2)
    exact ⟨additiveEnergy_linearBound M hMAdd ((1+e)*E) B (fun r u h=> (Hb e he r u h).1) s t hst,
      additiveEnergy_linearBound N hNAdd ((1+e)*E) B (fun r u h=> (Hb e he r u h).2) s t hst⟩
  have hLim:Tendsto (fun e:ℝ=>((1+e)*E)*δ) (𝓝[>] 0) (𝓝 (δ*E)):=by
    have hC:Continuous (fun e:ℝ=>((1+e)*E)*δ):=by fun_prop
    have h:=hC.continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [add_zero,one_mul,mul_comm E δ] using h
  change M s t≤δ*E∧N s t≤δ*E
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by filter_upwards [self_mem_nhdsWithin] with e he;exact (H e he).1)
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by filter_upwards [self_mem_nhdsWithin] with e he;exact (H e he).2)
#print axioms labResidual_energyBoth
end
end ASEP1D
