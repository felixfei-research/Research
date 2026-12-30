import ASEP1DLabMixtureMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem reversedLineRate_sum (S:Finset ℤ) (hSym:∀z:ℤ,z∈S↔ -z∈S) (p:ℤ→ℝ):
    (∑z∈S,reversedLineRate p z)=∑z∈S,p z:=by
  apply Finset.sum_bij (fun z _=>-z)
  · intro z hz;exact (hSym z).mp hz
  · intro z hz w hw he;omega
  · intro z hz;exact ⟨-z,(hSym z).mp hz,neg_neg z⟩
  · intro z hz;rfl
theorem labMixtureMean_Dynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t):
    labMixtureMean S ρ hρ hρ1 p hp F t-labMixtureMean S ρ hρ hρ1 p hp F s=
      ∫v in (s:ℝ)..(t:ℝ),labMixtureMean S ρ hρ hρ1 p hp (labEnvGenerator S p R L F) v.toNNReal:=by
  let G:=labEnvGenerator S p R L F
  let H:=F∘labComplement
  let E:=G∘labComplement
  let C':ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hG:Measurable G:=labEnvGenerator_measurable S p R L F hM
  have hG' :∀η,|G η|≤C':=labEnvGenerator_bound S p hp R L hR hL F C hC
  have hpos':0<∑z∈S,reversedLineRate p z:=by rw [reversedLineRate_sum S hSym p];exact hpos
  have H1:=particleLabMean_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst
  have H2:=particleLabMean_Dynkin S hS (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) hpos' R L hR hL hZ H (labComplement_support R F hF) (hM.comp labComplement_measurable) C (fun η=>hC _) s t hst
  have he:labEnvGenerator S (reversedLineRate p) R L H=E:=funext (labComplement_generator S hS hSym p R L hR hL hZ F hF)
  rw [he] at H2
  let m:=particleLabMean S ρ hρ hρ1 p hp G
  let n:=particleLabMean S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) E
  have hm:IntervalIntegrable (fun v:ℝ=>m v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable m (particleLabMean_measurable S ρ hρ hρ1 p hp G hG) C' (particleLabMean_bound S ρ hρ hρ1 p hp G C' hG') _ _
  have hn:IntervalIntegrable (fun v:ℝ=>n v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable n (particleLabMean_measurable S _ _ _ _ _ E (hG.comp labComplement_measurable)) C' (particleLabMean_bound S _ _ _ _ _ E C' (fun η=>hG' _)) _ _
  rw [labMixtureMean_expand S ρ hρ hρ1 p hp F hM C hC,labMixtureMean_expand S ρ hρ hρ1 p hp F hM C hC]
  have hE:(fun v:ℝ=>labMixtureMean S ρ hρ hρ1 p hp G v.toNNReal)=(fun v:ℝ=>ρ*m v.toNNReal+(1-ρ)*n v.toNNReal):=funext fun v=>labMixtureMean_expand S ρ hρ hρ1 p hp G hG C' hG' v.toNNReal
  rw [hE]
  change _=(∫v in (s:ℝ)..(t:ℝ),ρ*m v.toNNReal+(1-ρ)*n v.toNNReal)
  rw [intervalIntegral.integral_add (hm.const_mul _) (hn.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change particleLabMean S ρ hρ hρ1 p hp F t-particleLabMean S ρ hρ hρ1 p hp F s=∫v in (s:ℝ)..(t:ℝ),m v.toNNReal at H1
  change particleLabMean S (1-ρ) _ _ _ _ H t-particleLabMean S (1-ρ) _ _ _ _ H s=∫v in (s:ℝ)..(t:ℝ),n v.toNNReal at H2
  rw [←H1,←H2]
  ring
#print axioms reversedLineRate_sum
#print axioms labMixtureMean_Dynkin
end
end ASEP1D
