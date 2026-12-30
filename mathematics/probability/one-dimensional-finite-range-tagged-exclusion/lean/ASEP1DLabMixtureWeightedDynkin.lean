import ASEP1DLabMixtureWeightedMean
import ASEP1DLabMixtureMeanDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labMixtureWeightedMean_Dynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (g:LabTrajectory→ℝ) (hg:@Measurable _ _ (labPast s) _ g)
    (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-labMixtureWeightedMean S ρ hρ hρ1 p hp g F s=
      ∫v in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp g (labEnvGenerator S p R L F) v.toNNReal:=by
  have hgM:Measurable g:=hg.mono (labPast_le s) le_rfl
  let gp:=g∘labTrajectory S
  let gh:=g∘holeLabTrajectory S
  have hgp:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) gp:=(hg.comp (labTrajectory_past S s)).stronglyMeasurable
  have hgh:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) gh:=(hg.comp (holeLabTrajectory_past S s)).stronglyMeasurable
  let G:=labEnvGenerator S p R L F
  let H:=F∘labComplement
  let E:=G∘labComplement
  let C':ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hG:Measurable G:=labEnvGenerator_measurable S p R L F hM
  have hG' :∀η,|G η|≤C':=labEnvGenerator_bound S p hp R L hR hL F C hC
  have hpos':0<∑z∈S,reversedLineRate p z:=by rw [reversedLineRate_sum S hSym p];exact hpos
  have H1:=particleLabWeightedMean_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst gp hgp K hK (fun a=>hgK _)
  have H2:=particleLabWeightedMean_Dynkin S hS (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) hpos' R L hR hL hZ H (labComplement_support R F hF) (hM.comp labComplement_measurable) C (fun η=>hC _) s t hst gh hgh K hK (fun a=>hgK _)
  have he:labEnvGenerator S (reversedLineRate p) R L H=E:=funext (labComplement_generator S hS hSym p R L hR hL hZ F hF)
  rw [he] at H2
  let m:=particleLabWeightedMean S ρ hρ hρ1 p hp gp G
  let n:=particleLabWeightedMean S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) gh E
  have hm:IntervalIntegrable (fun v:ℝ=>m v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable m (particleLabWeightedMean_measurable S ρ hρ hρ1 p hp gp (hgp.mono (asepFiniteRangeMarkedNaturalPastLE _ s)).measurable G hG) (K*C') (particleLabWeightedMean_bound S ρ hρ hρ1 p hp gp K hK (fun a=>hgK _) G C' hG') _ _
  have hn:IntervalIntegrable (fun v:ℝ=>n v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable n (particleLabWeightedMean_measurable S _ _ _ _ _ gh (hgh.mono (asepFiniteRangeMarkedNaturalPastLE _ s)).measurable E (hG.comp labComplement_measurable)) (K*C') (particleLabWeightedMean_bound S _ _ _ _ _ gh K hK (fun a=>hgK _) E C' (fun η=>hG' _)) _ _
  rw [labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hgM K hK hgK F hM C hC,labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hgM K hK hgK F hM C hC]
  have hE:(fun v:ℝ=>labMixtureWeightedMean S ρ hρ hρ1 p hp g G v.toNNReal)=(fun v:ℝ=>ρ*m v.toNNReal+(1-ρ)*n v.toNNReal):=funext fun v=>labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hgM K hK hgK G hG C' hG' v.toNNReal
  rw [hE]
  change _=(∫v in (s:ℝ)..(t:ℝ),ρ*m v.toNNReal+(1-ρ)*n v.toNNReal)
  rw [intervalIntegral.integral_add (hm.const_mul _) (hn.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change particleLabWeightedMean S ρ hρ hρ1 p hp gp F t-particleLabWeightedMean S ρ hρ hρ1 p hp gp F s=∫v in (s:ℝ)..(t:ℝ),m v.toNNReal at H1
  change particleLabWeightedMean S (1-ρ) _ _ _ _ gh H t-particleLabWeightedMean S (1-ρ) _ _ _ _ gh H s=∫v in (s:ℝ)..(t:ℝ),n v.toNNReal at H2
  rw [←H1,←H2]
  ring
#print axioms labMixtureWeightedMean_Dynkin
end
end ASEP1D
