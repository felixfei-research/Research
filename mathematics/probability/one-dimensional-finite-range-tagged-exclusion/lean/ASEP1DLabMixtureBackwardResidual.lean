import ASEP1DParticleLabBackwardResidual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labMixtureBackwardResidual_weight (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F D:(ℤ→Bool)→ℝ) (hF:Measurable F) (hD:Measurable D) (C K:ℝ) (hC:∀η,|F η|≤C) (hK:∀η,|D η|≤K)
    (s t:NNReal) (hst:s≤t) (g:LabTrajectory→ℝ) (hg:Measurable g) (B:ℝ) (hB:0≤B) (hgB:∀a,|g a|≤B):
    labMixtureWeightedMean S ρ hρ hρ1 p hp g F s-labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-
      (∫u in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp g D u.toNNReal)=
        ρ*(∫a,(g ∘ labTrajectory S) a*particleLabBackwardResidual S F D s t a ∂pathLaw S ρ hρ hρ1 p hp)+
        (1-ρ)*(∫a,(g ∘ holeLabTrajectory S) a*particleLabBackwardResidual S (F∘labComplement) (D∘labComplement) s t a ∂pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))) :=by
  let gp:=g∘labTrajectory S
  let gh:=g∘holeLabTrajectory S
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  have hr:0<1-ρ:=by linarith
  have hr1:1-ρ<1:=by linarith
  have hgp:Measurable gp:=hg.comp (labTrajectory_measurable S)
  have hgh:Measurable gh:=hg.comp (holeLabTrajectory_measurable S)
  let E:=D∘labComplement
  let J:=F∘labComplement
  let m:=particleLabWeightedMean S ρ hρ hρ1 p hp gp D
  let n:=particleLabWeightedMean S (1-ρ) hr hr1 q hq gh E
  have H1:=particleLabBackwardResidual_weight S ρ hρ hρ1 p hp F D hF hD C K hC hK s t hst gp hgp B hB (fun a=>hgB _)
  have H2:=particleLabBackwardResidual_weight S (1-ρ) hr hr1 q hq J E (hF.comp labComplement_measurable) (hD.comp labComplement_measurable) C K (fun η=>hC _) (fun η=>hK _) s t hst gh hgh B hB (fun a=>hgB _)
  have hm:IntervalIntegrable (fun v:ℝ=>m v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable m (particleLabWeightedMean_measurable S ρ hρ hρ1 p hp gp hgp D hD) (B*K) (particleLabWeightedMean_bound S ρ hρ hρ1 p hp gp B hB (fun a=>hgB _) D K hK) _ _
  have hn:IntervalIntegrable (fun v:ℝ=>n v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable n (particleLabWeightedMean_measurable S _ _ _ _ _ gh hgh E (hD.comp labComplement_measurable)) (B*K) (particleLabWeightedMean_bound S _ _ _ _ _ gh B hB (fun a=>hgB _) E K (fun η=>hK _)) _ _
  rw [labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hg B hB hgB F hF C hC,labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hg B hB hgB F hF C hC]
  have he:(fun v:ℝ=>labMixtureWeightedMean S ρ hρ hρ1 p hp g D v.toNNReal)=(fun v:ℝ=>ρ*m v.toNNReal+(1-ρ)*n v.toNNReal):=funext fun v=>labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hg B hB hgB D hD K hK v.toNNReal
  rw [he,intervalIntegral.integral_add (hm.const_mul _) (hn.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change _=ρ*(∫a,gp a*particleLabBackwardResidual S F D s t a ∂pathLaw S ρ hρ hρ1 p hp)+(1-ρ)*(∫a,gh a*particleLabBackwardResidual S J E s t a ∂pathLaw S (1-ρ) hr hr1 q hq)
  rw [H1,H2]
  change ρ*particleLabWeightedMean S ρ hρ hρ1 p hp gp F s+(1-ρ)*particleLabWeightedMean S (1-ρ) hr hr1 q hq gh J s-
    (ρ*particleLabWeightedMean S ρ hρ hρ1 p hp gp F t+(1-ρ)*particleLabWeightedMean S (1-ρ) hr hr1 q hq gh J t)-
    (ρ*(∫v in (s:ℝ)..(t:ℝ),m v.toNNReal)+(1-ρ)*(∫v in (s:ℝ)..(t:ℝ),n v.toNNReal))=_ 
  unfold m n
  ring
#print axioms labMixtureBackwardResidual_weight
end
end ASEP1D
