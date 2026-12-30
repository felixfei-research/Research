import ASEP1DLabStationaryEval
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labMixture_endpointEnergyBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t):
    let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
    let J2:ℝ:=(∑z∈S,p z)*(2*((R+3*L:ℤ):ℝ)+1)*(2*J)
    let E:=∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1
    (∫a,(F (a t)-F (a s))^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤
      ((t:ℝ)-(s:ℝ))*E+2*C*J2*((t:ℝ)-(s:ℝ))^2:=by
  dsimp only
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  let J2:ℝ:=(∑z∈S,p z)*(2*((R+3*L:ℤ):ℝ)+1)*(2*J)
  let D:=labEnvGenerator S p R L F
  let D2:=labEnvGenerator S p (R+2*L) L D
  let g:LabTrajectory→ℝ:=fun a=>F (a s)
  let b:=labMixtureWeightedMean S ρ hρ hρ1 p hp g D
  let e:=labMixtureWeightedMean S ρ hρ hρ1 p hp g D2
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  have hg:@Measurable _ _ (labPast s) _ g:=hM.comp (labPast_eval s s le_rfl)
  have hgM:Measurable g:=hg.mono (labPast_le s) le_rfl
  have hD:labPhysicalSupport (R+2*L) D:=labEnvGenerator_support S p R L (by omega) hZ F hF
  have hDM:Measurable D:=labEnvGenerator_measurable S p R L F hM
  have hJ:∀η,|D η|≤J:=labEnvGenerator_bound S p hp R L hR (by omega) F C hC
  have hD2M:Measurable D2:=labEnvGenerator_measurable S p (R+2*L) L D hDM
  have hJ2:∀η,|D2 η|≤J2:=by
    intro η
    have H:=labEnvGenerator_bound S p hp (R+2*L) L (by omega) (by omega) D J hJ η
    change |D2 η|≤_ at H
    rw [show R+2*L+L=R+3*L by ring] at H
    exact H
  have b0:∀v:NNReal,s≤v→|b v-b s|≤C*J2*((v:ℝ)-(s:ℝ)):=by
    intro v hsv
    have H:=labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos (R+2*L) L (by omega) (by omega) hZ D hD hDM J hJ s v hsv g hg C hC0 (fun a=>hC _)
    change b v-b s=∫r in (s:ℝ)..(v:ℝ),e r.toNNReal at H
    rw [H,←Real.norm_eq_abs]
    have Hb:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=(v:ℝ)) (C:=C*J2) (f:=fun r=>e r.toNNReal) (fun r _=>by rw [Real.norm_eq_abs];exact labMixtureWeightedMean_bound S ρ hρ hρ1 p hp g C hC0 (fun a=>hC _) D2 J2 hJ2 _)
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsv))] at Hb
    exact Hb
  have bI:IntervalIntegrable (fun r:ℝ=>b r.toNNReal) volume (s:ℝ) (t:ℝ):=boundedTime_intervalIntegrable b (labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp g hgM C hC0 (fun a=>hC _) D hDM J hJ) (C*J) (labMixtureWeightedMean_bound S ρ hρ hρ1 p hp g C hC0 (fun a=>hC _) D J hJ) _ _
  let δ:ℝ:=(t:ℝ)-(s:ℝ)
  have hδ:0≤δ:=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hJ20:0≤J2:=(abs_nonneg _).trans (hJ2 default)
  have bErr:|(∫r in (s:ℝ)..(t:ℝ),b r.toNNReal)-δ*b s|≤C*J2*δ^2:=by
    rw [show δ*b s=(∫r in (s:ℝ)..(t:ℝ),b s) by simp [δ,intervalIntegral.integral_const]]
    rw [←intervalIntegral.integral_sub bI intervalIntegrable_const,←Real.norm_eq_abs]
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=C*J2*δ) (f:=fun r=>b r.toNNReal-b s) (fun r hr=>by
      rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr hst)] at hr
      have hr0:0≤r:=(NNReal.coe_nonneg s).trans hr.1.le
      have hsr:s≤r.toNNReal:=by rw [←Real.toNNReal_coe (r:=s)];exact Real.toNNReal_mono hr.1.le
      rw [Real.norm_eq_abs]
      have H:=b0 r.toNNReal hsr
      rw [Real.coe_toNNReal _ hr0] at H
      exact H.trans (mul_le_mul_of_nonneg_left (by unfold δ;linarith [hr.2]) (mul_nonneg hC0 hJ20)))
    rw [abs_of_nonneg hδ] at H
    convert H using 1 <;> ring
  have hDyn:=labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR (by omega) hZ F hF hM C hC s t hst g hg C hC0 (fun a=>hC _)
  change labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-labMixtureWeightedMean S ρ hρ hρ1 p hp g F s=∫r in (s:ℝ)..(t:ℝ),b r.toNNReal at hDyn
  have hEnd:=labMixture_endpointSquare S hS hSym ρ hρ hρ1 p hp hpos s t F hM C hC
  change _=2*(labMixtureWeightedMean S ρ hρ hρ1 p hp g F s-labMixtureWeightedMean S ρ hρ hρ1 p hp g F t) at hEnd
  have hb: b s=∫η,F η*D η∂palmMeasure ρ hρ hρ1:=labMixture_currentCovariance S hS hSym ρ hρ hρ1 p hp hpos s F D hM hDM
  have hE:=labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R L hR (by omega) hZ F hF hM C hC
  change _=-2*(∫η,F η*D η∂palmMeasure ρ hρ hρ1) at hE
  rw [hEnd,hE,←hb]
  change _≤δ*(-2*b s)+2*C*J2*δ^2
  linarith [(abs_le.mp bErr).1]
#print axioms labMixture_endpointEnergyBound
end
end ASEP1D
