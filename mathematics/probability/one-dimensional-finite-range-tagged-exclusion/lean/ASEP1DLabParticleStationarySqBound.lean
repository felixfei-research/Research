import ASEP1DLabWeightedBlockAverageVariance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem particleLab_stationarySqBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ρ*(∫a,F (actualLabOccupation S a t)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤∫η,F η^2 ∂palmMeasure ρ hρ hρ1:=by
  let G:=fun η=>F η ^ 2
  have hG:Measurable G:=hF.pow_const 2
  have hGb:∀η,|G η|≤C^2:=by
    intro η;unfold G;rw [abs_of_nonneg (sq_nonneg _)];nlinarith [hC η,abs_nonneg (F η),sq_abs (F η)]
  have H:=labMixtureWeightedMean_expand S ρ hρ hρ1 p hp (fun _=>1) measurable_const 1 (by norm_num) (fun _=>by norm_num) G hG (C^2) hGb t
  unfold labMixtureWeightedMean at H
  simp only [one_mul] at H
  rw [←integral_map (show Measurable (fun a:LabTrajectory=>a t) from measurable_pi_apply t).aemeasurable hG.stronglyMeasurable.aestronglyMeasurable,
      labMixture_stationary S hS hSym ρ hρ hρ1 p hp hpos t] at H
  let ν:=pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))
  change (∫η,G η ∂palmMeasure ρ hρ hρ1)=
    ρ*(∫a,(1:ℝ)*G (actualLabOccupation S a t) ∂pathLaw S ρ hρ hρ1 p hp)+
      (1-ρ)*(∫a,(1:ℝ)*G (labComplement (actualLabOccupation S a t)) ∂ν) at H
  simp only [one_mul] at H
  have h0:0≤∫a,G (labComplement (actualLabOccupation S a t)) ∂ν:=integral_nonneg fun a=>sq_nonneg _
  change ρ*(∫a,G (actualLabOccupation S a t) ∂pathLaw S ρ hρ hρ1 p hp)≤∫η,G η ∂palmMeasure ρ hρ hρ1
  rw [H]
  linarith [mul_nonneg (show 0≤1-ρ by linarith) h0]
#print axioms particleLab_stationarySqBound
end
end ASEP1D
