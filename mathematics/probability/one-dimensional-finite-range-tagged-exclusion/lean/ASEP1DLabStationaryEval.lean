import ASEP1DLabResidualEnergyAdd
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labMixture_evalIntegral (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    (∫a,F (a t)∂labMixtureLaw S ρ hρ hρ1 p hp)=∫η,F η∂palmMeasure ρ hρ hρ1:=by
  rw [←integral_map (show Measurable (fun a:LabTrajectory=>a t) from measurable_pi_apply t).aemeasurable hF.stronglyMeasurable.aestronglyMeasurable,labMixture_stationary S hS hSym ρ hρ hρ1 p hp hpos]
theorem labMixture_currentCovariance (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (F G:(ℤ→Bool)→ℝ) (hF:Measurable F) (hG:Measurable G):
    labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>F (a t)) G t=∫η,F η*G η∂palmMeasure ρ hρ hρ1:=by
  unfold labMixtureWeightedMean
  exact labMixture_evalIntegral S hS hSym ρ hρ hρ1 p hp hpos t _ (hF.mul hG)
theorem labMixture_endpointSquare (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫a,(F (a t)-F (a s))^2∂labMixtureLaw S ρ hρ hρ1 p hp)=
      2*(labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>F (a s)) F s-
        labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>F (a s)) F t):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hf(w:NNReal):MemLp (fun a:LabTrajectory=>F (a w)) 2 μ:=MemLp.of_bound (hF.comp (measurable_pi_apply w)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _)
  have hs(w:NNReal):Integrable (fun a:LabTrajectory=>F (a w)^2) μ:=by simpa only [pow_two] using (hf w).integrable_mul (hf w)
  have hst:Integrable (fun a:LabTrajectory=>F (a s)*F (a t)) μ:=(hf s).integrable_mul (hf t)
  unfold labMixtureWeightedMean
  change (∫a,(F (a t)-F (a s))^2∂μ)=_
  calc
    _=∫a,((fun a:LabTrajectory=>F (a t)^2)+(fun a:LabTrajectory=>F (a s)^2)) a-2*(F (a s)*F (a t))∂μ:=by apply integral_congr_ae;exact Eventually.of_forall fun a=>by simp only [Pi.add_apply];ring
    _=_:=by
      rw [integral_sub ((hs t).add (hs s)) (hst.const_mul 2)]
      simp only [Pi.add_apply]
      rw [integral_add (hs t) (hs s),integral_const_mul,labMixture_evalIntegral S hS hSym ρ hρ hρ1 p hp hpos t _ (hF.pow_const 2),labMixture_evalIntegral S hS hSym ρ hρ hρ1 p hp hpos s _ (hF.pow_const 2)]
      simp_rw [←pow_two]
      rw [labMixture_evalIntegral S hS hSym ρ hρ hρ1 p hp hpos s _ (hF.pow_const 2)]
      ring
#print axioms labMixture_evalIntegral
#print axioms labMixture_currentCovariance
#print axioms labMixture_endpointSquare
end
end ASEP1D
