import LondonActualSmearPotential

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Actual product Coulomb integral of any two translates and
dilates of the normalized positive unit blob is finite, positive,
and uniformly bounded by the inverse second radius. -/
theorem actual_london_smear_pair_bound
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)(x y:E){r s:ℝ}(hr:0<r)(hs:0<s):
    Integrable (fun p:E×E=>londonBlob ζ x r p.1*londonCoulombKernel p.1 p.2*londonBlob ζ y s p.2) (μ.prod μ) ∧
    0≤londonSmearPair μ ζ x y r s ∧
    londonSmearPair μ ζ x y r s≤s⁻¹*(1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)):=by
  let F:=fun p:E×E=>londonBlob ζ x r p.1*londonCoulombKernel p.1 p.2*londonBlob ζ y s p.2
  let A:=s⁻¹*(1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1))
  have hA:0≤A:=by unfold A;positivity
  have hF:Measurable F:=by unfold F londonBlob londonCoulombKernel;fun_prop
  have hFn:∀p,0≤F p:=fun p=>mul_nonneg
    (mul_nonneg (actual_london_blob_nonnegative ζ hPos x hr p.1) (actual_london_coulomb_kernel_nonneg p.1 p.2))
    (actual_london_blob_nonnegative ζ hPos y hs p.2)
  have hPot(u:E):=actual_london_smear_potential_bound μ hDim ζ hζ.measurable hζint hMass hPos hB hCap u y hs
  have hRow(u:E):Integrable (fun v=>F (u,v)) μ:=by
    convert (hPot u).1.const_mul (londonBlob ζ x r u) using 1
    funext v
    unfold F
    ring
  have hR(u:E):(∫v,F (u,v) ∂μ)=londonBlob ζ x r u*londonSmearPotential μ ζ y s u:=by
    unfold londonSmearPotential F
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun v=>by ring)
  have hRNorm(u:E):(∫v,‖F (u,v)‖ ∂μ)=∫v,F (u,v) ∂μ:=by
    apply integral_congr_ae
    exact Eventually.of_forall (fun v=>Real.norm_of_nonneg (hFn (u,v)))
  have hRBound(u:E):(∫v,F (u,v) ∂μ)≤A*londonBlob ζ x r u:=by
    rw [hR,mul_comm A]
    exact mul_le_mul_of_nonneg_left (hPot u).2.2 (actual_london_blob_nonnegative ζ hPos x hr u)
  have hBlob:=actual_london_blob_integrable μ ζ x hr hζint
  have hRi:Integrable (fun u=>∫v,‖F (u,v)‖ ∂μ) μ:=by
    apply (hBlob.const_mul A).mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply Eventually.of_forall
    intro u
    rw [hRNorm,Real.norm_of_nonneg (integral_nonneg (fun v=>hFn (u,v)))]
    exact hRBound u
  have hi:Integrable F (μ.prod μ):=(integrable_prod_iff hF.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hRow,hRi⟩
  refine ⟨hi,integral_nonneg hFn,?_⟩
  change (∫p,F p ∂(μ.prod μ))≤_
  rw [integral_prod F hi]
  have H:=integral_mono hi.integral_prod_left (hBlob.const_mul A) hRBound
  rw [integral_const_mul,actual_london_blob_mass μ hDim ζ x hr,hMass,mul_one] at H
  exact H

theorem actual_london_smear_pair_symmetric
    (ζ:E→ℝ)(x y:E)(r s:ℝ):
    londonSmearPair μ ζ x y r s=londonSmearPair μ ζ y x s r:=by
  unfold londonSmearPair
  rw [←integral_prod_swap (f:=fun p:E×E=>londonBlob ζ y s p.1*londonCoulombKernel p.1 p.2*londonBlob ζ x r p.2)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  unfold londonCoulombKernel
  change londonBlob ζ x r p.1*‖p.1-p.2‖⁻¹*londonBlob ζ y s p.2=
    londonBlob ζ y s p.2*‖p.2-p.1‖⁻¹*londonBlob ζ x r p.1
  rw [norm_sub_rev p.2 p.1]
  ring

#print axioms actual_london_smear_pair_bound
#print axioms actual_london_smear_pair_symmetric
end
end LondonLower
