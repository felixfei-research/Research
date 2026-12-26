import LondonActualSignedChargeSmooth

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

/-- The actual signed defect Coulomb potential has a continuous
physical gradient and global bounds, derived from the genuine
finite signed smooth blob density. No supplied differentiability
or continuity of the Coulomb potential. -/
theorem actual_london_signed_potential_field
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J):
    let ρ:=londonSignedDensity ζ w x r T
    let g:=londonSignedGradient grad w x r T
    let Φ:=londonChargePotential μ ρ
    let F:=londonShiftedCoulomb μ g
    let Bρ:=∑j∈T,|w j| *(r j^3)⁻¹*B
    let Bg:=∑j∈T,|w j| *(r j^4)⁻¹*C
    Continuous Φ ∧ Continuous F ∧ (∀u,HasFDerivAt Φ (innerSL ℝ (F u)) u) ∧
      (∀u,‖Φ u‖≤Bρ*(8/3:ℝ)*μ.real (closedBall (0:E) 1)+∫z,‖ρ z‖ ∂μ) ∧
      (∀u,‖F u‖≤Bg*(8/3:ℝ)*μ.real (closedBall (0:E) 1)+∫z,‖g z‖ ∂μ):=by
  dsimp only
  have hP(v:E):=actual_london_signed_gradient_derivative ζ grad hDeriv w x r hr T v
  have hρ:Continuous (londonSignedDensity ζ w x r T):=continuous_iff_continuousAt.mpr (fun v=>(hP v).continuousAt)
  have hG:=actual_london_signed_gradient_continuous grad hGrad w x r T
  obtain ⟨hρI,hGI,hBρ,hBg,hρBound,hGB,hρSupp,hGS⟩:=
    actual_london_signed_charge_bounds μ ζ grad hζ hGrad hζI hGradI hB hC hBound hGBound hSupp hGSupp w x r hr T
  have H:=actual_london_charge_potential_continuity_gradient μ hDim (londonSignedDensity ζ w x r T)
    (londonSignedGradient grad w x r T) hρ hG hP hBg hρBound hGB hρSupp hGS
  refine ⟨H.1,H.2.1,H.2.2,?_,?_⟩
  · intro u
    rw [actual_london_charge_potential_shift]
    exact (actual_london_shifted_coulomb_uniform μ hDim _ hρ hρI hBρ hρBound u).2
  · intro u
    exact (actual_london_shifted_coulomb_uniform μ hDim _ hG hGI hBg hGB u).2

/-- The actual charge potential is exactly the sum of the actual
individual smeared source potentials, using established integrability. -/
theorem actual_london_signed_potential_source_sum
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζI:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J)(u:E):
    londonChargePotential μ (londonSignedDensity ζ w x r T) u=
      ∑j∈T,w j*londonSmearPotential μ ζ (x j) (r j) u:=by
  unfold londonChargePotential londonSignedDensity londonSmearPotential
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun j _=>by
    have H:=(actual_london_smear_potential_bound μ hDim ζ hζ.measurable hζI hMass hPos hB hCap u (x j) (hr j)).1.const_mul (w j)
    convert H using 1
    funext z
    ring)]
  apply Finset.sum_congr rfl
  intro j _
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z=>by ring)

/-- Actual signed Coulomb energy is the literal one-half physical
density-potential pairing, using product integrability of all real
blob pairs established before the Fubini step. -/
theorem actual_london_signed_charge_energy_pairing
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζI:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J):
    let ρ:=londonSignedDensity ζ w x r T
    Integrable (fun p:E×E=>ρ p.1*londonCoulombKernel p.1 p.2*ρ p.2) (μ.prod μ) ∧
    Integrable (fun u=>ρ u*londonChargePotential μ ρ u) μ ∧
    londonCoulombEnergy μ ρ=(1/2:ℝ)*(∫u,ρ u*londonChargePotential μ ρ u ∂μ):=by
  let ρ:=londonSignedDensity ζ w x r T
  let F:=fun p:E×E=>ρ p.1*londonCoulombKernel p.1 p.2*ρ p.2
  let A:=fun (i j:J)(p:E×E)=>londonBlob ζ (x i) (r i) p.1*londonCoulombKernel p.1 p.2*londonBlob ζ (x j) (r j) p.2
  have hI(i j:J):Integrable (A i j) (μ.prod μ):=
    (actual_london_smear_pair_bound μ hDim ζ hζ hζI hMass hPos hB hCap (x i) (x j) (hr i) (hr j)).1
  have hEq:F=fun p=>∑i∈T,∑j∈T,w i*w j*A i j p:=by
    funext p
    unfold F ρ londonSignedDensity
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    ring
  have hF:Integrable F (μ.prod μ):=by
    rw [hEq]
    exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>(hI i j).const_mul _))
  have hR(u:E):(∫v,F (u,v) ∂μ)=ρ u*londonChargePotential μ ρ u:=by
    unfold londonChargePotential F
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun v=>by ring)
  refine ⟨hF,hF.integral_prod_left.congr (Eventually.of_forall hR),?_⟩
  unfold londonCoulombEnergy
  change 1/2*(∫p,F p ∂(μ.prod μ))=_
  rw [integral_prod F hF]
  simp_rw [hR]
  rfl

#print axioms actual_london_signed_potential_field
#print axioms actual_london_signed_potential_source_sum
#print axioms actual_london_signed_charge_energy_pairing
end
end LondonLower
