import LondonActualGreenEnergy

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual signed smooth defect Green energy and nonnegativity under
the classical normalized Newton weak equation; the cutoff existence
is stated as a fixed ordinary C¹ test. The previously independent
physical signed density, its field and its Coulomb double integral
are literal definitions, not supplied energies. -/
theorem actual_london_signed_green_energy
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    (hMass:(∫v,ζ v ∂μ)=1)(hPos:∀v,0≤ζ v)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (w:J→ℝ)(x:J→E)(r:J→ℝ)(hr:∀j,0<r j)(T:Finset J)
    (χ:E→ℝ)(gχ:E→E)(hχ:Continuous χ)(hgc:Continuous gχ)
    (hDχ:∀x,HasFDerivAt χ (innerSL ℝ (gχ x)) x)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    (hgIn:∀x,‖x‖≤1→gχ x=0)(hgOut:∀x,2≤‖x‖→gχ x=0)
    {G:ℝ}(hG:0≤G)(hg:∀x,‖gχ x‖≤G)
    (hWeak:LondonWeakNewton μ (londonSignedDensity ζ w x r T)
      (londonShiftedCoulomb μ (londonSignedGradient grad w x r T)) (4*Real.pi)):
    let ρ:=londonSignedDensity ζ w x r T
    let F:=londonShiftedCoulomb μ (londonSignedGradient grad w x r T)
    MemLp F 2 μ ∧
      (∫u,‖F u‖^2 ∂μ)=8*Real.pi*londonCoulombEnergy μ ρ ∧
      0≤londonCoulombEnergy μ ρ:=by
  let ρ:=londonSignedDensity ζ w x r T
  let gd:=londonSignedGradient grad w x r T
  let Φ:=londonChargePotential μ ρ
  let F:=londonShiftedCoulomb μ gd
  let R:=1+∑j∈T,(‖x j‖+r j)
  have hR:0<R:=by
    unfold R
    have H:0≤∑j∈T,(‖x j‖+r j):=Finset.sum_nonneg (fun j _=>add_nonneg (norm_nonneg _) (hr j).le)
    linarith
  obtain ⟨hρI,hgdI,_,_,_,_,hρSupp,_⟩:=
    actual_london_signed_charge_bounds μ ζ grad hζ hGrad hζI hGradI hB hC hBound hGBound hSupp hGSupp w x r hr T
  obtain ⟨hΦc,hFc,hDΦ,_,_⟩:=
    actual_london_signed_potential_field μ hDim ζ grad hζ hGrad hDeriv hζI hGradI hB hC hBound hGBound hSupp hGSupp w x r hr T
  obtain ⟨hFI,_,hΦFar,hFFar⟩:=
    actual_london_signed_charge_field_L2 μ hDim ζ grad hζ hGrad hDeriv hζI hGradI hB hC hBound hGBound hSupp hGSupp w x r hr T
  let a:=2*(∫v,‖ρ v‖ ∂μ)
  let b:=2*R*(∫v,‖gd v‖ ∂μ)
  have ha:0≤a:=mul_nonneg (by norm_num) (integral_nonneg (fun _=>norm_nonneg _))
  have hb:0≤b:=mul_nonneg (by positivity) (integral_nonneg (fun _=>norm_nonneg _))
  have hpa:∀u,2*R≤‖u‖→|Φ u|≤a*‖u‖⁻¹:=by
    intro u hu
    have H:=hΦFar u hu
    change |Φ u|≤(2/‖u‖)*(∫v,‖ρ v‖ ∂μ) at H
    refine H.trans_eq ?_
    unfold a
    rw [div_eq_mul_inv]
    ring
  have hpb:∀u,2*R≤‖u‖→‖F u‖≤b*(‖u‖⁻¹)^2:=by
    intro u hu
    have H:=hFFar u hu
    change ‖F u‖≤(2*R/‖u‖^2)*(∫v,‖gd v‖ ∂μ) at H
    refine H.trans_eq ?_
    unfold b
    rw [div_eq_mul_inv,←inv_pow]
    ring
  have hE:=actual_london_green_energy_from_weak_newton μ hDim ρ Φ χ F gχ (4*Real.pi)
    hΦc hFc hχ hgc hDΦ hDχ h0 h1 hInner hOuter hgIn hgOut ha hb hG hpa hpb hg hρSupp hFI hWeak
  have hCap:∀v,ζ v≤B:=fun v=>(le_abs_self (ζ v)).trans (by simpa using hBound v)
  have hP:=(actual_london_signed_charge_energy_pairing μ hDim ζ hζ hζI hMass hPos hB hCap w x r hr T).2.2
  have hEq:(∫u,‖F u‖^2 ∂μ)=8*Real.pi*londonCoulombEnergy μ ρ:=by
    rw [hE]
    change _=8*Real.pi*londonCoulombEnergy μ (londonSignedDensity ζ w x r T)
    rw [hP]
    unfold Φ ρ
    ring
  refine ⟨hFI,hEq,?_⟩
  have H:0≤(∫u,‖F u‖^2 ∂μ):=integral_nonneg (fun _=>sq_nonneg _)
  rw [hEq] at H
  exact nonneg_of_mul_nonneg_right H (by positivity:0<8*Real.pi)

#print axioms actual_london_signed_green_energy
end
end LondonLower
