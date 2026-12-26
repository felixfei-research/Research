import ChasmanActualPhysicalComparison

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1200000

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- Chasman's full physical comparison on the unit-radius normalized
domain, relative to the classical regular degree-one Bessel solution of
the separated ball eigenproblem and ordinary H²/Rayleigh realization.
All signs, both exterior continuations, actual coordinate jet sums,
centering, positive tested mass, the signed-density comparison and
strictness are derived. In particular no pre-centered trial, energy
quotient inequality of sums, or global radial density bound is a premise.

The form-domain inputs are explicitly per actual coordinate. Their
validation requires the usual identification of the a.e. physical
coordinate jets with weak H² derivatives, ball spectral realization
and Rayleigh testing. The sphere-null and smooth-domain rigidity
conditions are the ordinary geometric inputs for Lebesgue domains. -/
theorem actual_free_plate_main_relative
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω ωΩ C:ℝ} (hC:0<C)
    (hσ:c=((d:ℝ)-1)*σ) (hσlo: -1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hω:ω=s*(s+τ)) (hAff:ω≤actualAffineBallRayleigh d τ C)
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (horig:M.ρ 0=0)
    (μ:Measure (Fin d→ℝ)) [NoAtoms μ]
    (Ω:Set (Fin d→ℝ)) (hΩ:MeasurableSet Ω) (hfin:μ Ω≠⊤) (hpos:0<μ Ω)
    {R:ℝ} (hR:0≤R) (hSupport:∀ᵐ x ∂μ.restrict Ω,actualRadius x≤R)
    (hVol:∀ y,μ Ω=μ (actualCenteredUnitBall y))
    (hSphere:∀ y,μ {x|actualRadius (x-y)=1}=0)
    (hDomainRigidity:∀ y,μ (Ω\actualCenteredUnitBall y)=0→μ (actualCenteredUnitBall y\Ω)=0→Ω=actualCenteredUnitBall y)
    (hForm:∀ (y:Fin d→ℝ) (i:Fin d),
      IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) Ω μ ∧
      IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) Ω μ ∧
      ((∫ x in Ω,actualRadialTrial M.extρ (x-y) i ∂μ)=0→
        ωΩ*(∫ x in Ω,actualPlateTrialMass M.extρ (x-y) i ∂μ)≤
          ∫ x in Ω,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i ∂μ))
    (hBallForm:∀ (y:Fin d→ℝ) (i:Fin d),
      IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) (actualCenteredUnitBall y) μ ∧
      IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) (actualCenteredUnitBall y) μ ∧
      ((∫ x in actualCenteredUnitBall y,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i ∂μ)=
        ω*(∫ x in actualCenteredUnitBall y,actualPlateTrialMass M.extρ (x-y) i ∂μ))):
    ωΩ≤ω ∧ (ωΩ=ω→∃ y,Ω=actualCenteredUnitBall y) ∧
      ∃ y:Fin d→ℝ,∀ i,(∫ x in Ω,actualRadialTrial M.extρ (x-y) i ∂μ)=0 := by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hclo:-1<c:=by
    rw [hσ]
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  have hchi:c<(d:ℝ)-1:=by
    rw [hσ]
    nlinarith [mul_lt_mul_of_pos_left hσhi hm]
  rw [actual_affine_ball_rayleigh_value hd hC] at hAff
  have ⟨hsD,_⟩:=actual_ball_parameter_budget hd hτ hs hω hAff
  letI:IsFiniteMeasure (μ.restrict Ω):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hfin⟩
  have hMass:0<((μ.restrict Ω) univ).toReal:=by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt hpos) hfin
  obtain ⟨y,hy⟩:=M.actual_ext_profile_centered hd hs hτ hsD hclo hchi hCJ hCI horig
    (μ.restrict Ω) hR hSupport hMass
  have H:=M.actual_free_plate_comparison_centered hd hs hτ hsD hclo hchi hCJ hCI hσ hω hAff hShear
    μ Ω hΩ hfin hpos y (hVol y) (hSphere y) (fun i=>(hForm y i).1)
    (fun i=>(hForm y i).2.1) (fun i=>(hBallForm y i).1)
    (fun i=>(hBallForm y i).2.1) (fun i=>(hForm y i).2.2 (hy i).2)
    (fun i=>(hBallForm y i).2.2)
  refine ⟨H.1,?_,⟨y,fun i=>(hy i).2⟩⟩
  intro hEq
  refine ⟨y,hDomainRigidity y ?_ ?_⟩
  · by_contra h
    exact (ne_of_lt (H.2 (Or.inl h))) hEq
  · by_contra h
    exact (ne_of_lt (H.2 (Or.inr h))) hEq

end ActualRegularBesselMode

/-- Transport the normalized strict conclusion by the usual dilation
of the plate eigenvalue: effective tension τR² and energy factor R⁻⁴.
The exact variational scaling itself is an external form realization. -/
theorem actual_free_plate_dilation_comparison {R a b aR bR:ℝ} (hR:0<R)
    (ha:aR=a/R^4) (hb:bR=b/R^4) (h:a≤b):
    aR≤bR ∧ (a<b→aR<bR) ∧ (aR=bR→a=b):=by
  rw [ha,hb]
  have hP:0<R^4:=pow_pos hR _
  refine ⟨div_le_div_of_nonneg_right h hP.le,fun ht=>div_lt_div_of_pos_right ht hP,?_⟩
  intro hEq
  exact (div_left_inj' hP.ne').mp hEq

#print axioms ActualRegularBesselMode.actual_free_plate_main_relative
#print axioms actual_free_plate_dilation_comparison
end
end ChasmanFreePlate
