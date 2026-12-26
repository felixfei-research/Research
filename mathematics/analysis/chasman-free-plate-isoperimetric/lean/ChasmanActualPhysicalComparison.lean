import ChasmanActualExtendedJets

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1200000

def actualPlateTrialEnergy {d:ℕ} (σ τ:ℝ) (ρ A P:ℝ→ℝ)
    (x:Fin d→ℝ) (i:Fin d):ℝ:=
  (1-σ)*(∑ j,∑ k,(actualTrialHessian ρ A P x i j k)^2)+
  σ*(∑ j,actualTrialHessian ρ A P x i j j)^2+
  τ*(∑ j,(actualTrialGradient ρ A x i j)^2)

def actualPlateTrialMass {d:ℕ} (ρ:ℝ→ℝ) (x:Fin d→ℝ) (i:Fin d):ℝ:=
  (actualRadialTrial ρ x i)^2

lemma actual_plate_combined_sum {d:ℕ} (σ τ ω:ℝ) (ρ A P:ℝ→ℝ) (x:Fin d→ℝ):
    trialCombinedPhysicalDensity σ τ ω ρ A P x =
      ∑ i,(actualPlateTrialEnergy σ τ ρ A P x i-ω*actualPlateTrialMass ρ x i):=by
  unfold trialCombinedPhysicalDensity actualPlateTrialEnergy actualPlateTrialMass
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]

theorem actual_integrated_plate_combined {d:ℕ} (ν:Measure (Fin d→ℝ)) (σ τ ω:ℝ)
    (ρ A P:ℝ→ℝ) (y:Fin d→ℝ)
    (hE:∀i,Integrable (fun x=>actualPlateTrialEnergy σ τ ρ A P (x-y) i) ν)
    (hM:∀i,Integrable (fun x=>actualPlateTrialMass ρ (x-y) i) ν):
    Integrable (fun x=>trialCombinedPhysicalDensity σ τ ω ρ A P (x-y)) ν ∧
    (∫ x,trialCombinedPhysicalDensity σ τ ω ρ A P (x-y) ∂ν)=
      ∑ i,((∫ x,actualPlateTrialEnergy σ τ ρ A P (x-y) i ∂ν)-
        ω*(∫ x,actualPlateTrialMass ρ (x-y) i ∂ν)) := by
  have hF(i:Fin d):Integrable (fun x=>actualPlateTrialEnergy σ τ ρ A P (x-y) i-
      ω*actualPlateTrialMass ρ (x-y) i) ν:=(hE i).sub ((hM i).const_mul ω)
  have E: (fun x=>trialCombinedPhysicalDensity σ τ ω ρ A P (x-y))=
      (fun x=>∑ i,(actualPlateTrialEnergy σ τ ρ A P (x-y) i-
        ω*actualPlateTrialMass ρ (x-y) i)):=by
    funext x
    exact actual_plate_combined_sum σ τ ω ρ A P _
  rw [E]
  refine ⟨integrable_finset_sum _ (fun i _=>hF i),?_⟩
  rw [integral_finset_sum _ (fun i _=>hF i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (hE i) ((hM i).const_mul ω),integral_const_mul]

def actualCenteredUnitBall {d:ℕ} (y:Fin d→ℝ):Set (Fin d→ℝ):=
  {x | actualRadius (x-y)<1}

lemma actual_unit_ball_measurable {d:ℕ} (y:Fin d→ℝ):MeasurableSet (actualCenteredUnitBall y):=
  (actual_radius_continuous.comp (continuous_id.sub continuous_const)).measurable measurableSet_Iio

lemma actual_pos_radius_ae {d:ℕ} (μ:Measure (Fin d→ℝ)) [NoAtoms μ] (y:Fin d→ℝ):
    ∀ᵐ x ∂μ,0<actualRadius (x-y):=by
  have hne:∀ᵐ x ∂μ,x≠y:=by
    rw [ae_iff]
    have E:{x:Fin d→ℝ|¬x≠y}={y}:=by ext x;simp only [mem_setOf_eq,mem_singleton_iff,not_not]
    rw [E,measure_singleton]
  filter_upwards [hne] with x hx
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).trans_le (actual_radius_dominates_norm _)

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

theorem actual_physical_density_eq {σ ω:ℝ} (hc:c=((d:ℝ)-1)*σ)
    (x:Fin d→ℝ) (hr:0<actualRadius x):
    trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP x =
      M.extDensity ω (actualRadius x) := by
  rw [actual_trial_combined_density_eq σ τ ω M.extρ M.extA M.extP x hr,←hc]
  rfl

/-- The all-parameter physical Rayleigh conclusion from the literal
centered coordinate trials: the remaining premises are the ordinary
form-domain/variational realizations and ball eigenfunction equations,
not inequality of the two domain eigenvalues. -/
theorem actual_free_plate_comparison_centered
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω ωΩ:ℝ} (hσ:c=((d:ℝ)-1)*σ)
    (hω:ω=s*(s+τ)) (haff:ω≤τ*((d:ℝ)+2))
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (μ:Measure (Fin d→ℝ)) [NoAtoms μ]
    (Ω:Set (Fin d→ℝ)) (hΩ:MeasurableSet Ω) (hfin:μ Ω≠⊤) (hpos:0<μ Ω)
    (y:Fin d→ℝ) (hvol:μ Ω=μ (actualCenteredUnitBall y))
    (hSphere:μ {x|actualRadius (x-y)=1}=0)
    (hEΩ:∀ i,IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) Ω μ)
    (hMΩ:∀ i,IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) Ω μ)
    (hEb:∀ i,IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) (actualCenteredUnitBall y) μ)
    (hMb:∀ i,IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) (actualCenteredUnitBall y) μ)
    (hRay:∀ i,ωΩ*(∫ x in Ω,actualPlateTrialMass M.extρ (x-y) i ∂μ)≤
      ∫ x in Ω,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i ∂μ)
    (hEigen:∀ i,(∫ x in actualCenteredUnitBall y,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i ∂μ)=
      ω*(∫ x in actualCenteredUnitBall y,actualPlateTrialMass M.extρ (x-y) i ∂μ)):
    ωΩ≤ω ∧ ((μ (Ω\actualCenteredUnitBall y)≠0 ∨ μ (actualCenteredUnitBall y\Ω)≠0)→ωΩ<ω):=by
  let ball:=actualCenteredUnitBall y
  let F:=fun x=>trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP (x-y)
  have hb:MeasurableSet ball:=actual_unit_ball_measurable y
  have hbfin:μ ball≠⊤:=by rw [←hvol];exact hfin
  have ⟨hIΩ,hEqΩ⟩:=actual_integrated_plate_combined (μ.restrict Ω) σ τ ω M.extρ M.extA M.extP y hEΩ hMΩ
  have ⟨hIb,hEqb⟩:=actual_integrated_plate_combined (μ.restrict ball) σ τ ω M.extρ M.extA M.extP y hEb hMb
  have hOrder:=M.actual_full_radial_density_order hd hs hτ hsD hc hc' hCJ hCI hω haff hShear
  have hin:∀ᵐ x ∂μ.restrict ball,M.extDensity ω 1<F x:=by
    filter_upwards [ae_restrict_mem hb,actual_pos_radius_ae (μ.restrict ball) y] with x hx hr
    rw [show F x=M.extDensity ω (actualRadius (x-y)) from M.actual_physical_density_eq hσ _ hr]
    exact hOrder.1 _ hr hx
  have hOff:∀ᵐ x ∂μ,actualRadius (x-y)≠1:=by rw [ae_iff];simpa only [not_ne_iff] using hSphere
  have hout:∀ᵐ x ∂μ.restrict (Ω\ball),F x<M.extDensity ω 1:=by
    filter_upwards [ae_restrict_mem (hΩ.diff hb),ae_restrict_of_ae hOff] with x hx ho
    have H:1<actualRadius (x-y):=lt_of_le_of_ne (le_of_not_gt hx.2) (Ne.symm ho)
    rw [show F x=M.extDensity ω (actualRadius (x-y)) from M.actual_physical_density_eq hσ _ (by linarith)]
    exact hOrder.2 _ H
  let mass:=∑ i,∫ x in Ω,actualPlateTrialMass M.extρ (x-y) i ∂μ
  have massI:Integrable (fun x=>∑ i,actualPlateTrialMass M.extρ (x-y) i) (μ.restrict Ω):=
    integrable_finset_sum _ (fun i _=>hMΩ i)
  have hMassEq:mass=∫ x in Ω,∑ i,actualPlateTrialMass M.extρ (x-y) i ∂μ:=by
    unfold mass;rw [integral_finset_sum _ (fun i _=>hMΩ i)]
  have hMassPosAe:∀ᵐ x ∂μ.restrict Ω,0<∑ i,actualPlateTrialMass M.extρ (x-y) i:=by
    filter_upwards [actual_pos_radius_ae (μ.restrict Ω) y] with x hr
    unfold actualPlateTrialMass
    rw [actual_trial_mass_sq_sum M.extρ (x-y) hr]
    exact sq_pos_of_pos (M.actual_extendedρ_positive hd hs hτ hsD hc hc' hCJ hCI hr)
  have hMass:0<mass:=by
    rw [hMassEq]
    apply (integral_pos_iff_support_of_nonneg_ae (hMassPosAe.mono (fun _ hx=>hx.le)) massI).2
    have hmem:∀ᵐ x ∂μ.restrict Ω,x∈Function.support (fun x=>∑ i,actualPlateTrialMass M.extρ (x-y) i):=
      hMassPosAe.mono (fun _ hx=>hx.ne')
    have E:(μ.restrict Ω) (Function.support (fun x=>∑ i,actualPlateTrialMass M.extρ (x-y) i))=(μ.restrict Ω) univ:=
      measure_congr (hmem.mono fun _ hx=>propext (Iff.intro (fun _=>trivial) (fun _=>hx)))
    rw [E,Measure.restrict_apply_univ]
    exact hpos
  have hR: (ωΩ-ω)*mass≤∫ x in Ω,F x ∂μ:=by
    change _≤∫ x in Ω,trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP (x-y) ∂μ
    rw [hEqΩ]
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [hRay i]
  have hB:(∫ x in ball,F x ∂μ)=0:=by
    change (∫ x in ball,trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP (x-y) ∂μ)=0
    rw [hEqb]
    apply Finset.sum_eq_zero
    intro i _
    change (∫ x in ball,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i ∂μ)-ω*(∫ x in ball,actualPlateTrialMass M.extρ (x-y) i ∂μ)=0
    exact sub_eq_zero.mpr (hEigen i)
  exact rayleigh_output_of_density μ hΩ hb hfin hbfin hvol hIΩ hIb hin hout hR hMass hB

end ActualRegularBesselMode
#print axioms actual_integrated_plate_combined
#print axioms ActualRegularBesselMode.actual_physical_density_eq
#print axioms ActualRegularBesselMode.actual_free_plate_comparison_centered
end
end ChasmanFreePlate
