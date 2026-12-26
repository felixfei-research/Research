import LondonActualRadialKinetic
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonHydrogenShiftedForm (u:E→ℝ):ℝ:=
  ((∫x:E,‖fderiv ℝ u x‖^2 ∂μ)+(∫x:E,(1-2*‖x‖⁻¹)*(u x)^2 ∂μ))/2

lemma london_hydrogen_profile_derivative (k d:ℝ→ℝ)
    (hD:∀r,HasDerivAt k (d r) r)(r:ℝ):
    HasDerivAt (fun t:ℝ=>Real.exp (-t)*k t) (Real.exp (-r)*(d r-k r)) r:=by
  have hE:HasDerivAt (fun t:ℝ=>Real.exp (-t)) (-Real.exp (-r)) r:=by
    convert (Real.hasDerivAt_exp (-r)).comp r ((hasDerivAt_id r).neg) using 1 <;> simp
  convert hE.mul (hD r) using 1
  ring

lemma london_radial_kinetic_actual_identity (hDim:Module.finrank ℝ E=3)
    (k d:ℝ→ℝ)(hk:Continuous k)(hd:Continuous d)(hD:∀r,HasDerivAt k (d r) r)
    {a:ℝ}(ha:0<a)(hk0:∀r≥a,k r=0)(hd0:∀r≥a,d r=0):
    let u:=fun x:E=>Real.exp (-‖x‖)*k ‖x‖
    Integrable (fun x:E=>‖fderiv ℝ u x‖^2) μ ∧
    Integrable (fun x:E=>(1-2*‖x‖⁻¹)*u x^2) μ ∧
    Integrable (fun x:E=>Real.exp (-2*‖x‖)*d ‖x‖ ^2) μ ∧
    londonHydrogenShiftedForm μ u=(∫x:E,Real.exp (-2*‖x‖)*d ‖x‖ ^2 ∂μ)/2:=by
  intro u
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let A:=fun r:ℝ=>Real.exp (-2*r)*(d r-k r)^2
  let B:=fun r:ℝ=>(1-2*r⁻¹)*Real.exp (-2*r)*k r^2
  let C:=fun r:ℝ=>Real.exp (-2*r)*d r^2
  obtain ⟨hAI,hBI,hCI,hEq⟩:=london_radial_hydrogen_cutoff_identity k d hk hd hD ha hk0 hd0
  have hBscale:(fun r:ℝ=>r^2*B r)=(fun r:ℝ=>(r^2-2*r)*Real.exp (-2*r)*k r^2):=by
    funext r
    by_cases hr:r=0
    · simp [B,hr]
    · unfold B
      field_simp [hr]
      <;> ring
  have hAi:Integrable (fun x:E=>A ‖x‖) μ:=by
    rw [integrable_fun_norm_addHaar μ (f:=A),hDim]
    simpa [smul_eq_mul,A,mul_assoc] using hAI
  have hBi:Integrable (fun x:E=>B ‖x‖) μ:=by
    rw [integrable_fun_norm_addHaar μ (f:=B),hDim]
    simpa only [Nat.reduceSub,smul_eq_mul,hBscale] using hBI
  have hCi:Integrable (fun x:E=>C ‖x‖) μ:=by
    rw [integrable_fun_norm_addHaar μ (f:=C),hDim]
    simpa [smul_eq_mul,C,mul_assoc] using hCI
  have hAE:∀ᵐx:E ∂μ,x≠0:=by
    rw [ae_iff]
    simpa using (measure_singleton (μ:=μ) (0:E))
  have hK: (fun x:E=>‖fderiv ℝ u x‖^2)=ᶠ[ae μ](fun x:E=>A ‖x‖):=by
    filter_upwards [hAE] with x hx
    change ‖fderiv ℝ (fun y:E=>Real.exp (-‖y‖)*k ‖y‖) x‖^2=A ‖x‖
    rw [london_radial_deriv_norm_sq (fun t:ℝ=>Real.exp (-t)*k t) _ x hx (london_hydrogen_profile_derivative k d hD ‖x‖)]
    unfold A
    rw [mul_pow,pow_two,←Real.exp_add]
    congr 2
    ring
  have hV:(fun x:E=>(1-2*‖x‖⁻¹)*u x^2)=(fun x:E=>B ‖x‖):=by
    funext x
    unfold u B
    rw [mul_pow,pow_two (Real.exp (-‖x‖)),←Real.exp_add]
    rw [show -‖x‖+ -‖x‖= -2*‖x‖ by ring]
    ring
  refine ⟨hAi.congr hK.symm,?_,hCi,?_⟩
  · rw [hV]; exact hBi
  · unfold londonHydrogenShiftedForm
    rw [integral_congr_ae hK,hV]
    change ((∫x:E,A ‖x‖ ∂μ)+(∫x:E,B ‖x‖ ∂μ))/2=(∫x:E,C ‖x‖ ∂μ)/2
    rw [integral_fun_norm_addHaar μ A,integral_fun_norm_addHaar μ B,integral_fun_norm_addHaar μ C,hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,hBscale]
    have hEq2: (∫r in Ioi (0:ℝ),r^2*A r)+(∫r in Ioi (0:ℝ),(r^2-2*r)*Real.exp (-2*r)*k r^2)=∫r in Ioi (0:ℝ),r^2*C r:=by
      simpa [A,C,mul_assoc] using hEq
    rw [←mul_add,←mul_add,hEq2]

/-- True kinetic and shifted nuclear energy of the normalized,
physically cut off hydrogen orbital. No assumed eigenfunction or
ground-state transform is used. -/
theorem actual_london_hydrogen_cutoff_kinetic_form (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'dout:∀t≥(1/10:ℝ),χ' t=0)
    {s:ℝ}(hs:0<s):
    let u:=londonGroundCutOrbital μ χ s
    let D:=fun x:E=>(londonHydrogenOrbital μ x)^2*(χ' (‖x‖/s)/s)^2
    Integrable (fun x:E=>‖fderiv ℝ u x‖^2) μ ∧
    Integrable (fun x:E=>(1-2*‖x‖⁻¹)*u x^2) μ ∧
    Integrable D μ ∧
    londonHydrogenShiftedForm μ u=(∫x:E,D x ∂μ)/(2*londonGroundCutMass μ χ s):=by
  intro u D
  have hMass:=actual_london_hydrogen_mass_pos μ hDim
  have hβ:0<londonGroundCutMass μ χ s:=(actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs).1.1
  let c:=Real.sqrt (londonHydrogenMass μ)*Real.sqrt (londonGroundCutMass μ χ s)
  let k:=fun r:ℝ=>χ (r/s)/c
  let d:=fun r:ℝ=>(χ' (r/s)/s)/c
  have hc:0<c:=mul_pos (Real.sqrt_pos.2 hMass) (Real.sqrt_pos.2 hβ)
  have hDk:∀r,HasDerivAt k (d r) r:=by
    intro r
    convert ((hD (r/s)).comp r ((hasDerivAt_id r).div_const s)).div_const c using 1
    dsimp [d]; ring
  have hcut(r:ℝ)(hr:s≤r):1/10≤r/s:=by
    apply (le_div_iff₀ hs).2
    linarith
  obtain ⟨hK,hV,hCi,hForm⟩:=london_radial_kinetic_actual_identity μ hDim k d
      (by unfold k; fun_prop) (by unfold d; fun_prop) hDk hs
      (by intro r hr; simp [k,hχout _ (hcut r hr)])
      (by intro r hr; simp [d,hχ'dout _ (hcut r hr)])
  have hu:u=(fun x:E=>Real.exp (-‖x‖)*k ‖x‖):=by
    funext x
    unfold u k c londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw
    field_simp
  have hDpoint:(fun x:E=>Real.exp (-2*‖x‖)*(d ‖x‖)^2)=(fun x:E=>D x*(londonGroundCutMass μ χ s)⁻¹):=by
    funext x
    unfold d D c londonHydrogenOrbital londonHydrogenRaw
    rw [div_pow,mul_pow,Real.sq_sqrt hMass.le,Real.sq_sqrt hβ.le,div_pow,
      div_pow,Real.sq_sqrt hMass.le,pow_two (Real.exp (-‖x‖)),←Real.exp_add]
    rw [show -‖x‖+ -‖x‖= -2*‖x‖ by ring]
    field_simp [hMass.ne',hβ.ne']
  have hDi:Integrable D μ:=by
    have hI:=hCi.mul_const (londonGroundCutMass μ χ s)
    change Integrable (fun x:E=>(fun x:E=>Real.exp (-2*‖x‖)*(d ‖x‖)^2) x*londonGroundCutMass μ χ s) μ at hI
    rw [hDpoint] at hI
    convert hI using 1
    funext x
    dsimp
    rw [mul_assoc,inv_mul_cancel₀ hβ.ne',mul_one]
  refine ⟨by rw [hu]; exact hK,by rw [hu]; exact hV,hDi,?_⟩
  rw [hu,hForm,hDpoint,integral_mul_const]
  ring

#print axioms actual_london_hydrogen_cutoff_kinetic_form
end
end LondonLower
