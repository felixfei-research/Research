import LondonActualPhysicalCorrelatedCrossMain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_norm_hasFDerivAt (x:E)(hx:x≠0):
    HasFDerivAt (fun y:E=>‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x:=by
  have hd:HasFDerivAt (fun y:E=>‖y‖^2) ((2:ℝ) • innerSL ℝ x) x:=by
    convert (hasFDerivAt_id x).norm_sq using 1
    all_goals simp [two_smul]
  have H:=hd.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  convert H using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · rw [Real.sqrt_sq (norm_nonneg x),smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hx]

lemma london_radial_deriv_norm_sq (f:ℝ→ℝ)(r':ℝ)(x:E)(hx:x≠0)
    (hf:HasDerivAt f r' ‖x‖):
    ‖fderiv ℝ (fun y:E=>f ‖y‖) x‖^2=r'^2:=by
  have H:=hf.comp_hasFDerivAt x (london_norm_hasFDerivAt x hx)
  change ‖fderiv ℝ (f ∘ norm) x‖^2=r'^2
  rw [H.fderiv,norm_smul,norm_smul,innerSL_apply_norm,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),mul_one,Real.norm_eq_abs,sq_abs]

lemma london_radial_compact_integrable {a:ℝ}(ha:0<a)(f:ℝ→ℝ)
    (hf:Continuous f)(h0:∀t≥a,f t=0):
    IntegrableOn f (Ioi 0) ∧ (∫t in Ioi (0:ℝ),f t)=∫t in (0:ℝ)..a,f t:=by
  have hI:IntegrableOn f (Ioc 0 a):=hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he:EqOn f ((Ioc 0 a).indicator f) (Ioi 0):=by
    intro t ht
    by_cases hta:t≤a
    · rw [indicator_of_mem (show t∈Ioc 0 a from ⟨ht,hta⟩)]
    · rw [indicator_of_notMem (show t∉Ioc 0 a from fun h=>hta h.2),h0 t (le_of_lt (lt_of_not_ge hta))]
  refine ⟨?_,?_⟩
  · rw [integrableOn_congr_fun he measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioc).2 hI).integrableOn
  · rw [setIntegral_congr_fun measurableSet_Ioi he,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (show Ioc 0 a⊆Ioi (0:ℝ) from fun _ h=>h.1),
      intervalIntegral.integral_of_le ha.le]

/-- Radial ground-state transform: the exact hydrogen shifted
kinetic+Coulomb energy identity. All integrals are over actual radius
with the physical 3D Jacobian, not an abstract quadratic form. -/
lemma london_radial_hydrogen_cutoff_identity (k d:ℝ→ℝ)(hk:Continuous k)(hd:Continuous d)
    (hD:∀r,HasDerivAt k (d r) r){a:ℝ}(ha:0<a)
    (hk0:∀r≥a,k r=0)(hd0:∀r≥a,d r=0):
    let A:=fun r:ℝ=>r^2*Real.exp (-2*r)*(d r-k r)^2
    let B:=fun r:ℝ=>(r^2-2*r)*Real.exp (-2*r)*(k r)^2
    let C:=fun r:ℝ=>r^2*Real.exp (-2*r)*(d r)^2
    IntegrableOn A (Ioi 0) ∧ IntegrableOn B (Ioi 0) ∧ IntegrableOn C (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),A r)+(∫r in Ioi (0:ℝ),B r)=∫r in Ioi (0:ℝ),C r:=by
  intro A B C
  have hA:Continuous A:=by unfold A; fun_prop
  have hB:Continuous B:=by unfold B; fun_prop
  have hC:Continuous C:=by unfold C; fun_prop
  obtain ⟨hAI,hAIe⟩:=london_radial_compact_integrable ha A hA (by intro r hr; simp [A,hk0 r hr,hd0 r hr])
  obtain ⟨hBI,hBIe⟩:=london_radial_compact_integrable ha B hB (by intro r hr; simp [B,hk0 r hr])
  obtain ⟨hCI,hCIe⟩:=london_radial_compact_integrable ha C hC (by intro r hr; simp [C,hd0 r hr])
  let P:=fun r:ℝ=>r^2*Real.exp (-2*r)*(k r)^2
  let p:=fun r:ℝ=>C r-A r-B r
  have hP:∀r,HasDerivAt P (p r) r:=by
    intro r
    have hExp:HasDerivAt (fun t:ℝ=>Real.exp (-2*t)) (-2*Real.exp (-2*r)) r:=by
      convert (Real.hasDerivAt_exp (-2*r)).comp r ((hasDerivAt_id r).const_mul (-2)) using 1 <;> simp [Function.comp_def] <;> ring
    convert (((hasDerivAt_id r).pow 2).mul hExp).mul ((hD r).pow 2) using 1
    dsimp [p,A,B,C,Pi.mul_apply,Pi.pow_apply]; ring
  have hInt: (∫r in (0:ℝ)..a,p r)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>hP r) ((hC.sub hA |>.sub hB).intervalIntegrable _ _)]
    simp [P,hk0 a le_rfl]
  have hCIint:=hC.intervalIntegrable (μ:=volume) 0 a
  have hAIint:=hA.intervalIntegrable (μ:=volume) 0 a
  have hBIint:=hB.intervalIntegrable (μ:=volume) 0 a
  have he: (∫r in (0:ℝ)..a,C r)-(∫r in (0:ℝ)..a,A r)-(∫r in (0:ℝ)..a,B r)=0:=by
    simpa only [p,intervalIntegral.integral_sub (hCIint.sub hAIint) hBIint,intervalIntegral.integral_sub hCIint hAIint] using hInt
  refine ⟨hAI,hBI,hCI,?_⟩
  rw [hAIe,hBIe,hCIe]
  linarith

#print axioms london_radial_deriv_norm_sq
#print axioms london_radial_hydrogen_cutoff_identity
end
end LondonLower
