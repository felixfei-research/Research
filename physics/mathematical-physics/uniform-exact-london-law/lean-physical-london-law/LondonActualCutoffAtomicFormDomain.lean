import LondonActualSmoothPairFormDomain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

/-- Genuine cutoff hydrogen orbital is differentiable away from its
nuclear cusp. Its actual Cartesian slopes are square-integrable,
and the absolute nuclear contribution is integrable; the cusp has
measure zero. This discharges the site energy input for R23. -/
theorem actual_london_cutoff_atomic_form_domain (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0){s:ℝ}(hs:0<s):
    let φ:=londonGroundCutOrbital μ χ s
    MemLp φ 2 μ ∧ (∀x:E,x≠0→DifferentiableAt ℝ φ x) ∧
    (∀j:I,MemLp (fun x:E=>londonAtomicSlope φ x (b j)) 2 μ) ∧
    Integrable (fun x:E=>|1-2*‖x‖⁻¹| *(φ x)^2) μ ∧
    Integrable (londonAtomicFormDensity b φ) μ:=by
  intro φ
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have hCut:=actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs
  have hφC:Continuous φ:=by unfold φ londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw; fun_prop
  have hφLp:MemLp φ 2 μ:=(memLp_two_iff_integrable_sq hφC.aestronglyMeasurable).2 hCut.2.1.1
  let c:=Real.sqrt (londonHydrogenMass μ)*Real.sqrt (londonGroundCutMass μ χ s)
  let k:=fun r:ℝ=>χ (r/s)/c
  let d:=fun r:ℝ=>(χ' (r/s)/s)/c
  have hkd:∀r,HasDerivAt k (d r) r:=by
    intro r
    convert ((hD (r/s)).comp r ((hasDerivAt_id r).div_const s)).div_const c using 1
    dsimp [d]
    ring
  have hφEq:φ=fun x:E=>Real.exp (-‖x‖)*k ‖x‖:=by
    funext x
    unfold φ k c londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw
    field_simp
  let q:=fun x:E=>Real.exp (-‖x‖)*(d ‖x‖-k ‖x‖)*‖x‖⁻¹
  have hFD:∀x:E,x≠0→HasFDerivAt φ (q x • innerSL ℝ x) x:=by
    intro x hx
    rw [hφEq]
    have H:=(london_hydrogen_profile_derivative k d hkd ‖x‖).comp_hasFDerivAt x (london_norm_hasFDerivAt x hx)
    convert H using 1
    unfold q
    rw [smul_smul]
  have hDiff:∀x:E,x≠0→DifferentiableAt ℝ φ x:=fun x hx=>(hFD x hx).differentiableAt
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff]; simpa using (measure_singleton (μ:=μ) (0:E))
  have H:=actual_london_hydrogen_cutoff_kinetic_form μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs
  have hPhys:=actual_london_cutoff_atomic_basis_form μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs
  have hMeas:∀j:I,AEStronglyMeasurable (fun x:E=>londonAtomicSlope φ x (b j)) μ:=by
    intro j
    have hkC:Continuous k:=by unfold k; fun_prop
    have hdC:Continuous d:=by unfold d; fun_prop
    have heC:Continuous (fun x:E=>Real.exp (-‖x‖)):=by fun_prop
    have hQ:Measurable q:= (heC.measurable.mul ((hdC.comp continuous_norm).measurable.sub (hkC.comp continuous_norm).measurable)).mul measurable_norm.inv
    have he:(fun x:E=>londonAtomicSlope φ x (b j))=ᶠ[ae μ]fun x:E=>q x*⟪x,b j⟫_ℝ:=by
      filter_upwards [hAE] with x hx
      unfold londonAtomicSlope
      have hL:=actual_london_affine_deriv x (b j) 0
      have hd:HasFDerivAt φ (q x • innerSL ℝ x) (x+(0:ℝ)•b j):=by simpa using hFD x hx
      have hd' :=(hd.comp_hasDerivAt 0 hL).deriv
      simpa [Function.comp_def,innerSL_apply] using hd'
    exact (hQ.mul (show Continuous (fun x:E=>⟪x,b j⟫_ℝ) by fun_prop).measurable).aestronglyMeasurable.congr he.symm
  have hSl:∀j:I,MemLp (fun x:E=>londonAtomicSlope φ x (b j)) 2 μ:=by
    classical
    intro j
    apply (memLp_two_iff_integrable_sq (hMeas j)).2
    apply H.1.mono' ((hMeas j).pow 2)
    filter_upwards [hAE] with x hx
    change ‖londonAtomicSlope φ x (b j)^2‖≤‖fderiv ℝ φ x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [←london_atomic_slope_parseval b φ x (hDiff x hx)]
    exact Finset.single_le_sum (fun i _=>sq_nonneg (londonAtomicSlope φ x (b i))) (Finset.mem_univ j)
  have hPot:Integrable (fun x:E=>|1-2*‖x‖⁻¹| *(φ x)^2) μ:=by
    have hI:=H.2.1.abs
    convert hI using 1
    funext x
    rw [abs_mul,abs_of_nonneg (sq_nonneg (φ x))]
  exact ⟨hφLp,hDiff,hSl,hPot,hPhys.1⟩

#print axioms actual_london_cutoff_atomic_form_domain
end
end LondonLower
