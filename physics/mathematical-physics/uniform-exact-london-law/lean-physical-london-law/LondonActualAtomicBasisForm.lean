import LondonActualSiteSlopeFactor
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

/-- Finite orthonormal-basis representation of the actual dual
norm, using the explicit finite Riesz vector. -/
lemma london_dual_norm_parseval (b:OrthonormalBasis I ℝ E)(L:E→L[ℝ]ℝ):
    (∑j:I,(L (b j))^2)=‖L‖^2:=by
  let w:=∑j:I,L (b j) • b j
  have hL:L=innerSL ℝ w:=by
    ext x
    have H:=b.sum_repr' x
    have H2:=congrArg L H
    simp only [_root_.map_sum,map_smul,smul_eq_mul] at H2
    rw [innerSL_apply]
    unfold w
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    rw [←H2]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hB:∀j:I,L (b j)=⟪w,b j⟫_ℝ:=by intro j; rw [hL,innerSL_apply]
  simp_rw [hB]
  calc
    _=∑j:I,⟪w,b j⟫_ℝ*⟪b j,w⟫_ℝ:=by
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm w (b j),pow_two]
    _=⟪w,w⟫_ℝ:=b.sum_inner_mul_inner w w
    _= ‖L‖^2:=by rw [real_inner_self_eq_norm_sq,hL,innerSL_apply_norm]

lemma london_atomic_slope_parseval (b:OrthonormalBasis I ℝ E)(φ:E→ℝ)(x:E)
    (hφ:DifferentiableAt ℝ φ x):
    (∑j:I,(londonAtomicSlope φ x (b j))^2)=‖fderiv ℝ φ x‖^2:=by
  have H:∀j:I,londonAtomicSlope φ x (b j)=fderiv ℝ φ x (b j):=by
    intro j
    have hline:HasDerivAt (fun t:ℝ=>x+t•b j) (b j) 0:=actual_london_affine_deriv x (b j) 0
    have hD:HasFDerivAt φ (fderiv ℝ φ x) (x+(0:ℝ)•b j):=by simpa using hφ.hasFDerivAt
    exact (hD.comp_hasDerivAt 0 hline).deriv
  simp_rw [H]
  exact london_dual_norm_parseval b (fderiv ℝ φ x)

def londonAtomicFormDensity (b:I→E)(φ:E→ℝ)(x:E):ℝ:=
    (1/2:ℝ)*((∑j:I,(londonAtomicSlope φ x (b j))^2)+(1-2*‖x‖⁻¹)*φ x^2)

def londonAtomicForm (b:I→E)(φ:E→ℝ):ℝ:=∫x:E,londonAtomicFormDensity b φ x ∂μ

/-- The actual orthonormal Cartesian site form equals the R20 true
hydrogen cutoff shifted form, including integrability and deletion
of the actual cusp at the measure-zero origin. -/
theorem actual_london_cutoff_atomic_basis_form (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0){s:ℝ}(hs:0<s):
    let φ:=londonGroundCutOrbital μ χ s
    Integrable (londonAtomicFormDensity b φ) μ ∧
    londonAtomicForm μ b φ=londonHydrogenShiftedForm μ φ:=by
  intro φ
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have H:=actual_london_hydrogen_cutoff_kinetic_form μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs
  have hDiff:∀x:E,x≠0→DifferentiableAt ℝ φ x:=by
    intro x hx
    have hn: DifferentiableAt ℝ (fun y:E=>‖y‖) x:=(london_norm_hasFDerivAt x hx).differentiableAt
    have hχd: Differentiable ℝ χ:=fun t=>(hD t).differentiableAt
    unfold φ londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw
    fun_prop
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff]; simpa using (measure_singleton (μ:=μ) (0:E))
  have hEq:londonAtomicFormDensity b φ=ᶠ[ae μ]fun x:E=>(1/2:ℝ)*(‖fderiv ℝ φ x‖^2+(1-2*‖x‖⁻¹)*(φ x)^2):=by
    filter_upwards [hAE] with x hx
    unfold londonAtomicFormDensity
    rw [london_atomic_slope_parseval b φ x (hDiff x hx)]
  have hI:Integrable (fun x:E=>(1/2:ℝ)*(‖fderiv ℝ φ x‖^2+(1-2*‖x‖⁻¹)*(φ x)^2)) μ:=(H.1.add H.2.1).const_mul _
  refine ⟨hI.congr hEq.symm,?_⟩
  unfold londonAtomicForm londonHydrogenShiftedForm
  rw [integral_congr_ae hEq,integral_const_mul,integral_add H.1 H.2.1]
  ring

#print axioms london_dual_norm_parseval
#print axioms actual_london_cutoff_atomic_basis_form
end
end LondonLower
