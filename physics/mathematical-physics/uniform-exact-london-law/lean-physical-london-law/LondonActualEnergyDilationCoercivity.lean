import LondonActualEnergyKineticPotential
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

/-- Physical dilation f(p/2) of a true compact odd pair orbital. -/
def londonCoreDilation (f:LondonOddSmoothCore μ hDim b):LondonOddSmoothCore μ hDim b:=by
  let ψ:=london_core_to_compact_pair f
  refine ⟨fun p=>(f.val ((2:ℝ)⁻¹ • p)),?_,?_,?_,2*ψ.radius,by have:=ψ.radius_nonneg;positivity,?_,?_⟩
  · exact (london_core_smooth f).comp (contDiff_const.smul contDiff_id)
  · intro x z
    change f.val ((2:ℝ)⁻¹•(-x,z))= -f.val ((2:ℝ)⁻¹•(x,z))
    change f.val ((2:ℝ)⁻¹•(-x),(2:ℝ)⁻¹•z)= -f.val ((2:ℝ)⁻¹•x,(2:ℝ)⁻¹•z)
    rw [smul_neg];exact ψ.oddLeft _ _
  · intro x z
    change f.val ((2:ℝ)⁻¹•x,(2:ℝ)⁻¹•(-z))= -f.val ((2:ℝ)⁻¹•x,(2:ℝ)⁻¹•z)
    rw [smul_neg];exact ψ.oddRight _ _
  · intro x z h
    apply ψ.suppL
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤(2:ℝ)⁻¹)]
    linarith only [h]
  · intro x z h
    apply ψ.suppR
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤(2:ℝ)⁻¹)]
    linarith only [h]

lemma london_core_dilation_apply (f:LondonOddSmoothCore μ hDim b)(p:E×E):
    (londonCoreDilation f).val p=f.val ((2:ℝ)⁻¹•p):=rfl

lemma london_core_dilation_fderiv (f:LondonOddSmoothCore μ hDim b)(p q:E×E):
    fderiv ℝ (londonCoreDilation f).val p q=(2:ℝ)⁻¹*fderiv ℝ f.val ((2:ℝ)⁻¹•p) q:=by
  have hf:HasFDerivAt f.val (fderiv ℝ f.val ((2:ℝ)⁻¹•p)) ((2:ℝ)⁻¹•p):=((london_core_smooth f).differentiable (by norm_num) _).hasFDerivAt
  have hD:HasFDerivAt (fun z:E×E=>(2:ℝ)⁻¹•z) ((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E×E)) p:=((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E×E)).hasFDerivAt
  have H:HasFDerivAt (londonCoreDilation f).val ((fderiv ℝ f.val ((2:ℝ)⁻¹•p)).comp ((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E×E))) p:=hf.comp p hD
  rw [H.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

/-- Exact physical six-dimensional dilation ledger, including the
true inverse-distance potential and both actual gradient terms. -/
theorem actual_london_core_dilation_ledger (f:LondonOddSmoothCore μ hDim b):
    londonCoreMass (londonCoreDilation f)=64*londonCoreMass f ∧
    londonCoreKinetic (londonCoreDilation f)=16*londonCoreKinetic f ∧
    londonCorePotential (londonCoreDilation f)=32*londonCorePotential f:=by
  have h6:Module.finrank ℝ (E×E)=6:=by rw [Module.finrank_prod,hDim]
  have hM:=Measure.integral_comp_inv_smul_of_nonneg (μ.prod μ) (fun p:E×E=>(f.val p)^2) (show 0≤(2:ℝ) by norm_num)
  have hT:=Measure.integral_comp_inv_smul_of_nonneg (μ.prod μ) (londonCoreKineticDensity f) (show 0≤(2:ℝ) by norm_num)
  have hV:=Measure.integral_comp_inv_smul_of_nonneg (μ.prod μ) (londonCorePotentialDensity f) (show 0≤(2:ℝ) by norm_num)
  rw [h6,smul_eq_mul] at hM hT hV
  norm_num at hM hT hV
  simp only [one_div] at hM hT hV
  have hTd:∀p:E×E,londonCoreKineticDensity (londonCoreDilation f) p=(1/4:ℝ)*londonCoreKineticDensity f ((2:ℝ)⁻¹•p):=by
    intro p
    unfold londonCoreKineticDensity
    simp_rw [london_core_dilation_fderiv,mul_pow,←Finset.mul_sum]
    norm_num;ring
  have hVd:∀p:E×E,londonCorePotentialDensity (londonCoreDilation f) p=(1/2:ℝ)*londonCorePotentialDensity f ((2:ℝ)⁻¹•p):=by
    intro p
    unfold londonCorePotentialDensity
    rw [london_core_dilation_apply,Prod.smul_fst,Prod.smul_snd,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤(2:ℝ)⁻¹ by positivity)]
    have hInv:∀r:ℝ,((2:ℝ)⁻¹*r)⁻¹=2*r⁻¹:=by
      intro r;by_cases hr:r=0
      · simp [hr]
      · field_simp [hr]
    rw [hInv,hInv]
    ring
  refine ⟨?_,?_,?_⟩
  · unfold londonCoreMass
    simp_rw [london_core_dilation_apply]
    exact hM
  · unfold londonCoreKinetic
    simp_rw [hTd]
    rw [integral_const_mul,hT];ring
  · unfold londonCorePotential
    simp_rw [hVd]
    rw [integral_const_mul,hV];ring

/-- Actual energy form equivalence with full physical H1 norm,
obtained from sharp-value odd gap by one exact physical dilation.
This proves coercivity of every actual gradient as well as mass. -/
theorem actual_london_odd_core_h1_energy_equivalence (f:LondonOddSmoothCore μ hDim b):
    (1/4:ℝ)*londonCoreKinetic f+(1/2:ℝ)*londonCoreMass f≤londonCoreBilinear f f ∧
      londonCoreBilinear f f≤(1/2:ℝ)*londonCoreKinetic f+londonCoreMass f:=by
  obtain ⟨hM,hT,hV⟩:=actual_london_core_dilation_ledger f
  have hQ:= (actual_london_core_kinetic_potential_identity f).1
  have hQs:=(actual_london_core_kinetic_potential_identity (londonCoreDilation f)).1
  have hG:=london_core_bilinear_coercive (londonCoreDilation f)
  change (3/4:ℝ)*londonCoreMass (londonCoreDilation f)≤londonCoreBilinear (londonCoreDilation f) (londonCoreDilation f) at hG
  rw [hQs,hM,hT,hV] at hG
  exact ⟨by linarith only [hG,hQ],by linarith only [hQ,(actual_london_core_kinetic_potential_identity f).2.2.2]⟩

#print axioms actual_london_core_dilation_ledger
#print axioms actual_london_odd_core_h1_energy_equivalence
end
end LondonLower
