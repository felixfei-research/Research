import LondonActualGlobalWeakLower
import LondonActualCanonicalUniformUpper
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

lemma london_complex_memLp_of_re_im {X:Type*}[MeasurableSpace X](ν:Measure X)(f:X→ℂ)
    (hR:MemLp (fun x=>(f x).re) 2 ν)(hM:MemLp (fun x=>(f x).im) 2 ν):MemLp f 2 ν:=by
  have H1:MemLp (fun x=>(f x).re: X→ℂ) 2 ν:=Complex.ofRealCLM.comp_memLp' hR
  have H2:MemLp (fun x=>(f x).im: X→ℂ) 2 ν:=Complex.ofRealCLM.comp_memLp' hM
  convert H1.add (H2.mul_const Complex.I) using 1
  funext x;exact (Complex.re_add_im (f x)).symm

lemma london_weak_directional_derivative_ae {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X]
    (ν:Measure X)(v:X)(f D D':X→ℝ)(h:londonWeakDirectional ν v f D)(he:D=ᶠ[ae ν] D'):
    londonWeakDirectional ν v f D':=by
  intro φ hφ hφS
  rw [←integral_congr_ae (he.mono (fun x hx=>congrArg (fun t:ℝ=>t*φ x) hx))]
  exact h φ hφ hφS

lemma london_literal_physical_potential_eq (y q:S→E):
    londonLiteralCoulombPotential y q=londonPhysicalCoulombPotential y q:=by
  unfold londonLiteralCoulombPotential londonPhysicalCoulombPotential
  rw [london_offdiag_sum_full,london_offdiag_sum_full]
  have H1(i j:S): (if i=j then 0 else ‖q i-q j‖⁻¹)=londonCoulombKernel (q i) (q j):=by
    by_cases h:i=j
    · subst j;simp [londonCoulombKernel]
    · simp [h,londonCoulombKernel]
  have H2(i j:S): (if i=j then 0 else ‖y i-y j‖⁻¹)=londonCoulombKernel (y i) (y j):=by
    by_cases h:i=j
    · subst j;simp [londonCoulombKernel]
    · simp [h,londonCoulombKernel]
  simp_rw [H1,H2]
  have HA:(∑i:S,∑j:S,londonCoulombKernel (y i) (q j))=∑i:S,∑j:S,‖q i-y j‖⁻¹:=by
    simp_rw [london_literal_coulomb_swap (y _),londonCoulombKernel]
    exact Finset.sum_comm
  rw [HA];ring

/-- The actual trial's full weak H¹ representative has precisely the
physical kinetic slopes already used in the prior upper-energy
calculation, up to null sets. This extends that certificate without
assuming classical differentiability of all weak representatives. -/
theorem actual_london_fermion_trial_closed_data
    (b:I→E)(y:S→E)(r:S→ℝ)(P:(S→E)→ℝ)(hBL:londonBoundedLip P)
    (hSupp:∀x i,r i≤‖x i‖→P x=0)
    (hF:MemLp P 2 (Measure.pi (fun _:S=>μ)))
    (hD:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,∀j:I,DifferentiableAt ℝ
      (fun t:ℝ=>P (londonSiteLine x i (b j) t)) 0)
    (hL:∀i:S,∀j:I,MemLp (fun x:S→E=>londonSiteSlope P x i (b j)) 2 (Measure.pi (fun _:S=>μ)))
    (ζ:(S→Fin 2)→ℂ):
    ∃U:LondonPhysicalWeakSpinData (S:=S) μ b,
      U.wave=londonFermionTrial y P ζ ∧
      londonWeakFermionic μ U.wave ∧
      londonWeakSpinfulEnergy μ b y U=londonFermionPhysicalForm μ b y P ζ:=by
  let ν:=londonManyMeasure μ S
  let f:=londonFermionTrial y P ζ
  let d:=fun σ i j q=>londonFermionSlope y P ζ q σ i (b j)
  have hH(σ:S→Fin 2):=actual_london_fermion_complex_weak_H1 μ b y r P hBL hSupp hF hD hL ζ σ
  have hfM(σ:S→Fin 2):MemLp (fun q=>f q σ) 2 ν:=
    london_complex_memLp_of_re_im ν _ (hH σ).1.1 (hH σ).2.1.1
  have hDM(σ:S→Fin 2)(i:S)(j:I):MemLp (d σ i j) 2 ν:=
    london_complex_memLp_of_re_im ν _ ((hH σ).1.2 i j |>.1.ae_eq ((hH σ).2.2.1 i j))
      (((hH σ).2.1.2 i j).1.ae_eq ((hH σ).2.2.2 i j))
  let d':=fun σ i j=>(hDM σ i j).1.mk (d σ i j)
  have hd'(σ:S→Fin 2)(i:S)(j:I):d σ i j=ᶠ[ae ν] d' σ i j:=(hDM σ i j).1.ae_eq_mk
  have hfC(σ:S→Fin 2):Continuous (fun q=>f q σ):=by
    obtain ⟨K,hK⟩:=hBL.lipschitz
    have hP:=hK.continuous
    unfold f londonFermionTrial londonFermionTerm
    exact continuous_const.mul (continuous_finset_sum _ (fun π _=>continuous_const.mul (Complex.continuous_ofReal.comp
      (hP.comp (continuous_pi (fun i=> (continuous_apply (π i)).sub continuous_const)))) |>.mul continuous_const))
  let U:LondonPhysicalWeakSpinData (S:=S) μ b:={
    wave:=f
    slopes:=fun q σ i j=>d' σ i j q
    wave_measurable:=fun σ=>(hfC σ).measurable
    slopes_measurable:=fun σ i j=>(hDM σ i j).1.stronglyMeasurable_mk.measurable
    wave_memLp:=hfM
    slopes_memLp:=fun σ i j=>(hDM σ i j).ae_eq (hd' σ i j)
    weak_re:=fun σ i j=>london_weak_directional_derivative_ae ν _ _ _ _
      ((hH σ).1.2 i j).2 (((hH σ).2.2.1 i j).trans ((hd' σ i j).mono (fun q hq=>congrArg Complex.re hq)))
    weak_im:=fun σ i j=>london_weak_directional_derivative_ae ν _ _ _ _
      ((hH σ).2.1.2 i j).2 (((hH σ).2.2.2 i j).trans ((hd' σ i j).mono (fun q hq=>congrArg Complex.im hq)))}
  refine ⟨U,rfl,?_,?_⟩
  · intro i j hij σ
    apply Eventually.of_forall
    intro q
    have H:=actual_london_fermionic_antisymmetry y P ζ (Equiv.swap i j) q σ
    simpa [U,f,londonSpatialPerm,londonSpinPermuted,londonPermutationSign,Equiv.Perm.sign_swap hij] using H
  · unfold londonWeakSpinfulEnergy londonFermionPhysicalForm U
    have H(σ:S→Fin 2)(i:S)(j:I):(∫q,‖d' σ i j q‖^2 ∂ν)=(∫q,‖d σ i j q‖^2 ∂ν):=
      integral_congr_ae ((hd' σ i j).symm.mono (fun q hq=>by change ‖d' σ i j q‖^2=‖d σ i j q‖^2;rw [hq]))
    have H0(σ:S→Fin 2):(∫q,londonLiteralCoulombPotential y q*‖f q σ‖^2 ∂ν)=
      (∫q,‖f q σ‖^2*londonPhysicalCoulombPotential y q ∂ν):=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q=>by change londonLiteralCoulombPotential y q*‖f q σ‖^2=‖f q σ‖^2*londonPhysicalCoulombPotential y q;rw [london_literal_physical_potential_eq,mul_comm])
    change (1/2:ℝ)*(∑σ:S→Fin 2,∑i:S,∑j:I,∫q,‖d' σ i j q‖^2 ∂ν)+
      (∑σ:S→Fin 2,∫q,londonLiteralCoulombPotential y q*‖f q σ‖^2 ∂ν)=
      (1/2:ℝ)*(∑σ:S→Fin 2,∑i:S,∑j:I,∫q,‖d σ i j q‖^2 ∂ν)+
      (∑σ:S→Fin 2,∫q,‖f q σ‖^2*londonPhysicalCoulombPotential y q ∂ν)
    congr 1
    · simp_rw [H]
    · simp_rw [H0]

#print axioms actual_london_fermion_trial_closed_data
end
end LondonLower
