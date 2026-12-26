import LondonActualPairGroundProjection
import LondonActualAtomicNormalizedCoreGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Physical arbitrary smooth compact two-electron spatial wave (no
odd restriction): shifted independent atomic form controls the
actual hydrogen-product projection deficit by a strictly positive
constant. -/
theorem actual_london_pair_atomic_full_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀(ψ:E→E→ℝ),ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2)→∀T:ℝ,0<T→
      (∀x z:E,T≤‖x‖→ψ x z=0)→(∀x z:E,T≤‖z‖→ψ x z=0)→
      γ*((∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ)-
        (londonPairGroundCoeff μ (londonHydrogenOrbital μ) (fun p:E×E=>ψ p.1 p.2))^2)≤londonPairAtomicForm μ b ψ:=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_normalized_core_full_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro ψ hψ T hT hSuppL hSuppR
  let F:=fun p:E×E=>ψ p.1 p.2
  let g:=londonHydrogenOrbital μ
  let c:=londonFiberGroundCoeff μ g F
  let d:=londonPairGroundRightCoeff μ g F
  let a:=londonPairGroundCoeff μ g F
  let m:=∫p:E×E,(F p)^2 ∂μ.prod μ
  have hgM:Measurable g:=by unfold g londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hg:MemLp g 2 μ:=londonAtomicGroundMemLp μ hDim
  have hgN:(∫x:E,(g x)^2 ∂μ)=1:=(actual_london_hydrogen_normalized_density μ hDim).2.1
  have h:=actual_london_smooth_compact_pair_form_domain μ hDim ψ hψ hT.le hSuppL hSuppR b
  have hF:=h.1
  have hMass:=hF.integrable_sq
  have hA:=h.2.2.2.2.1
  have hD:=h.2.2.2.2.2
  have hLeft:∀z:E,ContDiff ℝ 1 (fun x:E=>ψ x z):=fun z=>hψ.comp (contDiff_id.prodMk (contDiff_const (c:=z)))
  have hRight:∀x:E,ContDiff ℝ 1 (fun z:E=>ψ x z):=fun x=>hψ.comp ((contDiff_const (c:=x)).prodMk contDiff_id)
  have hL:∀z:E,γ*((∫x:E,(ψ x z)^2 ∂μ)-(c z)^2)≤∫x:E,londonPairLeftDensity b ψ x z ∂μ:=by
    intro z
    exact hGap _ (hLeft z) T hT (fun x hx=>hSuppL x z hx)
  have hR:∀x:E,γ*((∫z:E,(ψ x z)^2 ∂μ)-(d x)^2)≤∫z:E,londonPairRightDensity b ψ x z ∂μ:=by
    intro x
    exact hGap _ (hRight x) T hT (fun z hz=>hSuppR x z hz)
  have hC:=actual_london_ground_fiber_projection μ μ g hgM hg hgN F hψ.continuous.measurable hF
  let S:E×E≃ᵐ E×E:=MeasurableEquiv.prodComm
  have hS:MeasurePreserving S (μ.prod μ) (μ.prod μ):=Measure.measurePreserving_swap
  let G:=F ∘ S
  have hG:MemLp G 2 (μ.prod μ):=hF.comp_measurePreserving hS
  have hCd:=actual_london_ground_fiber_projection μ μ g hgM hg hgN G (hψ.continuous.measurable.comp S.measurable) hG
  have hCi:Integrable (fun x:E=>(c x)^2) μ:=hC.2.1.integrable_sq
  have hDi:Integrable (fun x:E=>(d x)^2) μ:=hCd.2.1.integrable_sq
  have hLInt:γ*(m-(∫z:E,(c z)^2 ∂μ))≤∫p:E×E,londonPairLeftDensity b ψ p.1 p.2 ∂μ.prod μ:=by
    have HH:=integral_mono ((hMass.integral_prod_right.sub hCi).const_mul γ) hA.integral_prod_right hL
    change (∫z:E,γ*((∫x:E,(F (x,z))^2 ∂μ)-(c z)^2) ∂μ)≤_ at HH
    rw [integral_const_mul,integral_sub hMass.integral_prod_right hCi,←integral_prod_symm _ hMass,←integral_prod_symm _ hA] at HH
    exact HH
  have hRInt:γ*(m-(∫x:E,(d x)^2 ∂μ))≤∫p:E×E,londonPairRightDensity b ψ p.1 p.2 ∂μ.prod μ:=by
    have HH:=integral_mono ((hMass.integral_prod_left.sub hDi).const_mul γ) hD.integral_prod_left hR
    change (∫x:E,γ*((∫z:E,(F (x,z))^2 ∂μ)-(d x)^2) ∂μ)≤_ at HH
    rw [integral_const_mul,integral_sub hMass.integral_prod_left hDi,←integral_prod _ hMass,←integral_prod _ hD] at HH
    exact HH
  have hDef:=actual_london_pair_ground_deficit μ g hgM hg hgN F hψ.continuous.measurable hF
  have HH:=mul_le_mul_of_nonneg_left hDef.2.2.2 hγ.le
  unfold londonPairAtomicForm
  rw [integral_add hA hD]
  change γ*(m-a^2)≤_
  change γ*(m-a^2)≤γ*((m-(∫x:E,(c x)^2 ∂μ))+(m-(∫x:E,(d x)^2 ∂μ))) at HH
  linarith only [hLInt,hRInt,HH]

#print axioms actual_london_pair_atomic_full_gap
end
end LondonLower
