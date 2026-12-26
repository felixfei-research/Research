import LondonActualNeutralDipoleConvergence
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonWeightedSecondMoment (f:E→ℝ):ℝ:=∫x:E,‖x‖^2*(f x)^2 ∂μ

/-- Physical norm of the true dipole source for arbitrary local orbitals
with finite dipole moments. Orientation bound is uniform. -/
theorem actual_london_local_dipole_source_norm (e:E)(he:‖e‖=1)
    (f g:E→ℝ)(hf:AEStronglyMeasurable f μ)(hg:AEStronglyMeasurable g μ)
    (hF:Integrable (fun x:E=>‖x‖^2*(f x)^2) μ)(hG:Integrable (fun x:E=>‖x‖^2*(g x)^2) μ):
    let D:=fun p:E×E=>londonDipoleAngular e p.1 p.2*f p.1*g p.2
    MemLp D 2 (μ.prod μ) ∧
      (∫p:E×E,(D p)^2 ∂μ.prod μ)≤16*londonWeightedSecondMoment μ f*londonWeightedSecondMoment μ g:=by
  intro D
  have hMeas:AEStronglyMeasurable D (μ.prod μ):=by
    have hA:Continuous (fun p:E×E=>londonDipoleAngular e p.1 p.2):=by unfold londonDipoleAngular;fun_prop
    exact (hA.aestronglyMeasurable.mul hf.comp_fst).mul hg.comp_snd
  let F:=fun x:E=>‖x‖^2*(f x)^2
  let G:=fun x:E=>‖x‖^2*(g x)^2
  have hPoint:∀p:E×E,(D p)^2≤16*(F p.1*G p.2):=by
    intro p
    have H:=london_dipole_angular_bound e p.1 p.2 he
    have HH:=pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs] at HH
    have H2:=mul_le_mul_of_nonneg_right HH (mul_nonneg (sq_nonneg (f p.1)) (sq_nonneg (g p.2)))
    unfold D F G
    nlinarith only [H2]
  have hI:Integrable (fun p:E×E=>(D p)^2) (μ.prod μ):=by
    apply ((hF.mul_prod hG).const_mul 16).mono' (hMeas.pow 2)
    filter_upwards [] with p
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hPoint p
  refine ⟨(memLp_two_iff_integrable_sq hMeas).2 hI,?_⟩
  have H:=integral_mono hI ((hF.mul_prod hG).const_mul 16) hPoint
  change (∫p:E×E,(D p)^2 ∂μ.prod μ)≤∫p:E×E,16*(F p.1*G p.2) ∂μ.prod μ at H
  rw [integral_const_mul,integral_prod_mul F G] at H
  unfold londonWeightedSecondMoment
  exact H.trans_eq (by ring)

/-- Explicit source perturbation bound between two true pair dipole
sources. Dipole-weighted orbital L² convergence therefore supplies the
actual L² source convergence needed by the local inverse. -/
theorem actual_london_local_dipole_source_difference (e:E)(he:‖e‖=1)
    (f₁ f₂ g₁ g₂:E→ℝ)(hf₁:AEStronglyMeasurable f₁ μ)(hf₂:AEStronglyMeasurable f₂ μ)
    (hg₁:AEStronglyMeasurable g₁ μ)(hg₂:AEStronglyMeasurable g₂ μ)
    (hFdiff:Integrable (fun x:E=>‖x‖^2*(f₁ x-g₁ x)^2) μ)
    (hGdiff:Integrable (fun x:E=>‖x‖^2*(f₂ x-g₂ x)^2) μ)
    (hF₂:Integrable (fun x:E=>‖x‖^2*(f₂ x)^2) μ)
    (hG₁:Integrable (fun x:E=>‖x‖^2*(g₁ x)^2) μ):
    let D:=fun p:E×E=>londonDipoleAngular e p.1 p.2*(f₁ p.1*f₂ p.2-g₁ p.1*g₂ p.2)
    MemLp D 2 (μ.prod μ) ∧
      (∫p:E×E,(D p)^2 ∂μ.prod μ)≤
        32*(londonWeightedSecondMoment μ (fun x=>f₁ x-g₁ x)*londonWeightedSecondMoment μ f₂+
          londonWeightedSecondMoment μ g₁*londonWeightedSecondMoment μ (fun x=>f₂ x-g₂ x)):=by
  intro D
  let A:=fun p:E×E=>londonDipoleAngular e p.1 p.2*(f₁ p.1-g₁ p.1)*f₂ p.2
  let B:=fun p:E×E=>londonDipoleAngular e p.1 p.2*g₁ p.1*(f₂ p.2-g₂ p.2)
  have hA:=actual_london_local_dipole_source_norm μ e he (fun x=>f₁ x-g₁ x) f₂ (hf₁.sub hg₁) hf₂ hFdiff hF₂
  have hB:=actual_london_local_dipole_source_norm μ e he g₁ (fun x=>f₂ x-g₂ x) hg₁ (hf₂.sub hg₂) hG₁ hGdiff
  have hEq:D=A+B:=by funext p; unfold D A B;rw [Pi.add_apply];ring
  have hAM:MemLp A 2 (μ.prod μ):=hA.1
  have hBM:MemLp B 2 (μ.prod μ):=hB.1
  have hDI:MemLp D 2 (μ.prod μ):=hEq.symm ▸ hAM.add hBM
  refine ⟨hDI,?_⟩
  have hAi:=hAM.integrable_sq
  have hBi:=hBM.integrable_sq
  have hPoint:∀p:E×E,(D p)^2≤2*(A p)^2+2*(B p)^2:=by
    intro p
    rw [hEq,Pi.add_apply]
    nlinarith only [sq_nonneg (A p-B p)]
  have H:=integral_mono hDI.integrable_sq ((hAi.const_mul 2).add (hBi.const_mul 2)) hPoint
  change (∫p:E×E,(D p)^2 ∂μ.prod μ)≤∫p:E×E,2*(A p)^2+2*(B p)^2 ∂μ.prod μ at H
  rw [integral_add (hAi.const_mul 2) (hBi.const_mul 2),integral_const_mul,integral_const_mul] at H
  linarith only [H,hA.2,hB.2]

/-- Every actual local Dirichlet wave with finite distance to normalized
hydrogen has a finite dipole moment controlled by the preceding
weighted difference. -/
theorem actual_london_local_atomic_dipole_moment (hDim:Module.finrank ℝ E=3)
    {ℓ:ℝ}(hℓ:0≤ℓ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ):
    Integrable (fun x:E=>‖x‖^2*(u.1 x)^2) μ ∧
    londonWeightedSecondMoment μ u.1≤2*(ℓ^2*‖u.1-londonAtomicGroundL2 μ hDim‖^2+londonAtomicMomentTail ℓ)+6:=by
  let g:=londonAtomicGroundL2 μ hDim
  let F:=fun x:E=>‖x‖^2*(u.1 x-g x)^2
  let G:=fun x:E=>‖x‖^2*(g x)^2
  have H:=actual_london_neutral_weighted_difference μ hDim hℓ u hu
  have hF:Integrable F μ:=by
    apply H.1.norm.integrable_sq.congr
    filter_upwards [] with x
    change ‖(u.1 x-g x)•x‖^2=_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold F;ring
  have hGA:=actual_london_hydrogen_physical_second_moment μ hDim
  have hGa:∀ᵐx:E ∂μ,g x=londonHydrogenOrbital μ x:=(londonAtomicGroundMemLp μ hDim).coeFn_toLp
  have hGeq:G=ᶠ[ae μ] (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2):=by
    filter_upwards [hGa] with x hx;unfold G;rw [hx]
  have hGi:Integrable G μ:=hGA.1.congr hGeq.symm
  have hGiN:(∫x:E,G x ∂μ)=3:=(integral_congr_ae hGeq).trans hGA.2
  have hPoint:∀x:E,‖x‖^2*(u.1 x)^2≤2*F x+2*G x:=by
    intro x
    have H:=mul_le_mul_of_nonneg_left (show (u.1 x)^2≤2*(u.1 x-g x)^2+2*(g x)^2 by nlinarith [sq_nonneg (u.1 x-2*g x)]) (sq_nonneg ‖x‖)
    unfold F G
    nlinarith only [H]
  have hUi:Integrable (fun x:E=>‖x‖^2*(u.1 x)^2) μ:=by
    apply ((hF.const_mul 2).add (hGi.const_mul 2)).mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul ((Lp.memLp u.1).1.pow 2))
    filter_upwards [] with x
    change |‖x‖^2*(u.1 x)^2|≤_
    rw [abs_of_nonneg (by positivity)]
    exact hPoint x
  refine ⟨hUi,?_⟩
  have HH:=integral_mono hUi ((hF.const_mul 2).add (hGi.const_mul 2)) hPoint
  change (∫x:E,‖x‖^2*(u.1 x)^2 ∂μ)≤∫x:E,2*F x+2*G x ∂μ at HH
  rw [integral_add (hF.const_mul 2) (hGi.const_mul 2),integral_const_mul,integral_const_mul,hGiN] at HH
  unfold londonWeightedSecondMoment
  have HE:(∫x:E,F x ∂μ)≤_:=H.2
  linarith only [HH,HE]

#print axioms actual_london_local_dipole_source_difference
#print axioms actual_london_local_atomic_dipole_moment
end
end LondonLower
