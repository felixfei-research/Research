import LondonActualRadialL1Newton
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_compact_density_exterior_integrable (ρ:E→ℝ)(hρ:Integrable ρ μ)
    {L:ℝ}(hSupp:∀ᵐz:E ∂μ,L≤‖z‖→ρ z=0)
    (x:E)(hx:L<‖x‖):
    Integrable (fun z:E=>ρ z*‖x-z‖⁻¹) μ:=by
  let C:ℝ:=(‖x‖-L)⁻¹
  have hC:0≤C:=inv_nonneg.mpr (sub_nonneg.mpr hx.le)
  apply (hρ.norm.mul_const C).mono' (hρ.1.mul (continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable)
  filter_upwards [hSupp] with z hz
  change ‖ρ z*‖x-z‖⁻¹‖≤‖ρ z‖*C
  by_cases H:L≤‖z‖
  · simp [hz H]
  · have hT:‖x‖≤‖x-z‖+‖z‖:=by simpa using norm_sub_le (x-z) (-z)
    have hSep:‖x‖-L≤‖x-z‖:=by linarith only [hT,lt_of_not_ge H]
    have hPos:0<‖x‖-L:=sub_pos.mpr hx
    have hb:(‖x-z‖)⁻¹≤C:=(inv_le_inv₀ (hPos.trans_le hSep) hPos).2 hSep
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- The actual rotation-invariant Dirichlet ground density is a
neutral radial charge outside its localization ball. Its regularity
is only that of the completed physical H¹ graph. -/
theorem actual_london_local_ground_density_newton (hDim:Module.finrank ℝ E=3)
    (g:LondonAtomicH1Graph μ){L:ℝ}(hL:0≤L)(hg:g∈londonAtomicDirichlet μ L)(hMg:‖g.1‖=1)
    (hRot:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A g=g)(x:E)(hx:L<‖x‖):
    Integrable (fun z:E=>(g.1 z)^2*‖x-z‖⁻¹) μ ∧ (∫z:E,(g.1 z)^2*‖x-z‖⁻¹ ∂μ)=‖x‖⁻¹:=by
  let ρ:=fun z:E=>(g.1 z)^2
  have hρ:Integrable ρ μ:=(Lp.memLp g.1).integrable_sq
  have hMass:(∫z:E,ρ z ∂μ)=1:=by
    unfold ρ
    simp_rw [pow_two]
    rw [london_l2_mass_pairing,real_inner_self_eq_norm_sq,hMg,one_pow]
  have hSupp:∀ᵐz:E ∂μ,L≤‖z‖→ρ z=0:=by
    filter_upwards [actual_london_dirichlet_zero_exterior μ L g hg] with z hz
    intro h; simp [ρ,hz h]
  have hRad(A:E≃ₗᵢ[ℝ] E):(fun z:E=>ρ (A z))=ᶠ[ae μ] ρ:=by
    have H:=(london_atomic_rotate_graph_ae μ A g).1
    rw [hRot A] at H
    filter_upwards [H] with z hz
    unfold ρ
    rw [←hz]
  exact ⟨london_compact_density_exterior_integrable μ ρ hρ hSupp x hx,
    actual_london_radial_L1_newton μ hDim ρ hρ hMass (fun z=>sq_nonneg _) hL hSupp hRad x hx⟩

/-- Exact single-vacuum compression of the full physical neutral
Coulomb pair potential is zero whenever the fixed other electron is
within its own disjoint cell. This is Newton cancellation for the
actual local neutral ground, not for a surrogate hydrogen cutoff. -/
theorem actual_london_local_ground_neutral_zero (hDim:Module.finrank ℝ E=3)
    (g:LondonAtomicH1Graph μ){L:ℝ}(hL:0≤L)(hg:g∈londonAtomicDirichlet μ L)(hMg:‖g.1‖=1)
    (hRot:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A g=g)(a z:E)(hSep:L+‖z‖<‖a‖):
    Integrable (fun x:E=>(g.1 x)^2*londonNeutralPairPotential a x z) μ ∧
      (∫x:E,(g.1 x)^2*londonNeutralPairPotential a x z ∂μ)=0:=by
  let ρ:=fun x:E=>(g.1 x)^2
  have hρ:Integrable ρ μ:=(Lp.memLp g.1).integrable_sq
  have hMass:(∫x:E,ρ x ∂μ)=1:=by unfold ρ; simp_rw [pow_two];rw [london_l2_mass_pairing,real_inner_self_eq_norm_sq,hMg,one_pow]
  have hA:L<‖a‖:=by linarith [norm_nonneg z]
  have hAz:L<‖a+z‖:=by
    have H:=norm_sub_le (a+z) z
    rw [add_sub_cancel_right] at H
    linarith only [H,hSep]
  have HA:=actual_london_local_ground_density_newton μ hDim g hL hg hMg hRot a hA
  have HAz:=actual_london_local_ground_density_newton μ hDim g hL hg hMg hRot (a+z) hAz
  let F:=fun x:E=>ρ x*‖a+z-x‖⁻¹
  let G:=fun x:E=>ρ x*‖a-x‖⁻¹
  have hf:Integrable F μ:=HAz.1
  have hg':Integrable G μ:=HA.1
  have hC:Integrable (fun x:E=>ρ x*‖a‖⁻¹) μ:=hρ.mul_const _
  have hD:Integrable (fun x:E=>ρ x*‖a+z‖⁻¹) μ:=hρ.mul_const _
  have he:(fun x:E=>(g.1 x)^2*londonNeutralPairPotential a x z)=
      fun x:E=>(ρ x*‖a‖⁻¹+F x)-ρ x*‖a+z‖⁻¹-G x:=by
    funext x; unfold londonNeutralPairPotential F G ρ;ring
  rw [he]
  refine ⟨((hC.add hf).sub hD).sub hg',?_⟩
  change (∫x:E,(((fun z:E=>ρ z*‖a‖⁻¹)+F-(fun w:E=>ρ w*‖a+z‖⁻¹))-G) x ∂μ)=0
  have H1:=integral_sub ((hC.add hf).sub hD) hg'
  have H2:=integral_sub (hC.add hf) hD
  have H3:=integral_add hC hf
  simp only [Pi.add_apply,Pi.sub_apply] at H1 H2 H3 ⊢
  rw [H1,H2,H3,integral_mul_const,integral_mul_const,hMass,one_mul,one_mul]
  change (‖a‖⁻¹+(∫x:E,(g.1 x)^2*‖a+z-x‖⁻¹ ∂μ))-‖a+z‖⁻¹-(∫x:E,(g.1 x)^2*‖a-x‖⁻¹ ∂μ)=0
  rw [HA.2,HAz.2]
  ring

#print axioms actual_london_local_ground_density_newton
#print axioms actual_london_local_ground_neutral_zero
end
end LondonLower
