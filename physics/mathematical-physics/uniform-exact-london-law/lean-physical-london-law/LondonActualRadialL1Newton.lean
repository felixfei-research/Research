import LondonActualNormalizedSmoothRadialNewton
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 30000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Exact Newton exterior field for an arbitrary nonnegative L¹
density invariant almost everywhere under each physical rotation.
Convolution with one small smooth radial bump preserves the exterior
potential *exactly* via the smooth Newton theorem and Fubini; no
regularity of the original ground density is assumed. -/
theorem actual_london_radial_L1_newton (hDim:Module.finrank ℝ E=3)
    (ρ:E→ℝ)(hρ:Integrable ρ μ)(hMass:(∫z:E,ρ z ∂μ)=1)(hPos:∀z,0≤ρ z)
    {L:ℝ}(hL:0≤L)(hSupp:∀ᵐz:E ∂μ,L≤‖z‖→ρ z=0)
    (hRad:∀A:E≃ₗᵢ[ℝ] E,(fun z:E=>ρ (A z))=ᶠ[ae μ] ρ)
    (x:E)(hx:L<‖x‖):
    (∫z:E,ρ z*‖x-z‖⁻¹ ∂μ)=‖x‖⁻¹:=by
  obtain ⟨ζ,hζ,hζI,hζMass,hζ0,hζSupp,hζRad⟩:=actual_london_normalized_radial_bump μ
  let δ:ℝ:=(‖x‖-L)/4
  have hδ:0<δ:=by unfold δ;linarith
  let κ:=londonBlob ζ 0 δ
  have hκ:ContDiff ℝ 1 κ:=by
    unfold κ londonBlob
    exact contDiff_const.mul (hζ.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  have hκI:Integrable κ μ:=actual_london_blob_integrable μ ζ 0 hδ hζI
  have hκMass:(∫z:E,κ z ∂μ)=1:=(actual_london_blob_mass μ hDim ζ 0 hδ).trans hζMass
  have hκ0(z:E):0≤κ z:=by unfold κ londonBlob;exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le _)) (hζ0 _)
  have hκSupp(z:E)(hz:δ≤‖z‖):κ z=0:=actual_london_blob_support ζ 0 hδ hζSupp z (by simpa [mem_ball] using not_lt_of_ge hz)
  have hκRad(z w:E)(H:‖z‖=‖w‖):κ z=κ w:=by
    unfold κ londonBlob
    rw [hζRad (δ⁻¹•(z-0)) (δ⁻¹•(w-0)) (by simp [norm_smul,H])]
  have hκS:HasCompactSupport κ:=HasCompactSupport.intro (K:=closedBall (0:E) δ) (isCompact_closedBall _ _)
    (fun z hz=>hκSupp z (le_of_lt (by simpa [mem_closedBall] using hz)))
  let F:=fun z:E=>∫t:E,ρ t*κ (z-t) ∂μ
  have hConv:F=ρ ⋆[ContinuousLinearMap.mul ℝ ℝ,μ] κ:=by funext z;exact convolution_mul.symm
  have hF:ContDiff ℝ 1 F:=hConv.symm ▸ hκS.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hρ.locallyIntegrable hκ
  have hFI:Integrable F μ:=hConv.symm ▸ hρ.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hκI
  have hFmass:(∫z:E,F z ∂μ)=1:=by
    rw [hConv,integral_convolution _ hρ hκI,hMass,hκMass]
    simp
  have hFpos(z:E):0≤F z:=integral_nonneg (fun t=>mul_nonneg (hPos t) (hκ0 _))
  have hFsupport(z:E)(hz:L+δ≤‖z‖):F z=0:=by
    unfold F
    rw [←integral_zero E ℝ]
    apply integral_congr_ae
    filter_upwards [hSupp] with t ht
    by_cases h:L≤‖t‖
    · simp [ht h]
    · have H:δ≤‖z-t‖:=by
        have H:‖z‖≤‖z-t‖+‖t‖:=by simpa using norm_sub_le (z-t) (-t)
        linarith only [H,hz,lt_of_not_ge h]
      rw [hκSupp _ H,mul_zero]
  have hFrad(z w:E)(h:‖z‖=‖w‖):F z=F w:=by
    let A:E≃ₗᵢ[ℝ] E:=(Submodule.span ℝ {z-w})ᗮ.reflection
    have hA:A z=w:=Submodule.reflection_sub h
    have hP:=london_orthogonal_haar_preserves μ A
    unfold F
    rw [←hP.integral_comp A.toHomeomorph.measurableEmbedding (fun t:E=>ρ t*κ (w-t))]
    apply integral_congr_ae
    filter_upwards [hRad A] with t ht
    change ρ t*κ (z-t)=ρ (A t)*κ (w-A t)
    rw [ht,←hA,←map_sub,hκRad (A (z-t)) (z-t) (A.norm_map _)]
  let R:ℝ:=(L+δ+‖x‖)/2
  have hR:L+δ<R:=by unfold R δ;linarith only [hx]
  have hRx:R≤‖x‖:=by unfold R δ;linarith only [hx]
  have hFr:=actual_london_normalized_smooth_radial_newton μ hDim F hF hFmass hFpos
    (add_nonneg hL hδ.le) hR hFsupport hFrad x hRx
  let B:= (‖x‖-(L+δ))⁻¹
  have hB:0≤B:=by unfold B δ;apply inv_nonneg.mpr;linarith only [hx]
  let k:=fun z:E=>min B ‖x-z‖⁻¹
  have hk:Measurable k:=measurable_const.min ((continuous_const.sub continuous_id).norm.measurable.inv)
  have hkB(z:E):|k z|≤B:=by unfold k;rw [abs_of_nonneg (le_min hB (inv_nonneg.mpr (norm_nonneg _)))];exact min_le_left _ _
  have hkEq(z:E)(hz:‖z‖≤L+δ):k z=‖x-z‖⁻¹:=by
    have hD:‖x‖-(L+δ)≤‖x-z‖:=by
      have H:‖x‖≤‖x-z‖+‖z‖:=by simpa using norm_sub_le (x-z) (-z)
      linarith only [H,hz]
    have hPosD:0<‖x‖-(L+δ):=by unfold δ;linarith only [hx]
    exact min_eq_right ((inv_le_inv₀ (hPosD.trans_le hD) hPosD).2 hD)
  have hK1:(∫z:E,F z*k z ∂μ)=‖x‖⁻¹:=by
    rw [←hFr]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz:L+δ≤‖z‖
    · rw [hFsupport z hz,zero_mul,zero_mul]
    · rw [hkEq z (le_of_not_ge hz)]
  let G:=fun p:E×E=>ρ p.2*κ (p.1-p.2)*k p.1
  have hJ:Integrable (fun p:E×E=>ρ p.2*κ (p.1-p.2)) (μ.prod μ):=by
    have H:=hρ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hκI
    exact H
  have hGI:Integrable G (μ.prod μ):=by
    apply (hJ.norm.mul_const B).mono' (hJ.1.mul hk.aestronglyMeasurable.comp_fst)
    filter_upwards [] with p
    change ‖(ρ p.2*κ (p.1-p.2))*k p.1‖≤_
    rw [norm_mul,Real.norm_eq_abs (k p.1)]
    exact mul_le_mul_of_nonneg_left (hkB _) (norm_nonneg _)
  have hSwap:(∫z:E,F z*k z ∂μ)=∫t:E,ρ t*(∫z:E,κ (z-t)*k z ∂μ) ∂μ:=by
    have hS:=integral_integral_swap (f:=fun z t:E=>ρ t*κ (z-t)*k z) hGI
    change (∫z:E,∫t:E,ρ t*κ (z-t)*k z ∂μ ∂μ)=∫t:E,∫z:E,ρ t*κ (z-t)*k z ∂μ ∂μ at hS
    simp_rw [mul_assoc,integral_const_mul] at hS
    have hE(z:E):(∫t:E,ρ t*(κ (z-t)*k z) ∂μ)=F z*k z:=by
      simp_rw [←mul_assoc,integral_mul_const]
      rfl
    simp_rw [hE] at hS
    exact hS
  rw [hSwap] at hK1
  have hFinal:(∫t:E,ρ t*(∫z:E,κ (z-t)*k z ∂μ) ∂μ)=∫t:E,ρ t*‖x-t‖⁻¹ ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hSupp] with t ht
    by_cases H:L≤‖t‖
    · simp [ht H]
    · have htR:‖t‖<L:=lt_of_not_ge H
      have hD:δ<‖x-t‖:=by
        have H:‖x‖≤‖x-t‖+‖t‖:=by simpa using norm_sub_le (x-t) (-t)
        unfold δ
        linarith only [H,htR,hx]
      have hEq:(∫z:E,κ (z-t)*k z ∂μ)=∫z:E,κ (z-t)*‖x-z‖⁻¹ ∂μ:=by
        apply integral_congr_ae
        filter_upwards [] with z
        by_cases H':δ≤‖z-t‖
        · rw [hκSupp _ H',zero_mul,zero_mul]
        · have Hn:‖z‖≤L+δ:=by
            have Hn':‖z‖≤‖z-t‖+‖t‖:=by simpa using norm_sub_le (z-t) (-t)
            linarith only [Hn',htR,lt_of_not_ge H']
          rw [hkEq z Hn]
      rw [hEq]
      have hTrans:(∫z:E,κ (z-t)*‖x-z‖⁻¹ ∂μ)=∫z:E,κ z*‖(x-t)-z‖⁻¹ ∂μ:=by
        rw [←integral_add_left_eq_self (fun z:E=>κ (z-t)*‖x-z‖⁻¹) t]
        apply integral_congr_ae
        filter_upwards [] with z
        rw [add_sub_cancel_left,show x-(t+z)=x-t-z by abel]
      rw [hTrans]
      let R':ℝ:=(δ+‖x-t‖)/2
      have hR':δ<R':=by unfold R';linarith
      have hR'x:R'≤‖x-t‖:=by unfold R';linarith
      rw [actual_london_normalized_smooth_radial_newton μ hDim κ hκ hκMass hκ0 hδ.le hR' hκSupp hκRad (x-t) hR'x]
  exact hFinal ▸ hK1

#print axioms actual_london_radial_L1_newton
end
end LondonLower
