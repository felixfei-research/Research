import LondonActualUniformDependentDipoleTrace
import LondonActualRadialNewtonPhysical
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Exact normalized smooth radial Newton formula at arbitrary
positive support radius, with the genuine gradient constructed
from C¹ regularity and strict support margin. -/
theorem actual_london_normalized_smooth_radial_newton (hDim:Module.finrank ℝ E=3)
    (ρ:E→ℝ)(hρ:ContDiff ℝ 1 ρ)(hMass:(∫z:E,ρ z ∂μ)=1)(hPos:∀z,0≤ρ z)
    {L R:ℝ}(hL:0≤L)(hR:L<R)(hSupp:∀z:E,L≤‖z‖→ρ z=0)
    (hRad:∀z w:E,‖z‖=‖w‖→ρ z=ρ w)(x:E)(hx:R≤‖x‖):
    (∫z:E,ρ z*‖x-z‖⁻¹ ∂μ)=‖x‖⁻¹:=by
  have hRp:0<R:=hL.trans_lt hR
  let f:=fun z:E=>R^3*ρ (R•z)
  have hf:ContDiff ℝ 1 f:=contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))
  have hfPos(z:E):0≤f z:=mul_nonneg (by positivity) (hPos _)
  have hfRad(z w:E)(H:‖z‖=‖w‖):f z=f w:=by
    unfold f
    rw [hRad (R•z) (R•w) (by simp only [norm_smul,H])]
  have hSupport(z:E)(H:L/R≤‖z‖):f z=0:=by
    have H1:L≤R*‖z‖:=(div_le_iff₀ hRp).mp H |>.trans_eq (mul_comm _ _)
    unfold f
    rw [hSupp _ (by rwa [norm_smul,Real.norm_of_nonneg hRp.le]),mul_zero]
  have hfSupp(z:E)(H:1≤‖z‖):f z=0:=hSupport z ((div_le_iff₀ hRp).2 (by simpa using hR.le) |>.trans H)
  let G:=londonAtomicGradient f
  have hG:Continuous G∧∀z,HasFDerivAt f (innerSL ℝ (G z)) z:=london_atomic_gradient_actual f hf
  have hGS(z:E)(H:1≤‖z‖):G z=0:=by
    have hLr:L/R<1:=(div_lt_iff₀ hRp).2 (by simpa using hR)
    have hN:{w:E | L/R<‖w‖}∈𝓝 z:=(isOpen_lt continuous_const continuous_norm).mem_nhds (hLr.trans_le H)
    have hEq:f=ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [hN] with w hw
      exact hSupport w hw.le
    have hF:HasFDerivAt f (0:E→L[ℝ]ℝ) z:=(hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq hEq
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_zero]
    exact (hG.2 z).unique hF
  have hEq:ρ=londonBlob f 0 R:=by
    funext z
    unfold londonBlob f
    rw [sub_zero,smul_smul,mul_inv_cancel₀ hRp.ne',one_smul,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hRp.ne'),one_mul]
  have hfMass:(∫z:E,f z ∂μ)=1:=by rw [←actual_london_blob_mass μ hDim f 0 hRp,←hEq,hMass]
  obtain ⟨hfI,B,hB,hBbound⟩:=london_cont_unit_support_properties μ f hf.continuous hfSupp
  obtain ⟨hGI,C,hC,hCBound⟩:=london_cont_unit_support_properties μ G hG.1 hGS
  have H: londonSmearPotential μ f (0:E) R x=londonCoulombKernel x 0:=
    (actual_london_radial_smear_newton μ hDim f G hf.continuous hG.1 hG.2 hfI hGI hfMass hfPos hB hC hBbound hCBound hfSupp hGS hfRad).2
      x 0 R hRp (by simpa using hx)
  unfold londonSmearPotential londonCoulombKernel at H
  rw [←hEq] at H
  simpa using H

/-- A genuine normalized nonnegative smooth radial unit bump is
constructed from the ordinary smooth transition, rather than from
the merely symmetric abstract bump choice. -/
theorem actual_london_normalized_radial_bump:
    ∃ζ:E→ℝ,ContDiff ℝ 1 ζ ∧ Integrable ζ μ ∧ (∫z:E,ζ z ∂μ)=1 ∧
      (∀z,0≤ζ z) ∧ (∀z:E,1≤‖z‖→ζ z=0) ∧ (∀z w:E,‖z‖=‖w‖→ζ z=ζ w):=by
  let F:=fun z:E=>Real.smoothTransition (1-‖z‖^2)
  have hF:ContDiff ℝ 1 F:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hF0(z:E):0≤F z:=Real.smoothTransition.nonneg _
  have hFS(z:E)(hz:1≤‖z‖):F z=0:=
    Real.smoothTransition.zero_of_nonpos (by nlinarith only [hz,norm_nonneg z,sq_nonneg (‖z‖-1)])
  obtain ⟨hFI,_,_,_⟩:=london_cont_unit_support_properties μ F hF.continuous hFS
  let m:=∫z:E,F z ∂μ
  have hm:0<m:=by
    apply integral_pos_of_integrable_nonneg_nonzero hF.continuous hFI hF0 (x:=0)
    simp [F,Real.smoothTransition.one_of_one_le]
  let ζ:=fun z:E=>m⁻¹*F z
  refine ⟨ζ,contDiff_const.mul hF,hFI.const_mul _,?_,fun z=>mul_nonneg (inv_nonneg.mpr hm.le) (hF0 z),?_,?_⟩
  · unfold ζ;rw [integral_const_mul];exact inv_mul_cancel₀ hm.ne'
  · intro z hz;simp [ζ,hFS z hz]
  · intro z w h; simp [ζ,F,h]

#print axioms actual_london_normalized_smooth_radial_newton
#print axioms actual_london_normalized_radial_bump
end
end LondonLower
