import LondonActualDirectionalChargePotential
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- A normalized nonnegative radial C² source supported inside the
half-unit ball; the fixed margin gives actual compact gradient support
and allows the classical Newton formula without boundary assumptions. -/
theorem actual_london_radial_c2_bump:
    ∃ζ:E→ℝ,ContDiff ℝ 2 ζ ∧ Integrable ζ μ ∧ Integrable (fun x=>(ζ x)^2) μ ∧
      (∫z:E,ζ z ∂μ)=1 ∧ (∀z,0≤ζ z) ∧ (∀z:E,1/2≤‖z‖→ζ z=0) ∧
      (∀z w:E,‖z‖=‖w‖→ζ z=ζ w):=by
  let F:=fun z:E=>Real.smoothTransition (1-4*‖z‖^2)
  have hF:ContDiff ℝ 2 F:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hF0(z:E):0≤F z:=Real.smoothTransition.nonneg _
  have hFS(z:E)(hz:(1/2:ℝ)≤‖z‖):F z=0:=
    Real.smoothTransition.zero_of_nonpos (by nlinarith only [hz,norm_nonneg z,sq_nonneg (‖z‖-1/2)])
  have hFI:=actual_london_compact_scalar_integrable μ F hF.continuous hFS
  let m:=∫z:E,F z ∂μ
  have hm:0<m:=by
    apply integral_pos_of_integrable_nonneg_nonzero hF.continuous hFI hF0 (x:=0)
    simp [F,Real.smoothTransition.one_of_one_le]
  let ζ:=fun z:E=>m⁻¹*F z
  have hζ:ContDiff ℝ 2 ζ:=contDiff_const.mul hF
  have hS(z:E)(hz:(1/2:ℝ)≤‖z‖):ζ z=0:=by simp [ζ,hFS z hz]
  have hζ2:Integrable (fun x=>(ζ x)^2) μ:=actual_london_compact_scalar_integrable μ _ (hζ.continuous.pow 2) (R:=1/2) (fun x hx=>by simp [hS x hx])
  refine ⟨ζ,hζ,hFI.const_mul _,hζ2,?_,fun z=>mul_nonneg (inv_nonneg.mpr hm.le) (hF0 z),hS,?_⟩
  · unfold ζ;rw [integral_const_mul];exact inv_mul_cancel₀ hm.ne'
  · intro z w h;simp [ζ,F,h]

lemma london_blob_contDiff_two (ζ:E→ℝ)(hζ:ContDiff ℝ 2 ζ)(y:E)(r:ℝ):ContDiff ℝ 2 (londonBlob ζ y r):=by
  unfold londonBlob
  exact contDiff_const.mul (hζ.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)))

/-- The normalized actual C² radial blob has a literal point-charge exterior
potential, with all of the Newton source hypotheses derived from its compact
smoothness and radial normalization. -/
theorem actual_london_radial_c2_blob_exterior (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)
    (hζ:ContDiff ℝ 2 ζ)(hMass:(∫x,ζ x ∂μ)=1)(hPos:∀z,0≤ζ z)
    (hSupp:∀z:E,1/2≤‖z‖→ζ z=0)(hRad:∀z w:E,‖z‖=‖w‖→ζ z=ζ w)
    (y:E){r:ℝ}(hr:0<r)(x:E)(hx:r≤dist x y):
    londonChargePotential μ (londonBlob ζ y r) x=londonCoulombKernel x y:=by
  let G:=londonAtomicGradient ζ
  obtain ⟨hG,hD⟩:=london_atomic_gradient_actual ζ (hζ.of_le (by norm_num))
  have hGS(z:E)(hz:1≤‖z‖):G z=0:=by
    apply london_atomic_gradient_zero_near ζ (hζ.of_le (by norm_num)) z 0
    have H:{w:E | (1/2:ℝ)<‖w‖}∈𝓝 z:=(isOpen_lt continuous_const continuous_norm).mem_nhds (by change (1/2:ℝ)<‖z‖;linarith)
    filter_upwards [H] with w hw
    exact hSupp w hw.le
  have hζS(z:E)(hz:1≤‖z‖):ζ z=0:=hSupp z (by linarith)
  obtain ⟨hζI,B,hB,hBound⟩:=london_cont_unit_support_properties μ ζ hζ.continuous hζS
  obtain ⟨hGI,C,hC,hGB⟩:=london_cont_unit_support_properties μ G hG hGS
  exact (actual_london_radial_smear_newton μ hDim ζ G hζ.continuous hG hD hζI hGI hMass hPos hB hC hBound hGB hζS hGS hRad).2 x y r hr hx
#print axioms actual_london_radial_c2_bump
#print axioms actual_london_radial_c2_blob_exterior
end
end LondonLower
