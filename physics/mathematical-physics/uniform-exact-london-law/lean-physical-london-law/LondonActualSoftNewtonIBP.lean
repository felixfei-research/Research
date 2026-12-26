import LondonActualSoftNewtonKernel

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Ordinary compact-product integration by parts for the globally
smooth positive regularized physical kernel. -/
theorem actual_london_soft_newton_ibp
    (ρ:E→ℝ)(gd:E→E)(hρ:Continuous ρ)(hgd:Continuous gd)
    (hD:∀y,HasFDerivAt ρ (innerSL ℝ (gd y)) y)
    (hρI:Integrable ρ μ)(hgdI:Integrable gd μ)
    {B C R δ:ℝ}(hB:0≤B)(hC:0≤C)(hd:0<δ)
    (hρB:∀y,‖ρ y‖≤B)(hgdB:∀y,‖gd y‖≤C)
    (hρS:∀y,R≤‖y‖→ρ y=0)(hgdS:∀y,R≤‖y‖→gd y=0)(x:E):
    (∫y,londonSoftCoulomb δ x y • gd y ∂μ)=
      ∫y,ρ y • londonSoftNewtonGradient δ x y ∂μ:=by
  let K:=londonSoftCoulomb δ x
  let J:=londonSoftNewtonGradient δ x
  let U:=fun y=>K y*ρ y
  let V:=fun y=>K y • gd y-ρ y • J y
  obtain ⟨hK,hJ⟩:=actual_london_soft_newton_continuous hd x
  have hKb(y:E):‖K y‖≤δ⁻¹:=by
    have H:=actual_london_soft_newton_bounds hd x y
    change ‖londonSoftCoulomb δ x y‖≤_
    rw [Real.norm_of_nonneg H.1]
    exact H.2.1
  have hJb(y:E):‖J y‖≤(δ⁻¹)^2:=(actual_london_soft_newton_bounds hd x y).2.2.1
  have hU:Continuous U:=hK.mul hρ
  have hV:Continuous V:=(hK.smul hgd).sub (hρ.smul hJ)
  have hUD(y:E):HasFDerivAt U (innerSL ℝ (V y)) y:=by
    have HH:=(actual_london_soft_newton_derivative hd x y).mul (hD y)
    convert HH using 1
    ext v
    unfold V K J
    simp
    ring
  have hUI:Integrable U μ:=by
    apply (hρI.norm.const_mul δ⁻¹).mono' hU.aestronglyMeasurable
    exact Eventually.of_forall (fun y=>by unfold U;rw [norm_mul];exact mul_le_mul_of_nonneg_right (hKb y) (norm_nonneg _))
  have hA:Integrable (fun y=>K y • gd y) μ:=by
    apply (hgdI.norm.const_mul δ⁻¹).mono' (hK.smul hgd).aestronglyMeasurable
    exact Eventually.of_forall (fun y=>by rw [norm_smul];exact mul_le_mul_of_nonneg_right (hKb y) (norm_nonneg _))
  have hZ:Integrable (fun y=>ρ y • J y) μ:=by
    apply (hρI.norm.mul_const ((δ⁻¹)^2)).mono' (hρ.smul hJ).aestronglyMeasurable
    exact Eventually.of_forall (fun y=>by rw [norm_smul];exact mul_le_mul_of_nonneg_left (hJb y) (norm_nonneg _))
  have hVI:Integrable V μ:=hA.sub hZ
  have hVB(y:E):‖V y‖≤δ⁻¹*C+B*(δ⁻¹)^2:=by
    unfold V
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul (hKb y) (hgdB y) (norm_nonneg _) (inv_nonneg.mpr hd.le))
      (mul_le_mul (hρB y) (hJb y) (norm_nonneg _) hB)
  have hVS(y:E)(hy:R≤‖y‖):V y=0:=by
    simp [V,hρS y hy,hgdS y hy]
  have H:=actual_london_compact_gradient_integral_zero μ U V hU hV hUD hUI hVI
    (by positivity:0≤δ⁻¹*C+B*(δ⁻¹)^2) hVB hVS
  unfold V at H
  rw [integral_sub hA hZ,sub_eq_zero] at H
  exact H

#print axioms actual_london_soft_newton_ibp
end
end LondonLower
