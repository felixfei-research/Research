import LondonActualCoulombNear

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonUnitBlobPotential (ζ:E→ℝ)(y:E):ℝ:=
  ∫x,ζ x*londonCoulombKernel y x ∂μ

theorem actual_london_unit_coulomb_real
    (hDim:Module.finrank ℝ E=3)(y:E):
    (∫x in closedBall y 1,londonCoulombKernel y x ∂μ)≤
      (8/3:ℝ)*μ.real (closedBall (0:E) 1):=by
  have H:=actual_london_unit_coulomb_lintegral μ hDim y
  have hi:=actual_london_unit_coulomb_integrable μ hDim y
  have H':=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) H
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (actual_london_coulomb_kernel_nonneg y)),
    ENNReal.toReal_ofReal (integral_nonneg (actual_london_coulomb_kernel_nonneg y)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num:0≤(8/3:ℝ))] at H'
  exact H'

/-- True globally finite Coulomb potential of an actual normalized
nonnegative bounded unit blob. The near singularity is handled by
the actual 3D dyadic ball bound, far kernel by 1. -/
theorem actual_london_unit_blob_potential_bound
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Measurable ζ)
    (hζint:Integrable ζ μ)(hMass:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    {B:ℝ}(hB:0≤B)(hCap:∀x,ζ x≤B)(y:E):
    Integrable (fun x=>ζ x*londonCoulombKernel y x) μ ∧
    0≤londonUnitBlobPotential μ ζ y ∧
    londonUnitBlobPotential μ ζ y≤1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1):=by
  let S:=closedBall y 1
  let f:=fun x=>ζ x*londonCoulombKernel y x
  have hs:MeasurableSet S:=measurableSet_closedBall
  have hf:Measurable f:=hζ.mul (actual_london_coulomb_kernel_measurable y)
  have hfn:∀x,0≤f x:=fun x=>mul_nonneg (hPos x) (actual_london_coulomb_kernel_nonneg y x)
  have hnear:IntegrableOn f S μ:=by
    apply ((actual_london_unit_coulomb_integrable μ hDim y).const_mul B).mono' hf.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hfn x)]
    exact mul_le_mul_of_nonneg_right (hCap x) (actual_london_coulomb_kernel_nonneg y x)
  have hFarPt(x:E)(hx:x∈Sᶜ):f x≤ζ x:=by
    have hy:1≤‖y-x‖:=by
      have hh:¬dist x y≤1:=fun H=>hx (mem_closedBall.mpr H)
      rw [norm_sub_rev,←dist_eq_norm]
      exact le_of_lt (lt_of_not_ge hh)
    have hk:londonCoulombKernel y x≤1:=inv_le_one_of_one_le₀ hy
    exact (mul_le_mul_of_nonneg_left hk (hPos x)).trans_eq (mul_one _)
  have hfar:IntegrableOn f Sᶜ μ:=by
    apply hζint.integrableOn.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hfn x)]
    exact hFarPt x hx
  have hi:Integrable f μ:=by
    simpa only [union_compl_self,integrableOn_univ] using hnear.union hfar
  refine ⟨hi,integral_nonneg hfn,?_⟩
  have hN:(∫x in S,f x ∂μ)≤(8/3:ℝ)*B * μ.real (closedBall (0:E) 1):=by
    have H:=integral_mono hnear ((actual_london_unit_coulomb_integrable μ hDim y).const_mul B)
      (show f≤fun x=>B*londonCoulombKernel y x from
        fun x=>mul_le_mul_of_nonneg_right (hCap x) (actual_london_coulomb_kernel_nonneg y x))
    rw [integral_const_mul] at H
    have H1:=mul_le_mul_of_nonneg_left (actual_london_unit_coulomb_real μ hDim y) hB
    exact H.trans (H1.trans_eq (by ring))
  have hF:(∫x in Sᶜ,f x ∂μ)≤1:=by
    have H:=integral_mono_ae hfar hζint.integrableOn (show f≤ᵐ[μ.restrict Sᶜ] ζ by
      filter_upwards [ae_restrict_mem hs.compl] with x hx
      exact hFarPt x hx)
    have H1:(∫x in Sᶜ,ζ x ∂μ)≤∫x,ζ x ∂μ:=by
      rw [←integral_indicator hs.compl]
      apply integral_mono (hζint.indicator hs.compl) hζint
      intro x
      by_cases hx:x∈Sᶜ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx];exact hPos x
    exact H.trans (H1.trans_eq hMass)
  unfold londonUnitBlobPotential
  change (∫x,f x ∂μ)≤_
  rw [←integral_add_compl hs hi]
  linarith only [hN,hF]

#print axioms actual_london_unit_coulomb_real
#print axioms actual_london_unit_blob_potential_bound
end
end LondonLower
