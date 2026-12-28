import LuRowlettActualAnnularMeanPoincare
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace Bornology
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem actualMetricUniformMass (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (Rμ:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤Rμ)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (V:ℕ→Fin 3→AnnularGradientL2)
    (hmetricX:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorX (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w) :
    ∃ C:ℝ,0≤C ∧ ∀ n,(∫ w in annulus,unsmoothedNormalizedMetric μ h f γ (rad n).val w)≤C := by
  let m:=annulusMeasure
  let a:=fun n=>unsmoothedNormalizedMetric μ h f γ (rad n).val
  let wgt:=fun w:ℂ=>‖w‖^(2*γ)
  letI:IsFiniteMeasure m:=⟨by rw [show m=volume.restrict annulus from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter];exact annulusFinite.lt_top⟩
  obtain ⟨_,ht⟩:=localActualMetricL1 μ h0 Rμ hμ h f hm hc fm fc hf0 γ hγ annulus (subset_refl _)
  have hSeq:Tendsto (fun n=>∫ w in annulus,|a n w-wgt w|) atTop (𝓝 0):=ht.comp hrad
  obtain ⟨B,hB⟩:=(Metric.isBounded_range_of_tendsto _ hSeq).exists_norm_le
  have hB0:0≤B:=(norm_nonneg _).trans (hB _ (mem_range_self 0))
  have hwgt:Integrable wgt m:=by
    apply (integrable_const 1).mono' (show Measurable wgt from by unfold wgt;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hw.1.le (by linarith)
  refine ⟨B+m.real univ,add_nonneg hB0 ENNReal.toReal_nonneg,?_⟩
  intro n
  have hX:MemLp (actualGradientVectorX (V n)) 2 m:=vector3CoordinateMemLp _ (fun i=>Lp.memLp (V n i).1)
  have hx:Integrable (fun w=>‖actualGradientVectorX (V n) w‖^2) m:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hX.integrable_norm_rpow (by norm_num) (by norm_num)
  have ha:Integrable (a n) m:=hx.congr (hmetricX n)
  have he:Integrable (fun w=>|a n w-wgt w|) m:=(ha.sub hwgt).abs
  have hbound:∀ᵐ w∂m,a n w≤|a n w-wgt w|+1:=by
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
    linarith [le_abs_self (a n w-wgt w),Real.rpow_le_one_of_one_le_of_nonpos hw.1.le (show 2*γ≤0 by linarith)]
  calc
    _≤∫ w in annulus,|a n w-wgt w|+1:=integral_mono_ae ha (he.add (integrable_const _)) hbound
    _≤B+m.real univ:=by
      rw [integral_add he (integrable_const _),integral_const,smul_eq_mul,mul_one]
      exact add_le_add_right ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB _ (mem_range_self n))) _

#print axioms actualMetricUniformMass
end
end LuRowlettLogPotential
