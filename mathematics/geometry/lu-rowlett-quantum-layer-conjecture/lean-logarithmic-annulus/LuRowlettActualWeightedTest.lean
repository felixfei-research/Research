import LuRowlettNormalControlProjection
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def annularL2Bound : ℝ := 2+2*annulusMeasure.real univ

theorem eventualActualMetricL2Bound (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      MemLp (unsmoothedNormalizedMetric μ h f γ r.val) 2 annulusMeasure ∧
      (∫ w in annulus,(unsmoothedNormalizedMetric μ h f γ r.val w)^2)≤annularL2Bound := by
  obtain ⟨hi,ht⟩:=unsmoothedNormalizedMetricLp μ h0 R hμ h f hm hc fm fc hf0 γ hγ 2 (by norm_num)
  simp only [Real.rpow_two] at hi ht
  filter_upwards [hi,ht.eventually_lt_const (show 0<(1:ℝ) by norm_num)] with r hrI hrT
  let a:=unsmoothedNormalizedMetric μ h f γ r.val
  let e:=fun w=>|a w-‖w‖^(2*γ)|^2
  have ha:Measurable a:=unsmoothedMetricMeasurable μ h f hm fm γ r.val
  have han:∀ w,0≤a w:=unsmoothedMetricNonneg μ h f γ r.val
  have hB:∀ᵐ w∂annulusMeasure,a w^2≤2*e w+2:=by
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
    have hlim:‖w‖^(2*γ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hw.1.le (by linarith)
    have hlim0:0≤‖w‖^(2*γ):=Real.rpow_nonneg (norm_nonneg _) _
    have hsq:(‖w‖^(2*γ))^2≤1:=by
      have hh:=mul_le_mul hlim hlim hlim0 zero_le_one
      simpa [pow_two] using hh
    dsimp [e]
    rw [sq_abs]
    nlinarith only [sq_nonneg (a w-2*‖w‖^(2*γ)),hsq]
  have hG:Integrable (fun w=>2*e w+2) annulusMeasure:=
    (hrI.const_mul 2).add (integrableOn_const annulusFinite)
  have hI:Integrable (fun w=>a w^2) annulusMeasure:=hG.mono'
    (ha.pow_const 2).aestronglyMeasurable (hB.mono (fun w hw=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hw))
  have hLp:MemLp a 2 annulusMeasure:=by
    apply (integrable_norm_rpow_iff ha.aestronglyMeasurable (by norm_num) (by norm_num)).1
    simpa [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (han _)] using hI
  refine ⟨hLp,?_⟩
  exact (integral_mono_ae hI hG hB).trans (by
    rw [integral_add (hrI.const_mul 2) (integrableOn_const annulusFinite),integral_const_mul,integral_const,smul_eq_mul]
    unfold annularL2Bound
    linarith [hrT.le])

theorem weightedPhiSquareBound (a φ:ℂ→ℝ) (ha:MemLp a 2 annulusMeasure)
    (hφ:MemLp φ 4 annulusMeasure) (hn:∀ᵐ w∂annulusMeasure,0≤a w) :
    IntegrableOn (fun w=>a w*(φ w)^2) annulus volume ∧
    (∫ w in annulus,a w*(φ w)^2)≤
      Real.sqrt (∫ w in annulus,(a w)^2)*Real.sqrt (∫ w in annulus,(φ w)^4) := by
  have hφ2:MemLp (fun w=>φ w^2) 2 annulusMeasure:=by
    have h:=hφ.norm_rpow_div 2
    have he:(4:ℝ≥0∞)/2=2:=by rw [show (4:ℝ≥0∞)=2*2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    rw [he] at h
    simpa [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h
  have hi:Integrable (fun w=>a w*(φ w)^2) annulusMeasure:=ha.integrable_mul hφ2
  refine ⟨hi,?_⟩
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=annulusMeasure) Real.HolderConjugate.two_two
    (f:=a) (g:=fun w=>φ w^2) hn (Eventually.of_forall (fun w=>sq_nonneg (φ w)))
    (by simpa using ha) (by simpa using hφ2)
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two,←pow_mul,show (2:ℕ)*2=4 by norm_num] using hh

/-- The actual normalized annular metric gives the weighted L4 test estimate
used in the signed curvature dual-norm transfer. Sobolev embedding of the
geometric test functions is still a separate input. -/
theorem actualMetricWeightedTests (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ φ:ℂ→ℝ,
      MemLp φ 4 annulusMeasure →
      IntegrableOn (fun w=>unsmoothedNormalizedMetric μ h f γ r.val w*(φ w)^2) annulus volume ∧
      (∫ w in annulus,unsmoothedNormalizedMetric μ h f γ r.val w*(φ w)^2)≤
        Real.sqrt annularL2Bound*Real.sqrt (∫ w in annulus,(φ w)^4) := by
  filter_upwards [eventualActualMetricL2Bound μ h0 R hμ h f hm hc fm fc hf0 γ hγ] with r hr
  intro φ hφ
  obtain ⟨hi,hb⟩:=weightedPhiSquareBound _ φ hr.1 hφ (Eventually.of_forall (unsmoothedMetricNonneg μ h f γ r.val))
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr.2) (Real.sqrt_nonneg _))⟩

#print axioms eventualActualMetricL2Bound
#print axioms actualMetricWeightedTests
end
end LuRowlettLogPotential
