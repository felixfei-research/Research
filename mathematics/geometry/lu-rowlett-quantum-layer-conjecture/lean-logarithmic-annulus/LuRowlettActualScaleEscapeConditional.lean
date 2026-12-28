import LuRowlettActualBoundedCircle
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem unsmoothedMetricMeasurable (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (hm:Measurable h) (fm:Measurable f) (γ r:ℝ) :
    Measurable (unsmoothedNormalizedMetric μ h f γ r) := by
  have hk:Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖):=by fun_prop
  have hp:Measurable (logPotential μ):=by
    unfold logPotential
    exact (hk.stronglyMeasurable.integral_prod_right (ν:=μ.toJordanDecomposition.posPart)).measurable.sub
      (hk.stronglyMeasurable.integral_prod_right (ν:=μ.toJordanDecomposition.negPart)).measurable
  have hv:Measurable (conformalLogFactor μ h γ):=by
    unfold conformalLogFactor
    exact ((measurable_const.mul (Real.measurable_log.comp continuous_norm.measurable)).add hm).add hp
  unfold unsmoothedNormalizedMetric originalNormalizedMetric
  fun_prop

theorem unsmoothedMetricNonneg (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (γ r:ℝ) (w:ℂ) :
    0≤unsmoothedNormalizedMetric μ h f γ r w := by unfold unsmoothedNormalizedMetric originalNormalizedMetric; positivity

theorem eventualAnnularMassBound (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      annularMass (unsmoothedNormalizedMetric μ h f γ r.val)≤1+volume annulus := by
  obtain ⟨hi,ht⟩:=unsmoothedNormalizedMetricLp μ h0 R hμ h f hm hc fm fc hf0 γ hγ 1 le_rfl
  simp only [Real.rpow_one] at hi ht
  filter_upwards [hi,ht.eventually_lt_const (show 0<(1:ℝ) by norm_num)] with r hrI hrT
  let a:=unsmoothedNormalizedMetric μ h f γ r.val
  let e:=fun w=>|a w-‖w‖^(2*γ)|
  have hE:Integrable e annulusMeasure:=hrI
  have he:ENNReal.ofReal (∫ w,e w ∂annulusMeasure)=∫⁻ w,ENNReal.ofReal (e w) ∂annulusMeasure :=
    ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall (fun _=>abs_nonneg _))
  calc
    _≤∫⁻ w in annulus,ENNReal.ofReal (e w)+1:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
      have hlim:‖w‖^(2*γ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hw.1.le (by linarith)
      have hsum:a w≤e w+1:=by dsimp [e]; linarith [le_abs_self (a w-‖w‖^(2*γ))]
      exact (ENNReal.ofReal_le_ofReal hsum).trans_eq (by rw [ENNReal.ofReal_add (abs_nonneg _) zero_le_one,ENNReal.ofReal_one])
    _=(∫⁻ w in annulus,ENNReal.ofReal (e w))+volume annulus:=by
      rw [lintegral_add_left' (show AEMeasurable (fun w=>ENNReal.ofReal (e w)) annulusMeasure from measurable_ofReal.comp_aemeasurable hE.aestronglyMeasurable.aemeasurable),lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    _≤_:=by rw [←he]; exact add_le_add (by simpa using ENNReal.ofReal_le_ofReal hrT.le) le_rfl

theorem eventualBoundedNormalizedCircle (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      ∃ ρ∈annularRadialSet,polarLoopLength (unsmoothedNormalizedMetric μ h f γ r.val) ρ≤
      (1+volume annulus+volume annulus)+1 := by
  filter_upwards [eventualAnnularMassBound μ h0 R hμ h f hm hc fm fc hf0 γ hγ] with r hr
  exact boundedPolarCircle _ (unsmoothedMetricMeasurable μ h f hm fm γ r.val) (unsmoothedMetricNonneg μ h f γ r.val)
    _ (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp,annulusFinite.lt_top⟩,annulusFinite.lt_top⟩) (add_le_add hr le_rfl)

def physicalCircleLength (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (γ r ρ:ℝ) :=
  ENNReal.ofReal (scaleFactor μ h γ r)*polarLoopLength (unsmoothedNormalizedMetric μ h f γ r) ρ

/-- Analytic scale-escape reduction. The only additional premise is that all
physical circle lengths tend uniformly to infinity, which is the geometric
essential-loop part of the argument and is not proved here. -/
theorem scaleEscapeFromNoBoundedCircles (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0)
    (hgeom:∀ L:ℝ≥0∞, L<⊤ → ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      ∀ ρ∈annularRadialSet,L<physicalCircleLength μ h f γ r.val ρ) :
    Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop := by
  rw [Filter.tendsto_atTop]
  intro S
  let C:ℝ≥0∞:=1+volume annulus+volume annulus+1
  have hC:C<⊤:=by unfold C; exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp,annulusFinite.lt_top⟩,annulusFinite.lt_top⟩,by simp⟩
  let L:=ENNReal.ofReal S*C
  have hL:L<⊤:=ENNReal.mul_lt_top (by simp) hC
  filter_upwards [eventualBoundedNormalizedCircle μ h0 R hμ h f hm hc fm fc hf0 γ hγ,hgeom L hL] with r hr hg
  obtain ⟨ρ,hρ,hlen⟩:=hr
  by_contra! hbad
  have hb:physicalCircleLength μ h f γ r.val ρ≤L:=by
    unfold physicalCircleLength L
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hbad.le) hlen
  exact (not_lt_of_ge hb) (hg ρ hρ)

#print axioms eventualBoundedNormalizedCircle
#print axioms scaleEscapeFromNoBoundedCircles
end
end LuRowlettLogPotential
