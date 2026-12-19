import BBMFirstBlock
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace BBMConvergent

noncomputable def positiveGapMeasure : Measure ℝ := volume.restrict (Ioi 0)

noncomputable def heatBlockConstant (G C : ℝ) :=
  4*(G+C)*heatCeil (1/6)*(heatCeil (1/3))^2

/-- Strong Markov/Chapman–Kolmogorov data for the actual three equal blocks.
The first short mass is set by freezing the wall once more, at time s/3
conditional on survival to s/6. The last block is integrated over its starts
by symmetry and the fixed-wall reflection law. -/
structure ThreeBlockData (g : ℝ→ℝ) (m : Measure ℝ) (s G C : ℝ) where
  early : Measure ℝ
  first : Measure ℝ
  middle : ℝ→ℝ→ℝ≥0∞
  last : ℝ→ℝ→ℝ≥0∞
  earlySubprob : early univ≤1
  earlyLocation : ∀ᵐ x ∂early, x≤g (s/6)
  earlyMoment : ∫⁻ x,survivorGap (g (s/6)) x ∂early≤ENNReal.ofReal G
  firstFrozen : first univ ≤ ∫⁻ x,gaussianReal 0 (heatVariance (s/6))
    (Icc (-(g (s/3)-x)) (g (s/3)-x)) ∂early
  midFree : ∀ x y, middle x y ≤ ENNReal.ofReal (heatCeil (s/3))
  lastReflected : ∀ z, 0≤z → (∫⁻ y,last y z) ≤
    gaussianReal 0 (heatVariance (s/3)) (Icc (-z) z)
  densityMeasurable : Measurable (fun z => ∫⁻ x,(∫⁻ y,middle x y*last y z) ∂first)
  composedDensity : m=positiveGapMeasure.withDensity
    (fun z => ∫⁻ x,(∫⁻ y,middle x y*last y z) ∂first)

theorem killed_endpoint_density_comparison {g : ℝ→ℝ} {m : Measure ℝ} {s G C : ℝ}
    (hs : 0<s) (hG : 0≤G) (hC : 0≤C) (hg0 : g (s/6)≤g (s/3))
    (hg1 : g (s/3)-g (s/6)≤C) (D : ThreeBlockData g m s G C) :
    m≤positiveGapMeasure.withDensity (fun z => ENNReal.ofReal (heatBlockConstant G C*z*s^(-(3/2:ℝ)))) := by
  rw [D.composedDensity]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact actual_killed_three_block hs hC hG hg1 D.early D.first D.earlySubprob
    D.earlyLocation hg0 D.earlyMoment D.firstFrozen D.middle D.last hz.le
    D.midFree (D.lastReflected z hz.le)

end BBMConvergent
