import BrownianSpanLagExtrema
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace BrownianSpan

theorem upperInc_affine_shift {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (h : Lag) (a : ℝ) :
    upperInc (fun t => W t+a*t) h = upperInc W h+a*(h:ℝ) := by
  have hWa : ContinuousOn (fun t => W t+a*t) timeUnit :=
    hW.add ((continuous_const.mul continuous_id).continuousOn)
  unfold upperInc
  apply le_antisymm
  · refine csSup_le (lagSamples_nonempty _ h) ?_
    rintro y ⟨s,hs,rfl⟩
    have hx := le_csSup (lagSamples_compact hW h).bddAbove
      (show W (s+(h:ℝ))-W s∈lagSamples W h from ⟨s,hs,rfl⟩)
    nlinarith only [hx]
  · obtain ⟨s,hs,hEq⟩ := (lagSamples_compact hW h).sSup_mem (lagSamples_nonempty W h)
    have hx := le_csSup (lagSamples_compact hWa h).bddAbove
      (show (W (s+(h:ℝ))+a*(s+(h:ℝ)))-(W s+a*s)∈lagSamples (fun t => W t+a*t) h
        from ⟨s,hs,rfl⟩)
    nlinarith only [hx,hEq]

theorem lowerInc_affine_shift {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (h : Lag) (a : ℝ) :
    lowerInc (fun t => W t+a*t) h = lowerInc W h+a*(h:ℝ) := by
  have hWa : ContinuousOn (fun t => W t+a*t) timeUnit :=
    hW.add ((continuous_const.mul continuous_id).continuousOn)
  unfold lowerInc
  apply le_antisymm
  · obtain ⟨s,hs,hEq⟩ := (lagSamples_compact hW h).sInf_mem (lagSamples_nonempty W h)
    have hx := csInf_le (lagSamples_compact hWa h).bddBelow
      (show (W (s+(h:ℝ))+a*(s+(h:ℝ)))-(W s+a*s)∈lagSamples (fun t => W t+a*t) h
        from ⟨s,hs,rfl⟩)
    nlinarith only [hx,hEq]
  · refine le_csInf (lagSamples_nonempty _ h) ?_
    rintro y ⟨s,hs,rfl⟩
    have hx := csInf_le (lagSamples_compact hW h).bddBelow
      (show W (s+(h:ℝ))-W s∈lagSamples W h from ⟨s,hs,rfl⟩)
    nlinarith only [hx]

noncomputable def gaussianCeiling := (Real.sqrt (2*Real.pi))⁻¹

theorem gaussian_interval_bound (a b : ℝ) (hab : a≤b) :
    gaussianReal 0 1 (Icc a b) ≤ ENNReal.ofReal ((b-a)*gaussianCeiling) := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hmono : (∫ x in Icc a b, gaussianPDFReal 0 1 x) ≤
      ∫ _ in Icc a b, gaussianCeiling := by
    refine integral_mono (integrable_gaussianPDFReal _ _).restrict (integrableOn_const ?_) ?_
    · exact isCompact_Icc.measure_lt_top.ne
    · intro x
      unfold gaussianPDFReal gaussianCeiling
      simp only [NNReal.coe_one,mul_one,sub_zero]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  apply hmono.trans_eq
  simp [integral_const,MeasureTheory.measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal
    (sub_nonneg.mpr hab),smul_eq_mul]

theorem standard_gaussian_affine_anticons (u : ℝ) {h ε : ℝ} (hh : 0<h) (hε : 0≤ε) :
    gaussianReal 0 1 {x | |u+h*x|≤ε} ≤
      ENNReal.ofReal ((2*ε/h)*gaussianCeiling) := by
  have heq : {x | |u+h*x|≤ε} = Icc ((-ε-u)/h) ((ε-u)/h) := by
    ext x
    change |u+h*x|≤ε ↔ ((-ε-u)/h≤x ∧ x≤(ε-u)/h)
    rw [abs_le,div_le_iff₀ hh,le_div_iff₀ hh]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  rw [heq]
  have hab : (-ε-u)/h ≤ (ε-u)/h := div_le_div_of_nonneg_right (by linarith) hh.le
  have h := gaussian_interval_bound _ _ hab
  convert h using 2
  ring

theorem product_gaussian_extremum_anticons {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω→ℝ) (hu : Measurable u)
    {h ε : ℝ} (hh : 0<h) (hε : 0≤ε) :
    (μ.prod (gaussianReal 0 1)) {x | |u x.1+h*x.2|≤ε} ≤
      ENNReal.ofReal ((2*ε/h)*gaussianCeiling) := by
  have hs : MeasurableSet {x : Ω×ℝ | |u x.1+h*x.2|≤ε} := by
    exact measurableSet_le (((hu.comp measurable_fst).add (measurable_snd.const_mul h)).abs)
      measurable_const
  rw [Measure.prod_apply hs]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((2*ε/h)*gaussianCeiling)) fun x => ?_).trans ?_
  · change gaussianReal 0 1 {y | |u x+h*y|≤ε} ≤ _
    exact standard_gaussian_affine_anticons (u x) hh hε
  · simp

end BrownianSpan
