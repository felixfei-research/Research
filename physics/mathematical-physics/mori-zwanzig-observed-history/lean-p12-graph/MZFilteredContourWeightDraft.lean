import MZFilteredL2ResponseDraft
import MZStripContourDraft
import MZVectorFourierIntegralDraft

open MeasureTheory Set Filter Matrix
open scoped FourierTransform ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I

def weightedHalf (a : ℝ) (r : ℝ → E) : ℝ → E :=
  (Ioi (0:ℝ)).indicator (fun t => Real.exp (-a*t) • r t)

theorem weightedHalf_integrable (a b B : ℝ) (hab : b<a) 
    (r : ℝ → E) (hr : Continuous r) (h : ∀ t, ‖r t‖≤B*Real.exp (b*t)) :
    Integrable (weightedHalf a r) volume ∧ MemLp (weightedHalf a r) 2 volume := by
  let f := weightedHalf a r
  have hmeas : AEStronglyMeasurable f (volume : Measure ℝ) :=
    (((continuous_const.mul continuous_id).rexp.smul hr).stronglyMeasurable.indicator measurableSet_Ioi).aestronglyMeasurable
  have hb' (t : ℝ) : ‖f t‖ ≤ (Ioi (0:ℝ)).indicator (fun t => B*Real.exp ((b-a)*t)) t := by
    by_cases ht : t ∈ Ioi (0:ℝ)
    · simp only [f,weightedHalf,indicator_of_mem ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-a*t)*(B*Real.exp (b*t)) := mul_le_mul_of_nonneg_left (h t) (by positivity)
        _ = _ := by rw [show (b-a)*t = -a*t+b*t by ring, Real.exp_add]; ring
    · have hn : t ∉ Ioi (0:ℝ) := ht
      simp [f,weightedHalf,indicator_of_notMem hn]
  have he (k : ℝ) (hk : k<0) : Integrable ((Ioi (0:ℝ)).indicator (fun t => Real.exp (k*t))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi hk 0)
  constructor
  · apply ((he (b-a) (sub_neg.mpr hab)).const_mul B).mono' hmeas
    filter_upwards [] with t
    by_cases ht : t ∈ Ioi (0:ℝ)
    · simpa only [indicator_of_mem ht] using hb' t
    · simpa only [indicator_of_notMem ht, mul_zero] using hb' t
  · apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    apply ((he (2*(b-a)) (by linarith)).const_mul (B^2)).mono' (hmeas.norm.pow 2)
    filter_upwards [] with t
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hb' t) 2
    by_cases ht : t ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem ht, mul_pow, ← Real.exp_nat_mul] at hp
      change |‖f t‖^2| ≤ _
      rw [indicator_of_mem ht, abs_of_nonneg (sq_nonneg _)]
      convert hp using 3; ring
    · change |‖f t‖^2| ≤ B^2 * _
      simp [f, weightedHalf, indicator_of_notMem ht]

theorem weightedHalf_fourier_eq_vectorLaplace (a ξ : ℝ) (r : ℝ → E) :
    𝓕 (weightedHalf a r) ξ = vectorLaplace r (linePoint a ξ) := by
  rw [Real.fourierIntegral_eq', vectorLaplace, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioi (0:ℝ)
  · rw [weightedHalf,indicator_of_mem ht,indicator_of_mem ht, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    simp [linePoint]
    ring
  · rw [weightedHalf,indicator_of_notMem ht,indicator_of_notMem ht,smul_zero]

#print axioms weightedHalf_integrable
#print axioms weightedHalf_fourier_eq_vectorLaplace
end MZResidue
