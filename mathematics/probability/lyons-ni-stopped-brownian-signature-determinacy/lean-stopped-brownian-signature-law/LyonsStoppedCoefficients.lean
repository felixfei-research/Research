import LyonsRealStrip
import LyonsLawDetermination
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace LyonsTransport
variable {d : ℕ}

theorem measurable_state_word (w : List (Fin d)) :
    Measurable (fun q : SignatureState d => q.val w) :=
  (measurable_pi_apply w).comp measurable_subtype_coe

theorem matrixDev_state_measurable {k : ℕ} (B : Fin d→Mat k)
    (a b : Fin (k+1)) (z : ℂ) :
    Measurable (fun q : SignatureState d => matrixDev B a b q.val z) := by
  let F (n : ℕ) (q : SignatureState d) : ℂ := matrixCoeff B a b q.val n * z^n
  have m (n : ℕ) : Measurable (F n) := by
    unfold F matrixCoeff
    apply Measurable.mul_const
    apply Finset.measurable_sum
    intro w _
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_state_word (List.ofFn w)))
  refine measurable_of_tendsto_metrizable
    (f := fun N q => ∑ n∈Finset.range N, F n q)
    (fun N => Finset.measurable_sum _ (fun n _ => m n)) (tendsto_pi_nhds.mpr ?_)
  intro q
  have hq := (entireProjective_iff q.val).mp q.property.1
  have hs : Summable (fun n => ‖F n q‖) := by
    simpa [F,norm_mul,norm_pow] using
      matrix_coeff_summable B a b q.val hq ⟨‖z‖,norm_nonneg _⟩
  exact hs.of_norm.hasSum.tendsto_sum_nat

theorem measurable_iteratedDeriv_parameter {X : Type*} [MeasurableSpace X]
    (f : X→ℂ→ℂ) (fm : ∀ z, Measurable (fun q => f q z))
    (hf : ∀ q z, AnalyticAt ℂ (f q) z) (n : ℕ) (z : ℂ) :
    Measurable (fun q => iteratedDeriv n (f q) z) := by
  induction n generalizing z with
  | zero => simpa only [iteratedDeriv_zero] using fm z
  | succ n ih =>
    let h (j : ℕ) : ℂ := ((1/((j:ℝ)+1):ℝ):ℂ)
    have h0 : Tendsto h atTop (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,.of_forall fun j => ?_⟩
      · simpa [h,Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      · change h j ≠ 0
        change (↑(1/((j:ℝ)+1)) : ℂ) ≠ 0
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    refine measurable_of_tendsto_metrizable
      (f:=fun j q => (h j)⁻¹ * (iteratedDeriv n (f q) (z+h j)-iteratedDeriv n (f q) z))
      (fun j=>measurable_const.mul ((ih _).sub (ih _))) (tendsto_pi_nhds.mpr ?_)
    intro q
    have ha (n : ℕ) (z : ℂ) : AnalyticAt ℂ (iteratedDeriv n (f q)) z := by
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using hf q z
      | succ n hn => rw [iteratedDeriv_succ]; exact hn.deriv
    simpa only [iteratedDeriv_succ,smul_eq_mul,Function.comp_apply] using
      (((ha n z).differentiableAt.hasDerivAt).tendsto_slope_zero.comp h0)

def stateRadialCoeff {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1)) (x : ℝ) (n : ℕ)
    (q : SignatureState d) : ℂ :=
  radialTaylorCoeff (matrixDev B a b q.val) x n

theorem stateRadialCoeff_measurable {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1)) (x : ℝ) (n : ℕ) :
    Measurable (stateRadialCoeff B a b x n) := by
  apply measurable_const.mul
  exact measurable_iteratedDeriv_parameter (fun q : SignatureState d => matrixDev B a b q.val)
    (matrixDev_state_measurable B a b) (fun q z =>
      entire_matrixDev B a b q.val ((entireProjective_iff q.val).mp q.property.1) z) n (x:ℂ)

theorem state_strip_from_pushforward_coefficients {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω→SignatureState d) (hS : Measurable S)
    [IsProbabilityMeasure (P.map S)] {k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1))
    (R : ℝ) (hR : 0<R) (M : ℝ) (hM : 0≤M)
    (hc : ∀ x n, MemLp (fun ω => stateRadialCoeff B a b x n (S ω)) 2 P)
    (hbd : ∀ x n, eLpNorm (fun ω => stateRadialCoeff B a b x n (S ω)) 2 P ≤
      ENNReal.ofReal (M*(R⁻¹)^n)) :
    ∃ F : ℂ→L2 (SignatureState d) (P.map S),
      AnalyticOnNhd ℂ F (horizontalStrip (R/2)) ∧
      ∀ z∈horizontalStrip (R/2), (fun q => F z q) =ᵐ[P.map S] fun q => matrixDev B a b q.val z := by
  have H (x : ℝ) (n : ℕ) : MemLp (stateRadialCoeff B a b x n) 2 (P.map S) := by
    apply (memLp_map_measure_iff (stateRadialCoeff_measurable B a b x n).aestronglyMeasurable hS.aemeasurable).mpr
    exact hc x n
  let p := fun x n => (H x n).toLp (stateRadialCoeff B a b x n)
  refine l2_strip_from_radial_coefficients
    (fun q : SignatureState d => matrixDev B a b q.val) (fun q z =>
      (entire_matrixDev B a b q.val ((entireProjective_iff q.val).mp q.property.1) z).differentiableAt)
    R hR M hM p (fun x n => (H x n).coeFn_toLp) ?_
  intro x n
  rw [show p x n = (H x n).toLp (stateRadialCoeff B a b x n) from rfl, Lp.norm_toLp,
    eLpNorm_map_measure (stateRadialCoeff_measurable B a b x n).aestronglyMeasurable hS.aemeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd x n)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end LyonsTransport
