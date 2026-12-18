import PeriodicFourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

open AddCircle MeasureTheory Set
open scoped ComplexConjugate Topology
noncomputable section
namespace VirasoroCritical

theorem actual_haar_fourier_hasDerivAt {T : ℝ} [Fact (0 < T)]
    (b bt : ℝ → C(AddCircle T, ℂ)) (hbt : Continuous bt)
    (h : ∀ x t, HasDerivAt (fun t => b t x) (bt t x) t)
    (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => fourierCoeff (b s) k) (fourierCoeff (bt t) k) t := by
  let F := fun s (x : AddCircle T) => fourier (-k) x * b s x
  let dF := fun s (x : AddCircle T) => fourier (-k) x * bt s x
  have hFc (s) : Continuous (F s) := (fourier (-k)).continuous.mul (b s).continuous
  have hDc (s) : Continuous (dF s) := (fourier (-k)).continuous.mul (bt s).continuous
  have hFi : Integrable (F t) haarAddCircle :=
    (hFc _).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  obtain ⟨ε, hε, hb⟩ := (Metric.continuousAt_iff.mp hbt.continuousAt) 1 zero_lt_one
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haarAddCircle (T := T)) (F := F) (F' := dF)
    (bound := fun _ => ‖bt t‖ + 1) hε
    (Filter.Eventually.of_forall fun s => (hFc s).aestronglyMeasurable)
    hFi (hDc t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs => by
      rw [show ‖dF s x‖ = ‖bt s x‖ by simp [dF]]
      apply (ContinuousMap.norm_coe_le_norm (bt s) x).trans
      have hdist := hb (show dist s t < ε from hs)
      have hnorm : ‖bt s - bt t‖ < 1 := by simpa [dist_eq_norm] using hdist
      have H := norm_add_le (bt s - bt t) (bt t)
      rw [sub_add_cancel] at H
      linarith)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x s _ => (h x s).const_mul _)
  simpa [fourierCoeff,smul_eq_mul,F,dF] using H.2

theorem normSq_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have hr : HasDerivAt (fun s => (f s).re) f'.re t := by
    simpa using (Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  have hi : HasDerivAt (fun s => (f s).im) f'.im t := by
    simpa using (Complex.imCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  convert (hr.mul hr).add (hi.mul hi) using 1
  · ext s
    simpa [Complex.normSq_apply] using (Complex.normSq_eq_norm_sq (f s)).symm
  · simp [Complex.mul_re]
    ring

set_option maxHeartbeats 1000000 in
/-- The genuine Fourier energy of a differentiable periodic profile. The
uniform summable bound in this layer is on products of actual coefficients;
it will subsequently be derived from smooth jets. -/
theorem actual_fourier_energy_derivative
    {T : ℝ} [Fact (0 < T)]
    (b bt : ℝ → C(AddCircle T, ℂ)) (hbt : Continuous bt)
    (h : ∀ x t, HasDerivAt (fun t => b t x) (bt t x) t)
    {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I) {t : ℝ} (ht : t ∈ I)
    (M : ℤ → ℝ) (hM : Summable M)
    (hbound : ∀ (k : ℤ) (s : ℝ), s ∈ I →
      2 * |(k:ℝ)| * ‖fourierCoeff (b s) k‖ * ‖fourierCoeff (bt s) k‖ ≤ M k)
    (h0 : Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (b t) k‖^2) :
    HasDerivAt
      (fun s => ∑' k : ℤ, |(k:ℝ)| * ‖fourierCoeff (b s) k‖^2)
      (∑' k : ℤ, 2 * |(k:ℝ)| * (conj (fourierCoeff (b t) k) * fourierCoeff (bt t) k).re) t := by
  apply hasDerivAt_tsum_of_isPreconnected hM ho hc _ _ ht h0 ht
  · intro k s hs
    convert (normSq_hasDerivAt (actual_haar_fourier_hasDerivAt b bt hbt h k s)).const_mul
      (|(k:ℝ)|) using 1
    ring
  · intro k s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |(k:ℝ)|)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
    rw [norm_mul, Complex.norm_conj]
    simpa only [mul_assoc] using hbound k s hs
#print axioms actual_haar_fourier_hasDerivAt
#print axioms actual_fourier_energy_derivative
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
/-- Differentiation of the full physical Fourier energy from actual
time/spatial jets. Only ordinary uniform second-jet bounds on the chart
are used, not an assumed bound on a Fourier series. -/
theorem actual_fourier_energy_from_jets
    (b bt bx bxx btx btxx : ℝ → C(AddCircle (2*Real.pi), ℂ))
    (hbt : Continuous bt)
    (htime : ∀ x t, HasDerivAt (fun t => b t x) (bt t x) t)
    (hbx : ∀ t (x:ℝ), HasDerivAt (fun y : ℝ => b t y) (bx t x) x)
    (hbxx : ∀ t (x:ℝ), HasDerivAt (fun y : ℝ => bx t y) (bxx t x) x)
    (hbtx : ∀ t (x:ℝ), HasDerivAt (fun y : ℝ => bt t y) (btx t x) x)
    (hbtxx : ∀ t (x:ℝ), HasDerivAt (fun y : ℝ => btx t y) (btxx t x) x)
    {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I) {t : ℝ} (ht : t ∈ I)
    {C D : ℝ} (hC : ∀ s ∈ I, ‖bxx s‖ ≤ C) (hD : ∀ s ∈ I, ‖btxx s‖ ≤ D) :
    HasDerivAt (fun s => ∑' k : ℤ, |(k:ℝ)| * ‖fourierCoeff (b s) k‖^2)
      (∑' k : ℤ, 2 * |(k:ℝ)| * (conj (fourierCoeff (b t) k) * fourierCoeff (bt t) k).re) t := by
  apply actual_fourier_energy_derivative b bt hbt htime ho hc ht
    _ (summable_pair_majorant C D)
  · intro k s hs
    exact periodic_pair_majorant _ _ _ _ _ _ (hbx s) (hbxx s) (hbtx s) (hbtxx s) (hC s hs) (hD s hs) k
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _
      (summable_pair_majorant C C)
    intro k
    have H := periodic_pair_majorant _ _ _ _ _ _ (hbx t) (hbxx t) (hbx t) (hbxx t) (hC t ht) (hC t ht) k
    have H0 : 0 ≤ |(k:ℝ)| * ‖fourierCoeff (b t) k‖ ^ 2 := by positivity
    calc
      |(k:ℝ)| * ‖fourierCoeff (b t) k‖ ^ 2 ≤ 2 * |(k:ℝ)| * ‖fourierCoeff (b t) k‖ * ‖fourierCoeff (b t) k‖ := by nlinarith only [H0]
      _ ≤ _ := H
#print axioms actual_fourier_energy_from_jets
end VirasoroCritical
end
