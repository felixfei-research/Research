import WassersteinExactInversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology FourierTransform
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1500000

def iFreq (u : ℝ) : ℂ := -((u:ℂ)*Complex.I)
def invIntegral (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ u : ℝ, inverseSite x u * f u
def freqDerivative (f : ℝ → ℂ) (u : ℝ) : ℂ := iFreq u * f u

theorem hasDerivAt_inverseSite (x u : ℝ) :
    HasDerivAt (inverseSite · u) (iFreq u * inverseSite x u) x := by
  have H : HasDerivAt (fun z : ℂ => Complex.exp (z*iFreq u))
      (iFreq u * Complex.exp ((x:ℂ)*iFreq u)) (x:ℂ) := by
    have h := (Complex.hasDerivAt_exp ((x:ℂ)*iFreq u)).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).mul_const (iFreq u))
    simpa [mul_comm] using h
  have e : (fun z : ℝ => inverseSite z u) = fun z : ℝ => Complex.exp ((z:ℂ)*iFreq u) := by
    funext z
    unfold inverseSite iFreq
    congr 1
    ring
  rw [e]
  have hx := congrFun e x
  rw [hx]
  exact H.comp_ofReal

theorem invIntegral_deriv (f : ℝ → ℂ) (hf : Integrable f volume)
    (hdf : Integrable (freqDerivative f) volume) (x : ℝ) :
    HasDerivAt (invIntegral f) (invIntegral (freqDerivative f) x) x := by
  let F (z u : ℝ) := inverseSite z u * f u
  let D (z u : ℝ) := inverseSite z u * freqDerivative f u
  change HasDerivAt (fun z => ∫ u, F z u) (∫ u, D x u) x
  have hC (z : ℝ) : Continuous (inverseSite z) := by unfold inverseSite; fun_prop
  have Fm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) volume :=
    Filter.Eventually.of_forall fun z => (hC z).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have Dm : AEStronglyMeasurable (D x) volume :=
    (hC x).aestronglyMeasurable.mul hdf.aestronglyMeasurable
  have hb : ∀ᵐ u ∂(volume : Measure ℝ), ∀ z ∈ Metric.ball x 1, ‖D z u‖ ≤ ‖freqDerivative f u‖ := by
    apply Filter.Eventually.of_forall
    intro u z _
    simp [D,norm_mul,norm_inverseSite]
  have hd : ∀ᵐ u ∂(volume : Measure ℝ), ∀ z ∈ Metric.ball x 1, HasDerivAt (F · u) (D z u) z := by
    apply Filter.Eventually.of_forall
    intro u z _
    have H := (hasDerivAt_inverseSite z u).mul_const (f u)
    have e : (iFreq u * inverseSite z u) * f u = D z u := by unfold D freqDerivative; ring
    rw [← e]
    exact H
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one Fm _ Dm hb hdf.norm hd).2
  refine hf.norm.mono' ((hC x).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun u => by simp [F,norm_mul,norm_inverseSite]

theorem invIntegral_tendsto_bot (f : ℝ → ℂ) :
    Tendsto (invIntegral f) atBot (𝓝 0) := by
  have hp : 0 < (2*Real.pi)⁻¹ := by positivity
  have H := (Real.zero_at_infty_fourierIntegral f).mono_left
    (atBot_le_cocompact : (atBot : Filter ℝ) ≤ Filter.cocompact ℝ)
  have hh := H.comp ((tendsto_mul_const_atBot_of_pos hp).mpr ((show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id)))
  convert hh using 1
  funext x
  rw [Function.comp_apply,Real.fourierIntegral_real_eq_integral_exp_smul]
  unfold invIntegral
  congr 1
  funext u
  rw [smul_eq_mul]
  congr 1
  unfold inverseSite
  congr 1
  push_cast
  have h : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  <;> ring

end HermiteGap
