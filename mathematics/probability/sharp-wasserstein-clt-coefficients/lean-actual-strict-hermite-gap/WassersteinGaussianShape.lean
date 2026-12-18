import WassersteinGaussianDerivs

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1100000

theorem inverse_gauss_first (x : ℝ) :
    invIntegral (fun u => iFreq u * gaussChar u) x =
      ((2*Real.pi*(-x*gaussianPDFReal 0 1 x):ℝ):ℂ) := by
  have h := invIntegral_freq_gaussian 0 (x := x)
  simp only [pow_zero,one_mul,zero_add,pow_one] at h
  rw [show invIntegral gaussChar = fun y => ((2*Real.pi*gaussianPDFReal 0 1 y:ℝ):ℂ) from
    funext standardGaussian_exact_inverse] at h
  have d : HasDerivAt (fun y => ((2*Real.pi*gaussianPDFReal 0 1 y:ℝ):ℂ))
      ((2*Real.pi*(-x*gaussianPDFReal 0 1 x):ℝ):ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((gaussian_pdf_deriv x).const_mul (2*Real.pi))
  exact h.unique d

theorem inverse_gauss_second (x : ℝ) :
    invIntegral (fun u => iFreq u ^ 2 * gaussChar u) x =
      ((2*Real.pi*((x^2-1)*gaussianPDFReal 0 1 x):ℝ):ℂ) := by
  have h := invIntegral_freq_gaussian 1 (x := x)
  norm_num only [pow_one,Nat.reduceAdd] at h
  rw [show invIntegral (fun u => iFreq u * gaussChar u) =
    fun y => ((2*Real.pi*(-y*gaussianPDFReal 0 1 y):ℝ):ℂ) from funext inverse_gauss_first] at h
  have H : HasDerivAt (fun y : ℝ => -y*gaussianPDFReal 0 1 y)
      ((x^2-1)*gaussianPDFReal 0 1 x) x := by
    convert ((hasDerivAt_id x).neg.mul (gaussian_pdf_deriv x)) using 1
    simp
    ring
  have d : HasDerivAt (fun y => ((2*Real.pi*(-y*gaussianPDFReal 0 1 y):ℝ):ℂ))
      ((2*Real.pi*((x^2-1)*gaussianPDFReal 0 1 x):ℝ):ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (H.const_mul (2*Real.pi))
  exact h.unique d

end HermiteGap
