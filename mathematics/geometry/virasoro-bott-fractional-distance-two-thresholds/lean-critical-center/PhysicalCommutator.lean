import ActualTransport
import SignedTransport

open AddCircle MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem conjugate_haar_coeff_of_real (u : C(AddCircle (2*Real.pi),ℂ))
    (hu : ∀ t, conj (u t) = u t) (k : ℤ) :
    fourierCoeff u (-k) = conj (fourierCoeff u k) := by
  unfold fourierCoeff
  rw [← integral_conj]
  simp_rw [smul_eq_mul,map_mul,hu,← fourier_neg]

theorem actual_critical_transport (u b b' b'' b''' : C(AddCircle (2*Real.pi),ℂ))
    (hreal : ∀ x, conj (u x) = u x)
    (hb : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b y) (b' x) x)
    (hb' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b' y) (b'' x) x)
    (hb'' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b'' y) (b''' x) x)
    (hu₂ : Summable fun n : ℤ => |(n:ℝ)|^3 * ‖fourierCoeff u n‖^2)
    (hb₂ : Summable fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff b n‖^2) :
    |∑' k : ℤ, (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) *
      fourierCoeff (u*b' : C(AddCircle (2*Real.pi),ℂ)) k).re| ≤
      Real.sqrt (∑' n : ℤ, |(n:ℝ)|^3 * ‖fourierCoeff u n‖^2) *
        (∑' n : ℤ, |(n:ℝ)| * ‖fourierCoeff b n‖^2) := by
  have hUb (n : ℤ) : ‖fourierCoeff u n‖ ≤ ‖u‖ := by
    unfold fourierCoeff
    have H := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2*Real.pi))
      (f := fun x : AddCircle (2*Real.pi) => fourier (-n) x • u x) (C := ‖u‖)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul, show ‖fourier (-n) x‖ = 1 by simp, one_mul]
        exact ContinuousMap.norm_coe_le_norm u x)
    simpa using H
  have hwb := (haar_fourier_summable_of_two_derivatives b' b'' b''' hb' hb'').norm
  have hw : Summable fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff b n‖ := by
    refine hwb.congr fun n => ?_
    rw [haar_fourier_periodic_derivative b b' hb b'.continuous]
    simp [norm_mul]
  have ha := transport_abs_summable (fourierCoeff u) (fourierCoeff b) ‖u‖ (norm_nonneg _) hUb hw
  obtain ⟨hs,he⟩ := infinite_transport_symmetrization (fourierCoeff u) (fourierCoeff b)
    (conjugate_haar_coeff_of_real u hreal) ha
  rw [physical_transport_double_series u b b' b'' b''' hb hb' hb'' ha,he]
  exact full_signed_critical_commutator _ _ (conjugate_haar_coeff_of_real u hreal) hs hu₂ hb₂
#print axioms actual_critical_transport
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
open scoped ComplexConjugate

theorem actual_critical_forcing
    (u u' b : C(AddCircle (2*Real.pi),ℂ))
    (hu' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u y) (u' x) x)
    (hu₂ : Summable fun n : ℤ => |(n:ℝ)|^3 * ‖fourierCoeff u n‖^2)
    (hb₂ : Summable fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff b n‖^2) :
    let F := fun k : ℤ => (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) *
      fourierCoeff u' k).re
    Summable F ∧ |∑' k : ℤ, F k| ≤
      Real.sqrt (∑' n : ℤ, |(n:ℝ)|^3 * ‖fourierCoeff u n‖^2) *
      Real.sqrt (∑' n : ℤ, |(n:ℝ)| * ‖fourierCoeff b n‖^2) := by
  dsimp only
  let F := fun k : ℤ => (Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) *
      fourierCoeff u' k).re
  let a := fun k : ℤ => |(k:ℝ)| * Real.sqrt |(k:ℝ)| * ‖fourierCoeff u k‖
  let c := fun k : ℤ => Real.sqrt |(k:ℝ)| * ‖fourierCoeff b k‖
  have ha (i : ℤ) : a i ^ 2 = |(i:ℝ)| ^ 3 * ‖fourierCoeff u i‖ ^ 2 := by
    dsimp [a]; rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  have hc (i : ℤ) : c i ^ 2 = |(i:ℝ)| * ‖fourierCoeff b i‖ ^ 2 := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  rw [← funext ha] at hu₂
  rw [← funext hc] at hb₂
  obtain ⟨hs,hcs⟩ := infinite_cs_nonneg a c (fun k=>by dsimp [a]; positivity)
    (fun k=>by dsimp [c]; positivity) hu₂ hb₂
  have hh (k : ℤ) : ‖F k‖ ≤ a k * c k := by
    change ‖(Complex.ofReal |(k:ℝ)| * conj (fourierCoeff b k) * fourierCoeff u' k).re‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [haar_fourier_periodic_derivative u u' hu' u'.continuous]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, Complex.norm_conj,
      Complex.norm_I, Complex.norm_intCast, mul_one]
    dsimp [a,c]
    have hs : Real.sqrt |(k:ℝ)| * Real.sqrt |(k:ℝ)| = |(k:ℝ)| := Real.mul_self_sqrt (abs_nonneg _)
    apply le_of_eq
    calc
      _ = (|(k:ℝ)| * (Real.sqrt |(k:ℝ)| * Real.sqrt |(k:ℝ)|)) *
        (‖fourierCoeff u k‖ * ‖fourierCoeff b k‖) := by rw [hs]; ring
      _ = _ := by ring
  have hFn : Summable (fun k => ‖F k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hs
  refine ⟨hFn.of_norm,?_⟩
  change |∑' k, F k| ≤ _
  rw [← Real.norm_eq_abs]
  simp_rw [← ha, ← hc]
  exact (norm_tsum_le_tsum_norm hFn).trans ((hFn.tsum_le_tsum hh hs).trans hcs)
#print axioms actual_critical_forcing
end VirasoroCritical
end
