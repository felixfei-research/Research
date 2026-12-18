import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
namespace ZwartEmpty

variable {Path : Type*} [MeasurableSpace Path]

/-- The conditional marked configuration laws `κ n` are the same under both
rates: given n arrivals they include the ordered uniform times and all marks. -/
noncomputable def markedLaw (a : ℝ≥0) (κ : ℕ→Measure Path) : Measure Path :=
  Measure.sum (fun n=>ENNReal.ofReal (poissonPMFReal a n) • κ n)

noncomputable def likelihoodAt (a q : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp ((q:ℝ)-a)*((a:ℝ)/q)^n

theorem likelihood_nonneg (a q : ℝ≥0) (n : ℕ) :
    0≤likelihoodAt a q n := by unfold likelihoodAt; positivity

theorem likelihood_pmf_first (a q : ℝ≥0) (hq : 0<q) (n : ℕ) :
    poissonPMFReal q n*likelihoodAt a q n=poissonPMFReal a n := by
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  unfold poissonPMFReal likelihoodAt
  rw [div_pow]
  have H : Real.exp (-((q:ℝ)))*Real.exp ((q:ℝ)-a)=Real.exp (-((a:ℝ))) := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-((q:ℝ)))*Real.exp ((q:ℝ)-a))*((a:ℝ)^n/(n.factorial:ℝ)) := by
      field_simp [hq0]
    _ = _ := by rw [H]; ring

theorem likelihood_pmf_square (a q : ℝ≥0) (hq : 0<q) (n : ℕ) :
    poissonPMFReal q n*(likelihoodAt a q n)^2 =
      Real.exp (((a:ℝ)-q)^2/q)*poissonPMFReal (a^2/q) n := by
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  unfold likelihoodAt poissonPMFReal
  push_cast
  rw [div_pow, mul_pow, ←Real.exp_nat_mul]
  push_cast
  have he : Real.exp (-(q:ℝ))*Real.exp (2*((q:ℝ)-a)) =
      Real.exp (((a:ℝ)-q)^2/q)*Real.exp (-((a:ℝ)^2/q)) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    field_simp [hq0] <;> ring
  rw [div_pow]
  calc
    _= (Real.exp (-(q:ℝ))*Real.exp (2*((q:ℝ)-a)))*(((a:ℝ)^2)^n / ((q:ℝ)^n*(n.factorial:ℝ))) := by
      rw [pow_right_comm (a:ℝ) n 2, pow_two ((q:ℝ)^n)]
      field_simp [hq0]
    _ = _ := by rw [he]; ring

theorem poisson_weights_sum_one (q : ℝ≥0) :
    (∑' n,ENNReal.ofReal (poissonPMFReal q n))=1 := by
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>poissonPMFReal_nonneg) (poissonPMFRealSum q).summable,
    (poissonPMFRealSum q).tsum_eq,ENNReal.ofReal_one]

theorem markedLaw_probability (a : ℝ≥0) (κ : ℕ→Measure Path)
    (hκ : ∀ n, IsProbabilityMeasure (κ n)) : IsProbabilityMeasure (markedLaw a κ) := by
  constructor
  unfold markedLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,(hκ _).measure_univ,mul_one]
  exact poisson_weights_sum_one a

theorem markedLaw_change_of_rate (a q : ℝ≥0) (hq : 0<q)
    (κ : ℕ→Measure Path) (count : Path→ℕ) (hc : ∀ n,∀ᵐ p ∂κ n,count p=n) :
    (markedLaw q κ).withDensity (fun p=>ENNReal.ofReal (likelihoodAt a q (count p)))=markedLaw a κ := by
  ext s hs
  rw [withDensity_apply _ hs,markedLaw,Measure.restrict_sum _ hs,lintegral_sum_measure,markedLaw,Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  rw [Measure.restrict_smul,lintegral_smul_measure]
  have hes : ∀ᵐ p ∂(κ n).restrict s,count p=n := ae_mono Measure.restrict_le_self (hc n)
  have he : ∀ᵐ p ∂(κ n).restrict s,
      ENNReal.ofReal (likelihoodAt a q (count p))=ENNReal.ofReal (likelihoodAt a q n) :=
    hes.mono fun p hp=>by rw [hp]
  rw [lintegral_congr_ae he,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Measure.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc,
    ←ENNReal.ofReal_mul poissonPMFReal_nonneg,likelihood_pmf_first a q hq n]

theorem markedLaw_second_moment (a q : ℝ≥0) (hq : 0<q)
    (κ : ℕ→Measure Path) (hκ : ∀ n, IsProbabilityMeasure (κ n))
    (count : Path→ℕ) (hc : ∀ n,∀ᵐ p ∂κ n,count p=n) :
    (∫⁻ p, (ENNReal.ofReal (likelihoodAt a q (count p)))^2 ∂markedLaw q κ) =
      ENNReal.ofReal (Real.exp (((a:ℝ)-q)^2/q)) := by
  unfold markedLaw
  rw [lintegral_sum_measure]
  have hh (n : ℕ) : (∫⁻ p, (ENNReal.ofReal (likelihoodAt a q (count p)))^2
        ∂(ENNReal.ofReal (poissonPMFReal q n) • κ n)) =
      ENNReal.ofReal (Real.exp (((a:ℝ)-q)^2/q))*
        ENNReal.ofReal (poissonPMFReal (a^2/q) n) := by
    rw [lintegral_smul_measure]
    have he : ∀ᵐ p ∂κ n, (ENNReal.ofReal (likelihoodAt a q (count p)))^2 =
        (ENNReal.ofReal (likelihoodAt a q n))^2 := (hc n).mono fun p hp=>by rw [hp]
    rw [lintegral_congr_ae he,lintegral_const,(hκ n).measure_univ,mul_one,smul_eq_mul,
      ←ENNReal.ofReal_pow (likelihood_nonneg a q n),←ENNReal.ofReal_mul poissonPMFReal_nonneg,
      likelihood_pmf_square a q hq n,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hh]
  rw [ENNReal.tsum_mul_left,poisson_weights_sum_one,mul_one]

end ZwartEmpty
