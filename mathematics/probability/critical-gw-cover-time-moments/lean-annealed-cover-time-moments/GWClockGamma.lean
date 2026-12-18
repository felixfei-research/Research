import GWAnnealedStep
import Mathlib.Probability.Distributions.Gamma

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def gammaRatio (m q : ℕ) : ℝ := Real.Gamma ((m+q:ℕ):ℝ)/Real.Gamma m

theorem gammaRatio_nonneg (m q : ℕ) (hm : 0<m) : 0≤gammaRatio m q := by
  exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos (by positivity)).le

theorem gammaRatio_prod (m q : ℕ) (hm : 0<m) :
    gammaRatio m q = ∏ j ∈ range q, ((m+j:ℕ):ℝ) := by
  induction q with
  | zero =>
    have hg : Real.Gamma m≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    simp [gammaRatio,hg]
  | succ q ih =>
    have hp : 0<((m+q:ℕ):ℝ) := by positivity
    rw [Finset.prod_range_succ,←ih,gammaRatio,gammaRatio,show m+(q+1)=m+q+1 by omega]
    push_cast
    rw [Real.Gamma_add_one (show (m:ℝ)+(q:ℝ)≠0 by push_cast at hp; exact hp.ne')]
    ring

theorem gammaRatio_le (m q : ℕ) (hm : 0<m) :
    gammaRatio m q ≤ ((q+1:ℕ):ℝ)^q*(m:ℝ)^q := by
  rw [gammaRatio_prod m q hm,←mul_pow]
  calc
    _ ≤ ∏ j ∈ range q, (((q+1:ℕ):ℝ)*(m:ℝ)) := by
      refine Finset.prod_le_prod (fun _ _=>by positivity) fun j hj=>?_
      exact_mod_cast (show m+j≤(q+1)*m by
        rw [Nat.add_mul,one_mul,add_comm (q*m)]
        have hs : j≤q := (Finset.mem_range.mp hj).le
        have ht : q≤q*m := by exact Nat.le_mul_of_pos_right q hm
        omega)
    _ = _ := by simp


def clockLaw (s : ℝ) (m : ℕ) : Measure ℝ≥0 :=
  if m=0 then Measure.dirac 0 else
    Measure.map (fun x : ℝ=>Real.toNNReal (x/s)) (gammaMeasure (m:ℝ) 1)

theorem clockLaw_isProbability (s : ℝ) (m : ℕ) : IsProbabilityMeasure (clockLaw s m) := by
  unfold clockLaw
  split
  · infer_instance
  · haveI := isProbabilityMeasure_gammaMeasure (show 0<(m:ℝ) by positivity) (show (0:ℝ)<1 by norm_num)
    exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem clock_gamma_moment (s : ℝ) (hs : 0<s) (m q : ℕ) (hm : 0<m) :
    (∫⁻ x : ℝ≥0, (x:ℝ≥0∞)^q ∂clockLaw s m)=ENNReal.ofReal (gammaRatio m q/s^q) := by
  rw [clockLaw,if_neg hm.ne',lintegral_map (by fun_prop) (by fun_prop)]
  unfold gammaMeasure
  have hpdf0 : Measurable (gammaPDF (m:ℝ) 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf0 (by fun_prop)]
  have he (x : ℝ) :
      gammaPDF (m:ℝ) 1 x * (Real.toNNReal (x/s):ℝ≥0∞)^q =
        ENNReal.ofReal (gammaRatio m q/s^q)*gammaPDF ((m+q:ℕ):ℝ) 1 x := by
    by_cases hx : 0≤x
    · have hh : 0≤x/s := div_nonneg hx hs.le
      rw [gammaPDF_of_nonneg hx,gammaPDF_of_nonneg hx]
      have hco : (Real.toNNReal (x/s):ℝ≥0∞)^q=ENNReal.ofReal ((x/s)^q) := by
        rw [ENNReal.ofReal_pow hh]; rfl
      rw [hco,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul
        (div_nonneg (gammaRatio_nonneg m q hm) (by positivity))]
      congr 1
      unfold gammaRatio
      have hmP : 0<Real.Gamma m := Real.Gamma_pos_of_pos (by positivity)
      have hqP : 0<Real.Gamma ((m+q:ℕ):ℝ) := Real.Gamma_pos_of_pos (by positivity)
      have hqm : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
      have hqq : ((m+q-1:ℕ):ℝ)=((m+q:ℕ):ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
      rw [←hqm,←hqq]
      simp only [Real.rpow_natCast]
      have hE : m+q-1=(m-1)+q := by omega
      rw [hE,pow_add]
      simp only [Real.one_rpow,one_mul,div_pow]
      field_simp [hmP.ne',hqP.ne',hs.ne'] <;> ring
    · rw [gammaPDF_of_neg (lt_of_not_ge hx),gammaPDF_of_neg (lt_of_not_ge hx),zero_mul,mul_zero]
  have hsE : (∫⁻ a : ℝ, gammaPDF (m:ℝ) 1 a * (Real.toNNReal (a/s):ℝ≥0∞)^q) =
      ∫⁻ a : ℝ, ENNReal.ofReal (gammaRatio m q/s^q)*gammaPDF ((m+q:ℕ):ℝ) 1 a :=
    lintegral_congr he
  change (∫⁻ a : ℝ, gammaPDF (m:ℝ) 1 a * (Real.toNNReal (a/s):ℝ≥0∞)^q) = _
  rw [hsE]
  have hpdf : AEMeasurable (gammaPDF ((m+q:ℕ):ℝ) 1) volume :=
    (ProbabilityTheory.measurable_gammaPDFReal ((m+q:ℕ):ℝ) 1).ennreal_ofReal.aemeasurable
  rw [lintegral_const_mul'' _ hpdf,lintegral_gammaPDF_eq_one (by positivity) (by norm_num),mul_one]

theorem clock_moment_le (s : ℝ) (hs : 0<s) (m q : ℕ) (hq : 0<q) :
    (∫⁻ x : ℝ≥0, (x:ℝ≥0∞)^q ∂clockLaw s m) ≤
      ENNReal.ofReal (((q+1:ℕ):ℝ)^q)*ENNReal.ofReal (((m:ℝ)/s)^q) := by
  by_cases hm : m=0
  · subst m
    rw [clockLaw,if_pos rfl,lintegral_dirac]
    simp [hq.ne']
  · rw [clock_gamma_moment s hs m q (Nat.pos_of_ne_zero hm),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_pow]
    exact (div_le_div_of_nonneg_right (gammaRatio_le m q (Nat.pos_of_ne_zero hm)) (by positivity)).trans_eq (by ring)

#print axioms clock_gamma_moment
#print axioms clock_moment_le
end GWCover
