import GWCoverMomentTheorem

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory Filter Topology
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

theorem clock_moment_integrable (s : ℝ) (hs : 0<s) (m q : ℕ) (hm : 0<m) :
    Integrable (fun x : ℝ≥0 => (x:ℝ)^q) (clockLaw s m) := by
  have hf : AEMeasurable (fun x : ℝ≥0 => (x:ℝ≥0∞)^q) (clockLaw s m) := by fun_prop
  have hnt : (∫⁻ x : ℝ≥0, (x:ℝ≥0∞)^q ∂clockLaw s m) ≠ ⊤ := by
    rw [clock_gamma_moment s hs m q hm]
    exact ENNReal.ofReal_ne_top
  convert integrable_toReal_of_lintegral_ne_top hf hnt using 1

theorem clock_moment_integral (s : ℝ) (hs : 0<s) (m q : ℕ) (hm : 0<m) :
    (∫ x : ℝ≥0, (x:ℝ)^q ∂clockLaw s m)=gammaRatio m q/s^q := by
  have hf : AEMeasurable (fun x : ℝ≥0 => (x:ℝ≥0∞)^q) (clockLaw s m) := by fun_prop
  have hh := integral_toReal hf (Filter.Eventually.of_forall fun x=>ENNReal.pow_lt_top ENNReal.coe_lt_top)
  rw [clock_gamma_moment s hs m q hm,ENNReal.toReal_ofReal (div_nonneg (gammaRatio_nonneg m q hm) (by positivity))] at hh
  simpa using hh

theorem clock_centered_second (s : ℝ) (hs : 0<s) (m : ℕ) :
    (∫⁻ x : ℝ≥0, ENNReal.ofReal (((x:ℝ)-(m:ℝ)/s)^2) ∂clockLaw s m) =
      ENNReal.ofReal ((m:ℝ)/s^2) := by
  by_cases hm : m=0
  · subst m
    rw [clockLaw,if_pos rfl,lintegral_dirac]
    simp
  have hm' : 0<m := Nat.pos_of_ne_zero hm
  letI := clockLaw_isProbability s m
  let a : ℝ := (m:ℝ)/s
  have h1 : Integrable (fun x : ℝ≥0 => (x:ℝ)) (clockLaw s m) := by
    simpa using clock_moment_integrable s hs m 1 hm'
  have h2 := clock_moment_integrable s hs m 2 hm'
  have hL : Integrable (fun x : ℝ≥0 => 2*a*(x:ℝ)) (clockLaw s m) := h1.const_mul _
  have hC : Integrable (fun _ : ℝ≥0 => a^2) (clockLaw s m) := integrable_const _
  have hE : (fun x : ℝ≥0 => ((x:ℝ)-a)^2) =
      fun x : ℝ≥0 => (x:ℝ)^2-2*a*(x:ℝ)+a^2 := by ext x; ring
  have hF : Integrable (fun x : ℝ≥0 => ((x:ℝ)-a)^2) (clockLaw s m) := by
    rw [hE]
    exact (h2.sub hL).add hC
  change (∫⁻ x : ℝ≥0, ENNReal.ofReal (((x:ℝ)-a)^2) ∂clockLaw s m) = _
  rw [←ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall fun _=>sq_nonneg _)]
  congr 1
  rw [hE]
  have hEq : (∫ x : ℝ≥0, (x:ℝ)^2-2*a*(x:ℝ)+a^2 ∂clockLaw s m) =
      (∫ x : ℝ≥0, (x:ℝ)^2 ∂clockLaw s m) - (∫ x : ℝ≥0, 2*a*(x:ℝ) ∂clockLaw s m) +
      ∫ _ : ℝ≥0, a^2 ∂clockLaw s m := by
    convert (integral_add (h2.sub hL) hC).trans (congrArg (fun z => z + ∫ _ : ℝ≥0, a^2 ∂clockLaw s m) (integral_sub h2 hL)) using 1
  rw [hEq,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,clock_moment_integral s hs m 2 hm']
  have hfirst : (∫ x : ℝ≥0,(x:ℝ) ∂clockLaw s m)=gammaRatio m 1/s := by
    simpa using clock_moment_integral s hs m 1 hm'
  rw [hfirst,gammaRatio_prod m 1 hm',gammaRatio_prod m 2 hm']
  simp [Finset.prod_range_succ,a]
  field_simp [hs.ne'] <;> ring

#print axioms clock_centered_second
end GWCover
