import KleinGordonWienerSeriesProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped ENNReal NNReal
open Finset MeasureTheory intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem beta_integral_recurrence (i j : ℕ) :
    ((i:ℝ)+1)*(∫ t : ℝ in 0..1,t^i*(1-t)^(j+1)) =
      ((j:ℝ)+1)*(∫ t : ℝ in 0..1,t^(i+1)*(1-t)^j) := by
  let F : ℝ→ℝ := fun t=>t^(i+1)*(1-t)^(j+1)
  let G : ℝ→ℝ := fun t=>((i:ℝ)+1)*(t^i*(1-t)^(j+1))-((j:ℝ)+1)*(t^(i+1)*(1-t)^j)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have h1 := (hasDerivAt_id t).pow (i+1)
    have h2 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (j+1)
    have hh := h1.mul h2
    convert hh using 1
    simp [G,Pi.pow_apply,Pi.sub_apply,id, Nat.cast_succ]
    ring
  have hc : Continuous G := by unfold G;fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable 0 1)
  have hF0 : F 0=0 := by simp [F]
  have hF1 : F 1=0 := by simp [F]
  rw [hF0,hF1,sub_zero] at h
  have hA : IntervalIntegrable (fun t : ℝ=>((i:ℝ)+1)*(t^i*(1-t)^(j+1))) volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t : ℝ=>((j:ℝ)+1)*(t^(i+1)*(1-t)^j)) volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  change (∫ t : ℝ in 0..1, ((i:ℝ)+1)*(t^i*(1-t)^(j+1))-((j:ℝ)+1)*(t^(i+1)*(1-t)^j))=0 at h
  rw [intervalIntegral.integral_sub hA hB,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  exact sub_eq_zero.mp h

/-- Exact beta-factorial integral of the actual straight-segment monomial. -/
theorem beta_integral_nat (i j : ℕ) : (∫ t : ℝ in 0..1,t^i*(1-t)^j)=
    (i.factorial:ℝ)*(j.factorial:ℝ)/((i+j+1).factorial:ℝ) := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero,mul_one,add_zero,Nat.factorial_zero,Nat.cast_one]
    rw [integral_pow,Nat.factorial_succ]
    have hi : (i.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hi' : (i:ℝ)+1≠0 := by positivity
    push_cast
    simp only [one_pow,zero_pow (by omega : i+1≠0),sub_zero]
    field_simp
  | succ j ih =>
    have hh := beta_integral_recurrence i j
    rw [ih (i+1)] at hh
    have hi : (i:ℝ)+1≠0 := by positivity
    apply (mul_left_cancel₀ hi)
    rw [hh]
    rw [Nat.factorial_succ i,Nat.factorial_succ j,show i+(j+1)+1=i+1+j+1 by omega]
    push_cast
    ring

end KGActual

#print axioms KGActual.beta_integral_nat
