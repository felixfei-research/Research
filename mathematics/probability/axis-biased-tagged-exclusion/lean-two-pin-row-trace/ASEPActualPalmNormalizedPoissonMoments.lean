import ASEPActualPalmArrowSecondDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmPoissonFirstMoment (x:ℝ):
    (∑'n:ℕ,(x^n/(n.factorial:ℝ))*(n:ℝ))=x*Real.exp x:=by
  have hs:=Real.summable_pow_div_factorial x
  have he:∀n:ℕ,(x^(n+1)/((n+1).factorial:ℝ))*((n+1:ℕ):ℝ)=x*(x^n/(n.factorial:ℝ)):=by
    intro n
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
  have hsum:Summable (fun n:ℕ=>(x^n/(n.factorial:ℝ))*(n:ℝ)):=by
    apply (summable_nat_add_iff 1).mp
    simpa only [he] using hs.mul_left x
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero,mul_zero,zero_add,he,tsum_mul_left]
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem actualPalmPoissonSecondFactorialMoment (x:ℝ):
    (∑'n:ℕ,(x^n/(n.factorial:ℝ))*((n:ℝ)*((n:ℝ)-1)/2))=x^2/2*Real.exp x:=by
  have hs:=Real.summable_pow_div_factorial x
  have he:∀n:ℕ,(x^(n+2)/((n+2).factorial:ℝ))*(((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)/2)=
      (x^2/2)*(x^n/(n.factorial:ℝ)):=by
    intro n
    rw [pow_add,show n+2=n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,show n+1+1=n+2 by omega]
    push_cast
    have h1:(n:ℝ)+1≠0:=by positivity
    have h2:(n:ℝ)+2≠0:=by positivity
    field_simp
    ring
  have hsum:Summable (fun n:ℕ=>(x^n/(n.factorial:ℝ))*((n:ℝ)*((n:ℝ)-1)/2)):=by
    apply (summable_nat_add_iff 2).mp
    simpa only [he] using hs.mul_left (x^2/2)
  rw [←hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add,zero_div,zero_pow,
    Nat.cast_one,sub_self,one_mul,he,tsum_mul_left]
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

#print axioms actualPalmPoissonFirstMoment
#print axioms actualPalmPoissonSecondFactorialMoment
end
end ASEPTwoPin
