import ASEPActualPalmNormalizedPoissonMoments
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmPoissonFirstMomentSummable (x:ℝ):
    Summable (fun n:ℕ=>(x^n/(n.factorial:ℝ))*(n:ℝ)):=by
  apply (summable_nat_add_iff 1).mp
  have he:∀n:ℕ,(x^(n+1)/((n+1).factorial:ℝ))*((n+1:ℕ):ℝ)=x*(x^n/(n.factorial:ℝ)):=by
    intro n
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
  simpa only [he] using (Real.summable_pow_div_factorial x).mul_left x

theorem actualPalmPoissonSecondMomentSummable (x:ℝ):
    Summable (fun n:ℕ=>(x^n/(n.factorial:ℝ))*((n:ℝ)*((n:ℝ)-1)/2)):=by
  apply (summable_nat_add_iff 2).mp
  have he:∀n:ℕ,(x^(n+2)/((n+2).factorial:ℝ))*(((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)/2)=
      (x^2/2)*(x^n/(n.factorial:ℝ)):=by
    intro n
    rw [pow_add,show n+2=n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,show n+1+1=n+2 by omega]
    push_cast
    have h1:(n:ℝ)+1≠0:=by positivity
    have h2:(n:ℝ)+2≠0:=by positivity
    field_simp
    ring
  simpa only [he] using (Real.summable_pow_div_factorial x).mul_left (x^2/2)

theorem actualPalmFiniteArrowIterateNormalized (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (hR:0<actualPalmFiniteArrowRate p S)
    (F:(Site→Bool)→ℂ) (n:ℕ):
    actualPalmFiniteArrowIterate p S F n=fun η=>(actualPalmFiniteArrowRate p S:ℂ)^n*actualPalmArrowStepIterate p S F n η:=by
  let R:=actualPalmFiniteArrowRate p S
  have hRn:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  induction n with
  | zero=>funext η;simp [actualPalmFiniteArrowIterate,actualPalmArrowStepIterate]
  | succ n ih=>
    funext η
    rw [actualPalmFiniteArrowIterate,actualPalmArrowStepIterate,ih]
    have he:actualPalmFiniteArrowSum p S (fun η=>(R:ℂ)^n*actualPalmArrowStepIterate p S F n η) η=
        (R:ℂ)^n*actualPalmFiniteArrowSum p S (actualPalmArrowStepIterate p S F n) η:=by
      unfold actualPalmFiniteArrowSum
      simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) ((R:ℂ)^n)]
      rw [←Finset.mul_sum]
    rw [he]
    unfold actualPalmFiniteArrowStep
    change (R:ℂ)^n*actualPalmFiniteArrowSum p S (actualPalmArrowStepIterate p S F n) η=(R:ℂ)^(n+1)*((R:ℂ)⁻¹*actualPalmFiniteArrowSum p S (actualPalmArrowStepIterate p S F n) η)
    rw [pow_succ]
    field_simp

theorem actualPalmFiniteArrowPoissonNormalized (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (hR:0<actualPalmFiniteArrowRate p S)
    (F:(Site→Bool)→ℂ) (t:ℝ) (η:Site→Bool):
    let R:=actualPalmFiniteArrowRate p S
    actualPalmFiniteArrowPoisson p S F t η=(Real.exp (-(R*t)):ℂ)*
      ∑'n:ℕ,(((R*t)^n/(n.factorial:ℝ):ℝ):ℂ)*actualPalmArrowStepIterate p S F n η:=by
  unfold actualPalmFiniteArrowPoisson
  dsimp only
  congr 1
  apply tsum_congr
  intro n
  rw [actualPalmFiniteArrowIterateNormalized p S hR F n,mul_pow]
  push_cast
  ring

#print axioms actualPalmPoissonFirstMomentSummable
#print axioms actualPalmPoissonSecondMomentSummable
#print axioms actualPalmFiniteArrowIterateNormalized
#print axioms actualPalmFiniteArrowPoissonNormalized
end
end ASEPTwoPin
