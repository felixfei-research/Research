import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set
open scoped unitInterval BigOperators

namespace MZResidue.Bernstein

/-- Literal coordinate impulse response of the bidiagonal survivor chain. -/
noncomputable def impulse (β : ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-β*t) * ((n.choose j : ℝ) * (Real.exp (-β*t))^j *
    (1-Real.exp (-β*t))^(n-j))

theorem impulse_zero (β : ℝ) (n j : ℕ) (h : j≤n) :
    impulse β n j 0 = if j=n then 1 else 0 := by
  by_cases he : j=n
  · subst j; simp [impulse]
  · have hh : n-j≠0 := by omega
    simp [impulse,he,zero_pow hh]

theorem impulse_final_hasDerivAt (β : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (impulse β n n) (-(β*(n+1))*impulse β n n t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-β*s)) (-β*Real.exp (-β*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-β)).exp using 1 <;> simp only [id_eq] <;> ring
  have h := (he.pow (n+1))
  have hfun : impulse β n n = (fun s : ℝ => (Real.exp (-β*s))^(n+1)) := by
    funext s
    simp [impulse,pow_succ,mul_comm]
  rw [hfun]
  convert h using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [pow_succ]
  ring

theorem impulse_step_hasDerivAt (β : ℝ) (n j : ℕ) (hj : j<n) (t : ℝ) :
    HasDerivAt (impulse β n j) (β*(j+1)*(impulse β n (j+1) t-impulse β n j t)) t := by
  let r := fun s : ℝ => Real.exp (-β*s)
  have he : HasDerivAt r (-β*r t) t := by
    unfold r
    convert ((hasDerivAt_id t).const_mul (-β)).exp using 1 <;> simp only [id_eq] <;> ring
  have hs : HasDerivAt (fun s : ℝ => 1-r s) (β*r t) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub he using 1 <;> ring
  have hj' : n-j=(n-(j+1))+1 := by omega
  have hc : (n.choose j : ℝ)*(n-j : ℕ) = (n.choose (j+1) : ℝ)*(j+1 : ℕ) := by
    exact_mod_cast (Nat.choose_succ_right_eq n j).symm
  have h := ((he.pow (j+1)).const_mul (n.choose j : ℝ)).mul (hs.pow (n-j))
  have hfun : impulse β n j = (fun s : ℝ => (n.choose j : ℝ)*(r s)^(j+1)*(1-r s)^(n-j)) := by
    funext s
    unfold impulse r
    rw [pow_succ]
    ring
  rw [hfun]
  convert h using 1
  rw [← hfun]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [show (n-j-1)=n-(j+1) by omega]
  calc
    _ = (β*(j+1)) * impulse β n (j+1) t - (β*(j+1))*impulse β n j t := by ring
    _ = _ := by
      unfold impulse
      change _ = _
      rw [show β * ((j:ℝ)+1) * (Real.exp (-β*t) *
          ((n.choose (j+1) : ℝ)*Real.exp (-β*t)^(j+1)*(1-Real.exp (-β*t))^(n-(j+1)))) =
          (n.choose (j+1) : ℝ)*((j:ℝ)+1) *
          (β*Real.exp (-β*t)*Real.exp (-β*t)^(j+1)*(1-Real.exp (-β*t))^(n-(j+1))) by ring]
      rw [← Nat.cast_add_one,←hc]
      rw [pow_succ (r t) j]
      simp only [Pi.pow_apply,r,pow_succ _ j]
      ring

theorem impulse_mass_nonnegative (β t : ℝ) (hβ : 0≤β) (ht : 0≤t) (n : ℕ) :
    (∀ j : Fin (n+1), 0 ≤ impulse β n j t) ∧
      (∑ j : Fin (n+1), impulse β n j t)=Real.exp (-β*t) := by
  let r : I := ⟨Real.exp (-β*t),Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have he (j : Fin (n+1)) : impulse β n j t=Real.exp (-β*t)*bernstein n j r := by
    rw [bernstein_apply]
    rfl
  constructor
  · intro j; rw [he]; positivity
  · simp only [he,←Finset.mul_sum,bernstein.probability,mul_one]

end MZResidue.Bernstein
