import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators
namespace CriticalChargeGevrey

theorem catalan_four_le (n : ℕ) : (catalan n : ℝ) ≤ 4^n := by
  have h1 : catalan n ≤ n.centralBinom := by
    rw [←succ_mul_catalan_eq_centralBinom]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h2 := h1.trans (Nat.choose_le_two_pow (2*n) n)
  have h3 : 2^(2*n)=4^n := by rw [pow_mul]; rfl
  rw [h3] at h2
  exact_mod_cast h2

def envelope (M A : ℝ) (j : ℕ) : ℝ := M^(j+1)*A^j*catalan j

theorem envelope_nonneg {M A : ℝ} (hM : 0≤M) (hA : 0≤A) (j : ℕ) :
    0≤envelope M A j := by unfold envelope; positivity

theorem envelope_step {M A : ℝ} (n : ℕ) :
    envelope M A (n+1)=A*(∑ i ∈ range (n+1),envelope M A i*envelope M A (n-i)) := by
  unfold envelope
  have hc : catalan (n+1)=∑ i∈range (n+1),catalan i*catalan (n-i) :=
    (catalan_succ n).trans (Fin.sum_univ_eq_sum_range (fun i=>catalan i*catalan (n-i)) (n+1))
  rw [hc]
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i≤n := by simpa [Nat.lt_succ_iff] using hi
  have hA : A^n=A^i*A^(n-i) := by rw [←pow_add,Nat.add_sub_of_le hle]
  have hM : M^(n+1)=M^i*M^(n-i)*M := by rw [←pow_add,Nat.add_sub_of_le hle,pow_succ]
  simp only [pow_succ M (n+1),pow_succ A n]
  rw [hM,hA]
  simp only [pow_succ M i,pow_succ M (n-i)]
  ring

theorem loss_step_majorant (v : ℕ→ℝ) (n : ℕ) {M A : ℝ} (hM : 1≤M)
    (hA : 0≤A) (h0 : v 0≤M) (hv : ∀ j≤n,0≤v j)
    (hstep : ∀ j<n,v (j+1)≤A*(v j+∑ i ∈ range j, v i*v (j-i))) :
    ∀ j≤n,v j≤M*(4*M*A)^j := by
  have hM0 : 0≤M := by linarith
  have h : ∀ j≤n,v j≤envelope M A j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      rcases j with _|j
      · simpa [envelope] using h0
      · have hjn : j<n := hj
        have href : v j≤envelope M A j := ih j (by omega) (by omega)
        have hsum : (∑ i∈range j,v i*v (j-i)) ≤
            ∑ i∈range j,envelope M A i*envelope M A (j-i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hif := Finset.mem_range.mp hi
          exact mul_le_mul (ih i (by omega) (by omega))
            (ih (j-i) (by omega) (by omega)) (hv _ (by omega))
            (envelope_nonneg hM0 hA _)
        rw [envelope_step j,Finset.sum_range_succ,Nat.sub_self]
        refine (hstep j hjn).trans (mul_le_mul_of_nonneg_left ?_ hA)
        have hterm : envelope M A j ≤ envelope M A j*envelope M A 0 := by
          simpa [envelope] using
            (mul_le_mul_of_nonneg_left hM (envelope_nonneg hM0 hA j))
        linarith
  intro j hj
  apply (h j hj).trans
  unfold envelope
  calc
    M^(j+1)*A^j*catalan j ≤ M^(j+1)*A^j*4^j :=
      mul_le_mul_of_nonneg_left (catalan_four_le j) (by positivity)
    _=M*(4*M*A)^j := by rw [pow_succ, mul_pow,mul_pow]; ring

theorem integer_power_le_factorial (n : ℕ) :
    (n:ℝ)^n ≤ (Real.exp 1)^n * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity : 0≤(n:ℝ)) n
  rw [div_le_iff₀ (by positivity : 0<(n.factorial:ℝ))] at h
  rwa [←Real.exp_nat_mul, mul_one] 

end CriticalChargeGevrey
