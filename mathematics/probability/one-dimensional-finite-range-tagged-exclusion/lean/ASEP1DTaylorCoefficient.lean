import ASEP1DActualAmbientCylinderDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientTaylorCoeff (m n:ℕ):ℝ:=((m+n).choose m:ℝ)
theorem ambientTaylorCoeff_zero (m:ℕ):ambientTaylorCoeff m 0=1:=by simp [ambientTaylorCoeff]
theorem ambientTaylorCoeff_nonneg (m n:ℕ):0≤ambientTaylorCoeff m n:=by unfold ambientTaylorCoeff;positivity
theorem ambientTaylorCoeff_succ (m n:ℕ):
    ((m+1:ℕ):ℝ)*ambientTaylorCoeff (m+1) n / ((n+1:ℕ):ℝ)=ambientTaylorCoeff m (n+1):=by
  have hA:=Nat.choose_mul_factorial_mul_factorial (show m+1≤m+1+n by omega)
  have hB:=Nat.choose_mul_factorial_mul_factorial (show m≤m+(n+1) by omega)
  rw [show m+1+n-(m+1)=n by omega] at hA
  rw [show m+(n+1)-m=n+1 by omega] at hB
  have hA':ambientTaylorCoeff (m+1) n*((m+1).factorial:ℝ)*(n.factorial:ℝ)=((m+1+n).factorial:ℝ):=by unfold ambientTaylorCoeff;exact_mod_cast hA
  have hB':ambientTaylorCoeff m (n+1)*(m.factorial:ℝ)*((n+1).factorial:ℝ)=((m+(n+1)).factorial:ℝ):=by unfold ambientTaylorCoeff;exact_mod_cast hB
  rw [Nat.factorial_succ m,Nat.cast_mul] at hA'
  rw [Nat.factorial_succ n,Nat.cast_mul] at hB'
  have hEq:((m+1+n).factorial:ℝ)=((m+(n+1)).factorial:ℝ):=by congr 2;omega
  rw [hEq] at hA'
  have hfm:0<(m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
  have hfn:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  apply (div_eq_iff (by positivity:((n+1:ℕ):ℝ)≠0)).mpr
  apply mul_right_cancel₀ (b:=(m.factorial:ℝ)*(n.factorial:ℝ)) (by positivity)
  calc
    _=((m+1+n).factorial:ℝ):=by rw [hEq,←hA'];ring
    _=_:=by rw [hEq,←hB'];ring
theorem ambientTaylorCoeff_geometric_bound (m n:ℕ):
    ambientTaylorCoeff m n*(1/2:ℝ)^n≤(3:ℝ)^m*(3/4:ℝ)^n:=by
  have H:((m+n).choose m:ℝ)*(1/2:ℝ)^m≤(3/2:ℝ)^(m+n):=by
    have he:(3/2:ℝ)^(m+n)=∑k∈Finset.range (m+n+1),(1/2:ℝ)^k*1^(m+n-k)*((m+n).choose k:ℝ):=by
      rw [show (3/2:ℝ)=1/2+1 by norm_num,add_pow]
    rw [he]
    calc
      _=(1/2:ℝ)^m*1^(m+n-m)*((m+n).choose m:ℝ):=by simp;ring
      _≤_:=Finset.single_le_sum (f:=fun k:ℕ=>(1/2:ℝ)^k*1^(m+n-k)*((m+n).choose k:ℝ)) (fun k hk=>by dsimp only;positivity) (Finset.mem_range.mpr (by omega))
  have h2:(0:ℝ)<(1/2)^m:=by positivity
  have H':ambientTaylorCoeff m n≤(3:ℝ)^m*(3/2:ℝ)^n:=by
    apply (le_of_mul_le_mul_right _ h2)
    unfold ambientTaylorCoeff
    calc
      _≤_:=H
      _=((3:ℝ)^m*(3/2:ℝ)^n)*(1/2:ℝ)^m:=by
        rw [pow_add]
        calc
          _=(3*(1/2):ℝ)^m*(3/2:ℝ)^n:=by norm_num
          _=_:=by rw [mul_pow];ring
  calc
    _≤((3:ℝ)^m*(3/2:ℝ)^n)*(1/2:ℝ)^n:=mul_le_mul_of_nonneg_right H' (by positivity)
    _=_:=by rw [mul_assoc,←mul_pow];norm_num
#print axioms ambientTaylorCoeff_zero
#print axioms ambientTaylorCoeff_nonneg
#print axioms ambientTaylorCoeff_succ
#print axioms ambientTaylorCoeff_geometric_bound
end
end ASEP1D
