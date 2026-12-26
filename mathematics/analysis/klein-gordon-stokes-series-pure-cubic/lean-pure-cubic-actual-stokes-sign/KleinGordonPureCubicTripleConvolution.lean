import KleinGordonPureCubicReality

open Finset
open scoped BigOperators
namespace KGActual
set_option maxHeartbeats 2000000

theorem sum_even_range_even {A : Type*} [AddCommMonoid A] (f : ℕ→A)
    (h : ∀ i,f (2*i+1)=0) (m : ℕ) :
    (∑ i∈Finset.range (2*m),f i)=∑ i∈Finset.range m,f (2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,h,add_zero,ih,Finset.sum_range_succ]

theorem sum_even_range_odd {A : Type*} [AddCommMonoid A] (f : ℕ→A)
    (h : ∀ i,f (2*i+1)=0) (m : ℕ) :
    (∑ i∈Finset.range (2*m+1),f i)=∑ i∈Finset.range (m+1),f (2*i) := by
  rw [Finset.sum_range_succ,sum_even_range_even f h,Finset.sum_range_succ]

/-- Literal full triple Borel coefficient: all nonzero Taylor degrees
are even, and the two beta factorials cancel the interior factorial. -/
theorem even_triple_borel_coefficient (U : ℕ→Fourier) (hU : TaylorParity U 0) (m : ℕ) :
    borelFold U 3 (2*m+2)=
    ∑ i∈Finset.range (m+1),∑ j∈Finset.range (m-i+1),
      scalarFourier (((2*i).factorial:ℂ)*((2*j).factorial:ℂ)*
          ((2*(m-i-j)).factorial:ℂ)/((2*m+2).factorial:ℂ))*
        U (2*i)*U (2*j)*U (2*(m-i-j)) := by
  change borelConvolution U (borelConvolution U U) (2*m+2)=_
  unfold borelConvolution
  rw [show 2*m+2=2*(m+1) by omega]
  rw [sum_even_range_even]
  · apply Finset.sum_congr rfl
    intro i hi
    have him : i≤m := by have := Finset.mem_range.mp hi;omega
    have hidx : 2*(m+1)-1-2*i=2*(m-i)+1 := by omega
    rw [hidx,Finset.mul_sum,sum_even_range_odd]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjm : j≤m-i := by have := Finset.mem_range.mp hj;omega
      have hidx2 : 2*(m-i)+1-1-2*j=2*(m-i-j) := by omega
      rw [hidx2,show 2*(m+1)=2*m+2 by omega]
      have hfi : ((2*(m-i)+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfm : ((2*m+2).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
      calc
        _ = (scalarFourier (((2*i).factorial:ℂ)*((2*(m-i)+1).factorial:ℂ)/((2*m+2).factorial:ℂ))*
          scalarFourier (((2*j).factorial:ℂ)*((2*(m-i-j)).factorial:ℂ)/((2*(m-i)+1).factorial:ℂ)))*
          U (2*i)*U (2*j)*U (2*(m-i-j)) := by ring
        _ = _ := by rw [scalarFourier_mul];congr 4;field_simp <;> ring
    · intro j
      rw [hU (2*j+1) (by omega),mul_zero,zero_mul,mul_zero]
  · intro i
    rw [hU (2*i+1) (by omega),mul_zero,zero_mul]

end KGActual
#print axioms KGActual.even_triple_borel_coefficient
