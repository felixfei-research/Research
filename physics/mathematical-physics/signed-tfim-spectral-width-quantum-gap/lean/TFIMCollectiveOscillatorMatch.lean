import TFIMCollectiveParity

namespace SignedTFIM
open scoped BigOperators

noncomputable def parityCross (p : Bool) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt ((2*(j:ℝ)+parityOffset p+1)*(2*(j:ℝ)+parityOffset p+2))*u j*u (j+1)

theorem truncatedParityEnergy_forward (η w : ℝ) (p : Bool) (u : ℕ → ℝ) (M : ℕ) :
    truncatedParityEnergy η w p u M =
      ∑ j ∈ Finset.range (M+1), fockParityDiag η w p j*(u j)^2 -
        w*(∑ j ∈ Finset.range M, parityCross p u j) := by
  unfold truncatedParityEnergy
  have h (j : ℕ) :
    (fockParityDiag η w p j*u j+
      (if j=M then 0 else fockParityOff w p j*u (j+1))+
      (if j=0 then 0 else fockParityOff w p (j-1)*u (j-1)))*u j =
    fockParityDiag η w p j*(u j)^2 +
      (if j=M then 0 else fockParityOff w p j*u (j+1)*u j) +
      (if j=0 then 0 else fockParityOff w p (j-1)*u (j-1)*u j) := by
    by_cases h0 : j=0 <;> by_cases h1 : j=M
    · simp only [if_pos h0,if_pos h1]; ring
    · simp only [if_pos h0,if_neg h1]; ring
    · simp only [if_neg h0,if_pos h1]; ring
    · simp only [if_neg h0,if_neg h1]; ring
  simp_rw [h,Finset.sum_add_distrib]
  have hf : (∑ j ∈ Finset.range (M+1), if j=M then 0 else fockParityOff w p j*u (j+1)*u j) =
        -(w/2)*(∑ j ∈ Finset.range M, parityCross p u j) := by
    rw [Finset.sum_range_succ,if_pos rfl,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (show j ≠ M from (Finset.mem_range.mp hj).ne)]
    unfold fockParityOff parityCross
    ring
  have hb : (∑ j ∈ Finset.range (M+1), if j=0 then 0 else fockParityOff w p (j-1)*u (j-1)*u j) =
        -(w/2)*(∑ j ∈ Finset.range M, parityCross p u j) := by
    rw [Finset.sum_range_succ',if_pos rfl,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_one_sub_one]
    unfold fockParityOff parityCross
    ring
  rw [hf,hb]
  ring

theorem oscillatorParityNorm_even (u : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range (2*M+1+2), (shiftedDickeCoeffs oscillatorEdge (parityWave false u) (2*M+1) k)^2) =
      (∑ j ∈ Finset.range (M+1), (4*(j:ℝ)+1)*(u j)^2) +
        2*(∑ j ∈ Finset.range M, parityCross false u j) := by
  rw [show 2*M+1+2=2*(M+1)+1 by omega,Finset.sum_range_succ,sum_range_even_odd_real]
  rw [oscillatorShift_even_zero u M (M+1)]
  simp_rw [oscillatorShift_even_zero,oscillatorShift_from_even,zero_pow (by decide : (2:ℕ)≠0),zero_add,add_zero]
  have hh (j : ℕ) :
      (Real.sqrt (2*(j:ℝ)+1)*u j+
      (if j<M then Real.sqrt (2*(j:ℝ)+2)*u (j+1) else 0))^2 =
      (2*(j:ℝ)+1)*(u j)^2 +
      (if j<M then (2*(j:ℝ)+2)*(u (j+1))^2 else 0) +
      (if j<M then 2*parityCross false u j else 0) := by
    unfold parityCross parityOffset
    by_cases hj : j<M
    · simp only [if_pos hj,Bool.false_eq_true,if_false,add_zero]
      rw [Real.sqrt_mul (show 0≤2*(j:ℝ)+1 by positivity)]
      rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (show 0≤2*(j:ℝ)+1 by positivity),
        Real.sq_sqrt (show 0≤2*(j:ℝ)+2 by positivity)]
      ring
    · simp only [if_neg hj,add_zero,mul_pow,Real.sq_sqrt (show 0≤2*(j:ℝ)+1 by positivity)]
  simp_rw [hh,Finset.sum_add_distrib]
  have hD : (∑ j ∈ Finset.range (M+1), if j<M then (2*(j:ℝ)+2)*(u (j+1))^2 else 0) =
      ∑ j ∈ Finset.range (M+1), 2*(j:ℝ)*(u j)^2 := by
    rw [Finset.sum_range_succ _ M,Finset.sum_range_succ' (fun j => 2*(j:ℝ)*(u j)^2) M]
    simp only [lt_irrefl,if_false,add_zero,Nat.cast_zero,mul_zero,zero_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_range.mp hj),Nat.cast_succ]
    ring
  have hC : (∑ j ∈ Finset.range (M+1), if j<M then 2*parityCross false u j else 0) =
      2*(∑ j ∈ Finset.range M, parityCross false u j) := by
    rw [Finset.sum_range_succ,Finset.mul_sum]
    simp only [lt_irrefl,if_false,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_range.mp hj)]
  rw [hD,hC,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

#print axioms truncatedParityEnergy_forward
#print axioms oscillatorParityNorm_even

theorem oscillatorParityNorm_odd (u : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range (2*M+1+2), (shiftedDickeCoeffs oscillatorEdge (parityWave true u) (2*M+1) k)^2) =
      (∑ j ∈ Finset.range (M+1), (4*(j:ℝ)+3)*(u j)^2) +
        2*(∑ j ∈ Finset.range M, parityCross true u j) := by
  rw [show 2*M+1+2=2*(M+1)+1 by omega,Finset.sum_range_succ,sum_range_even_odd_real]
  simp_rw [oscillatorShift_odd_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,oscillatorShift_from_odd]
  have hout : ((if M+1=0 then 0 else Real.sqrt (2*((M+1:ℕ):ℝ))*u (M+1-1))+
      (if M+1≤M then Real.sqrt (2*((M+1:ℕ):ℝ)+1)*u (M+1) else 0))^2 =
        (2*(M:ℝ)+2)*(u M)^2 := by
    simp only [Nat.succ_ne_zero,show ¬(M+1≤M) by omega,if_false,add_zero,Nat.add_one_sub_one,Nat.cast_succ,
      mul_pow,Real.sq_sqrt (show 0≤2*((M:ℝ)+1) by positivity)]
    ring
  rw [hout]
  have hh (j : ℕ) (hjM : j ∈ Finset.range (M+1)) :
      ((if j=0 then 0 else Real.sqrt (2*(j:ℝ))*u (j-1))+
      (if j≤M then Real.sqrt (2*(j:ℝ)+1)*u j else 0))^2 =
      (2*(j:ℝ)+1)*(u j)^2 +
      (if j=0 then 0 else 2*(j:ℝ)*(u (j-1))^2) +
      (if j=0 then 0 else 2*parityCross true u (j-1)) := by
    rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjM))]
    by_cases hj : j=0
    · simp only [if_pos hj,zero_add,add_zero,mul_pow,Real.sq_sqrt (show 0≤2*(j:ℝ)+1 by positivity)]
    · simp only [if_neg hj]
      unfold parityCross parityOffset
      simp only [if_true,Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hj)]
      push_cast
      have h1 : 2*((j:ℝ)-1)+1+1=2*(j:ℝ) := by ring
      have h2 : 2*((j:ℝ)-1)+1+2=2*(j:ℝ)+1 := by ring
      rw [h1,h2,Real.sqrt_mul (show 0≤2*(j:ℝ) by positivity)]
      rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (show 0≤2*(j:ℝ) by positivity),
        Real.sq_sqrt (show 0≤2*(j:ℝ)+1 by positivity)]
      ring
  rw [Finset.sum_congr rfl hh]
  simp_rw [Finset.sum_add_distrib]
  have hD : (∑ j ∈ Finset.range (M+1), if j=0 then 0 else 2*(j:ℝ)*(u (j-1))^2) +
      (2*(M:ℝ)+2)*(u M)^2 = ∑ j ∈ Finset.range (M+1), (2*(j:ℝ)+2)*(u j)^2 := by
    rw [Finset.sum_range_succ' (fun j => if j=0 then 0 else 2*(j:ℝ)*(u (j-1))^2) M,
      Finset.sum_range_succ (fun j => (2*(j:ℝ)+2)*(u j)^2) M]
    simp only [Nat.succ_ne_zero,if_false,if_true,add_zero,Nat.add_one_sub_one,Nat.cast_succ]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hC : (∑ j ∈ Finset.range (M+1), if j=0 then 0 else 2*parityCross true u (j-1)) =
      2*(∑ j ∈ Finset.range M, parityCross true u j) := by
    rw [Finset.sum_range_succ',Finset.mul_sum]
    simp only [Nat.succ_ne_zero,if_false,if_true,add_zero,Nat.add_one_sub_one]
  let A := ∑ j ∈ Finset.range (M+1), (2*(j:ℝ)+1)*(u j)^2
  let B := ∑ j ∈ Finset.range (M+1), if j=0 then 0 else 2*(j:ℝ)*(u (j-1))^2
  let C := ∑ j ∈ Finset.range (M+1), if j=0 then 0 else 2*parityCross true u (j-1)
  change ((A+B)+C)+(2*(M:ℝ)+2)*(u M)^2 = _
  rw [show ((A+B)+C)+(2*(M:ℝ)+2)*(u M)^2 = (A+(B+(2*(M:ℝ)+2)*(u M)^2))+C by ring]
  unfold A B C
  rw [hD,hC,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

#print axioms oscillatorParityNorm_odd

theorem oscillatorTrialEnergy_eq_truncatedParity (η w : ℝ) (p : Bool) (u : ℕ → ℝ) (M : ℕ) :
    oscillatorTrialEnergy η w (2*M+1) (parityWave p u) = truncatedParityEnergy η w p u M := by
  have hG :
      (∑ k ∈ Finset.range (2*M+1+2), (shiftedDickeCoeffs oscillatorEdge (parityWave p u) (2*M+1) k)^2) =
      (∑ j ∈ Finset.range (M+1), (4*(j:ℝ)+2*parityOffset p+1)*(u j)^2) +
        2*(∑ j ∈ Finset.range M, parityCross p u j) := by
    cases p
    · simpa [parityOffset] using oscillatorParityNorm_even u M
    · simpa [parityOffset,show ∀ j : ℕ, 4*(j:ℝ)+2+1=4*(j:ℝ)+3 by intro; ring] using
        oscillatorParityNorm_odd u M
  rw [oscillatorTrialEnergy,parityWave_number,truncatedParityEnergy_forward,hG]
  have hD : (∑ j ∈ Finset.range (M+1), fockParityDiag η w p j*(u j)^2) =
      2*η*(∑ j ∈ Finset.range (M+1), (2*(j:ℝ)+parityOffset p)*(u j)^2) -
      w/2*(∑ j ∈ Finset.range (M+1), (4*(j:ℝ)+2*parityOffset p+1)*(u j)^2) := by
    simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by unfold fockParityDiag; ring)
  rw [hD]
  ring

#print axioms oscillatorTrialEnergy_eq_truncatedParity
end SignedTFIM
