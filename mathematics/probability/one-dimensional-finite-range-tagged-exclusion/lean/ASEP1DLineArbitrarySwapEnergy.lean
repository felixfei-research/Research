import ASEP1DLinePermutationEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem linePermDistance_swap_of_adjacent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (c:ℝ) (hc:0≤c) (h:∀i:ℤ,linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+1))≤c)
    (i:ℤ) (n:ℕ):
    linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+n))≤2*(n:ℝ)*c:=by
  induction n with
  | zero=>simp only [Nat.cast_zero,add_zero,Equiv.swap_self,zero_mul,mul_zero]
          unfold linePermDistance
          have H:lineCylinderPerm F (Equiv.refl ℤ)=F:=by apply Subtype.ext;rfl
          rw [H,sub_self,map_zero,norm_zero]
  | succ n ih=>
    by_cases hn:n=0
    · subst n
      norm_num
      exact (h i).trans (by linarith)
    · let j:ℤ:=i+n
      have hij:i≠j:=by unfold j;omega
      have hik:i≠j+1:=by unfold j;omega
      have H:=Equiv.swap_mul_swap_mul_swap (x:=i) (y:=j) (z:=j+1) hij hik
      rw [Equiv.swap_comm (j+1) i] at H
      have hE:i+(n+1:ℕ)=j+1:=by unfold j;push_cast;ring
      rw [hE,←H]
      calc
        _≤linePermDistance ρ hρ hρ1 F (Equiv.swap j (j+1)*Equiv.swap i j)+linePermDistance ρ hρ hρ1 F (Equiv.swap j (j+1)):=linePermDistance_mul .. 
        _≤(c+2*(n:ℝ)*c)+c:=add_le_add ((linePermDistance_mul ..).trans (add_le_add (h j) ih)) (h j)
        _=_:=by push_cast;ring
theorem linePermDistance_swap_any (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (c:ℝ) (hc:0≤c) (h:∀i:ℤ,linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+1))≤c)
    (i j:ℤ):
    linePermDistance ρ hρ hρ1 F (Equiv.swap i j)≤2*(|j-i|:ℝ)*c:=by
  by_cases H:i≤j
  · let n:ℕ:=(j-i).toNat
    have he:(n:ℤ)=j-i:=Int.toNat_of_nonneg (by omega)
    have hEq:i+(n:ℤ)=j:=by omega
    have ha:(n:ℝ)=(|j-i|:ℤ):=by rw [abs_of_nonneg (by omega)];exact_mod_cast he
    have h1:=linePermDistance_swap_of_adjacent ρ hρ hρ1 F c hc h i n
    rw [hEq,ha] at h1
    simpa only [Int.cast_abs,Int.cast_sub] using h1
  · let n:ℕ:=(i-j).toNat
    have he:(n:ℤ)=i-j:=Int.toNat_of_nonneg (by omega)
    have hEq:j+(n:ℤ)=i:=by omega
    have ha:(n:ℝ)=(|j-i|:ℤ):=by rw [abs_of_neg (by omega),neg_sub];exact_mod_cast he
    have h1:=linePermDistance_swap_of_adjacent ρ hρ hρ1 F c hc h j n
    rw [hEq,ha,Equiv.swap_comm j i] at h1
    simpa only [Int.cast_abs,Int.cast_sub] using h1
#print axioms linePermDistance_swap_of_adjacent
#print axioms linePermDistance_swap_any
end
end ASEP1D
