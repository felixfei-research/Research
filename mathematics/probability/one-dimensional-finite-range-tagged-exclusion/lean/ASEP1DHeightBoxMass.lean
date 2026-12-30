import ASEP1DHeightBoxWeights
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightBoxWeight_support (N:ℕ) (y:ℝ) (k:ℤ)
    (hk:k∉Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))) : heightBoxWeight N y k=0 := by
  have h0:=Int.floor_le y
  have h1:=Int.lt_floor_add_one y
  simp only [Finset.mem_Icc,not_and_or,not_le] at hk
  rcases hk with h|h
  · apply heightBoxWeight_below
    have hh : (k:ℝ)+1≤((⌊y⌋:ℤ):ℝ) := by exact_mod_cast (show k+1≤⌊y⌋ by omega)
    linarith
  · apply heightBoxWeight_above
    have hh : ((⌊y⌋:ℤ):ℝ)+(N:ℝ)+1≤k := by exact_mod_cast (show ⌊y⌋+(N:ℤ)+1≤k by omega)
    linarith
theorem heightBoxWeight_massCore (N:ℕ) (hN:0<N) (y:ℝ) :
    ∑ k ∈ Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ)), heightBoxWeight N y k=1 := by
  let m:ℤ:=⌊y⌋
  let b:ℤ:=m+N
  let I:=Finset.Icc (m+1) (b-1)
  have hmb:m<b:=by dsimp [b];omega
  have hm:m∉insert b I:=by simp [I,ne_of_lt hmb]
  have hb:b∉I:=by simp [I]
  have hsplit:Finset.Icc m b=insert m (insert b I):=by
    ext k
    simp [I]
    omega
  change ∑ k ∈ Finset.Icc m b,heightBoxWeight N y k=1
  rw [hsplit,Finset.sum_insert hm,Finset.sum_insert hb]
  have hI : ∑ k ∈ I,heightBoxWeight N y k=∑ _k ∈ I,(1:ℝ)/N := by
    apply Finset.sum_congr rfl
    intro k hk
    have hh:=Finset.mem_Icc.mp hk
    apply heightBoxWeight_inside
    · change m<k;omega
    · change k<b;omega
  rw [hI,Finset.sum_const,nsmul_eq_mul]
  have hc:I.card=N-1:=by
    dsimp [I,b]
    rw [Int.card_Icc]
    omega
  rw [hc]
  change heightBoxWeight N y ⌊y⌋ + (heightBoxWeight N y (⌊y⌋+(N:ℤ))+
       ((N-1:ℕ):ℝ)*(1/N))=1
  rw [heightBoxWeight_floor N hN,heightBoxWeight_right N hN,Nat.cast_sub (by omega:1≤N)]
  have hn:(N:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
  ring
theorem heightBoxWeight_mass (N:ℕ) (hN:0<N) (y:ℝ) (V:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) :
    ∑ k∈V,heightBoxWeight N y k=1 := by
  rw [←Finset.sum_subset hV (fun k _ hk=>heightBoxWeight_support N y k hk)]
  exact heightBoxWeight_massCore N hN y
theorem heightBoxWeight_squareMass (N:ℕ) (hN:0<N) (y:ℝ) (V:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) :
    ∑ k∈V,(heightBoxWeight N y k)^2≤1/(N:ℝ) := by
  calc
    _ ≤ ∑ k∈V,heightBoxWeight N y k*(1/(N:ℝ)):=by
      apply Finset.sum_le_sum
      intro k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (heightBoxWeight_le N y k) (heightBoxWeight_nonneg N y k)
    _ = _ := by rw [←Finset.sum_mul,heightBoxWeight_mass N hN y V hV,one_mul]
#print axioms heightBoxWeight_support
#print axioms heightBoxWeight_mass
#print axioms heightBoxWeight_squareMass
end
end ASEP1D
