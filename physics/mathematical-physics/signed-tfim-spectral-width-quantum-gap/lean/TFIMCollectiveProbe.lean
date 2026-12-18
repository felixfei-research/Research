import TFIMCollectiveRayleigh

namespace SignedTFIM
open scoped BigOperators

theorem spinDickeTrial_dot (N K : ℕ) (hK : K ≤ N) (f g : ℕ → ℝ) :
    collectiveDot (spinDickeTrial N f K) (spinDickeTrial N g K) =
      ∑ k ∈ Finset.range (K+1), f k * g k := by
  unfold collectiveDot spinDickeTrial
  have h (τ : Fin N → Bool) :
      (∑ k ∈ Finset.range (K+1), f k * spinDicke N k τ) *
        (∑ l ∈ Finset.range (K+1), g l * spinDicke N l τ) =
      ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
        (f k * g l) * (spinDicke N k τ * spinDicke N l τ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => mul_mul_mul_comm ..)
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hkn : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hK
  change (∑ l ∈ Finset.range (K+1), (f k * g l) *
    collectiveDot (spinDicke N k) (spinDicke N l)) = _
  simp_rw [spinDicke_orthonormal N k _ hkn, hkn, true_and]
  simp_rw [show ∀ l, (f k*g l)*(if k=l then (1:ℝ) else 0) =
      if l=k then f k*g k else 0 by
    intro l
    by_cases h : l=k
    · subst l; simp
    · simp only [if_neg h,if_neg (Ne.symm h),mul_zero]]
  simp [hk]

theorem spinDickeTrial_number (N K : ℕ) (f : ℕ → ℝ) :
    (fun τ => ((N:ℝ)-2*(excitationLayer τ:ℝ))*spinDickeTrial N f K τ) =
      spinDickeTrial N (fun k => ((N:ℝ)-2*(k:ℝ))*f k) K := by
  funext τ
  unfold spinDickeTrial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = f k * (((N:ℝ)-2*(excitationLayer τ:ℝ))*spinDicke N k τ) := by ring
    _ = _ := by rw [spinDicke_excitation_action]; ring

/-- Exact transverse matrix element between fixed spin excitation probes. -/
theorem spinDickeTrial_number_dot (N K : ℕ) (hK : K ≤ N) (f g : ℕ → ℝ) :
    collectiveDot (fun τ => ((N:ℝ)-2*(excitationLayer τ:ℝ))*spinDickeTrial N f K τ)
      (spinDickeTrial N g K) =
      ∑ k ∈ Finset.range (K+1), ((N:ℝ)-2*(k:ℝ))*f k*g k := by
  rw [spinDickeTrial_number,spinDickeTrial_dot N K hK]

#print axioms spinDickeTrial_dot
#print axioms spinDickeTrial_number_dot

noncomputable def shiftedDickeCoeffs (a f : ℕ → ℝ) (K l : ℕ) :=
  (if l=0 then 0 else a (l-1)*f (l-1)) + (if l<K then a l*f (l+1) else 0)

theorem spinDickeTrial_flip (N K : ℕ) (hK : K < N) (f : ℕ → ℝ) :
    collectSites pauliXReal (spinDickeTrial N f K) =
      spinDickeTrial N (shiftedDickeCoeffs (dickeEdge N) f K) (K+1) := by
  funext τ
  unfold collectSites pauliXReal spinDickeTrial
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ k ∈ Finset.range (K+1), f k*collectSites pauliXReal (spinDicke N k) τ) = _
  have hf (k) (hk : k ∈ Finset.range (K+1)) :=
    spinDicke_flip_action N k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hK) τ
  have hs : (∑ k ∈ Finset.range (K+1), f k*collectSites pauliXReal (spinDicke N k) τ) =
      ∑ k ∈ Finset.range (K+1),
        (f k*(dickeEdge N k*spinDicke N (k+1) τ) +
        f k*(if k=0 then 0 else dickeEdge N (k-1)*spinDicke N (k-1) τ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hf k hk,mul_add]
  rw [hs]
  rw [Finset.sum_add_distrib]
  unfold shiftedDickeCoeffs
  simp_rw [add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ' _ (K+1)]
    simp only [if_true,zero_mul,add_zero,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rw [Finset.sum_range_succ _ (K+1)]
    nth_rw 2 [Finset.sum_range_succ _ K]
    simp only [show ¬(K+1<K) by omega,lt_irrefl,if_false,zero_mul,add_zero]
    rw [Finset.sum_range_succ' _ K]
    simp only [if_true,mul_zero,add_zero,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (Finset.mem_range.mp hk)]
    ring
#print axioms spinDickeTrial_flip

noncomputable def scaledDickeEdge (N k : ℕ) : ℝ := dickeEdge N k / Real.sqrt (N:ℝ)

theorem spinDickeTrial_scaledFlip (N K : ℕ) (hK : K < N) (f : ℕ → ℝ) :
    (fun τ => (Real.sqrt (N:ℝ))⁻¹ * collectSites pauliXReal (spinDickeTrial N f K) τ) =
      spinDickeTrial N (shiftedDickeCoeffs (scaledDickeEdge N) f K) (K+1) := by
  rw [spinDickeTrial_flip N K hK f]
  funext τ
  unfold spinDickeTrial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold shiftedDickeCoeffs scaledDickeEdge
  by_cases h0 : l=0 <;> by_cases h1 : l<K
  · simp only [if_pos h0,if_pos h1,div_eq_mul_inv]; ring
  · simp only [if_pos h0,if_neg h1]; ring
  · simp only [if_neg h0,if_pos h1,div_eq_mul_inv]; ring
  · simp only [if_neg h0,if_neg h1,div_eq_mul_inv]; ring

theorem spinDickeTrial_scaledFlip_dot (N K : ℕ) (hK : K < N) (f g : ℕ → ℝ) :
    (N:ℝ)⁻¹ * collectiveDot (collectSites pauliXReal (spinDickeTrial N f K))
      (collectSites pauliXReal (spinDickeTrial N g K)) =
    ∑ k ∈ Finset.range (K+2), shiftedDickeCoeffs (scaledDickeEdge N) f K k *
      shiftedDickeCoeffs (scaledDickeEdge N) g K k := by
  let d := (Real.sqrt (N:ℝ))⁻¹
  have hd : d*d = (N:ℝ)⁻¹ := by
    unfold d
    rw [← mul_inv_rev,← pow_two,Real.sq_sqrt (by positivity)]
  calc
    _ = collectiveDot (fun τ => d * collectSites pauliXReal (spinDickeTrial N f K) τ)
          (fun τ => d * collectSites pauliXReal (spinDickeTrial N g K) τ) := by
      rw [← hd]
      unfold collectiveDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm ..)
    _ = _ := by
      dsimp only [d]
      rw [spinDickeTrial_scaledFlip N K hK f,spinDickeTrial_scaledFlip N K hK g,
        spinDickeTrial_dot N (K+1) hK]

#print axioms spinDickeTrial_scaledFlip_dot

/-- Exact physical Rayleigh numerator above the bare transverse energy. -/
theorem collective_spinDickeTrial_energy (N K : ℕ) (hK : K < N) (η w : ℝ) (f : ℕ → ℝ) :
    let v := spinWalshTransform (spinDickeTrial N f K)
    let H := tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η)
    quadratic H v + η*(N:ℝ)*(∑ k ∈ Finset.range (K+1), (f k)^2) =
      2*η*(∑ k ∈ Finset.range (K+1), (k:ℝ)*(f k)^2) -
      w/2*(∑ k ∈ Finset.range (K+2), (shiftedDickeCoeffs (scaledDickeEdge N) f K k)^2) := by
  dsimp only
  have hQ := collectiveRelativeEnergy_eq_actual η w (spinWalshTransform (spinDickeTrial N f K))
  rw [Fintype.card_fin, collectiveRelativeEnergy_walsh,spinDickeTrial_number_dot N K hK.le] at hQ
  have hf := spinDickeTrial_scaledFlip_dot N K hK f f
  simp_rw [← pow_two] at hf
  have h1 : (∑ k ∈ Finset.range (K+1), ((N:ℝ)-2*(k:ℝ))*f k*f k) =
      (N:ℝ)*(∑ k ∈ Finset.range (K+1), (f k)^2) -
        2*(∑ k ∈ Finset.range (K+1), (k:ℝ)*(f k)^2) := by
    simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1,show w/(2*(N:ℝ))=w/2*(N:ℝ)⁻¹ by ring] at hQ
  rw [mul_assoc,hf] at hQ
  linarith

#print axioms collective_spinDickeTrial_energy
end SignedTFIM
