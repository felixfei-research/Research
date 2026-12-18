import MZEmissionFeatures
import MZStoredCTMC

open scoped BigOperators Matrix Matrix.Norms.Operator
open MZCompletion
namespace MZSample

variable {W : Type} [Fintype W] [DecidableEq W] {n d : ℕ}

noncomputable def meanExtension (Q : W → Fin (n+1) → Labels d → ℝ)
    (f : Labels d → ℝ) (w : W) (i : ℕ) : ℝ :=
  if h : i<n+1 then emissionMean (Q w) f ⟨i,h⟩ else 0

theorem means_centered (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (hQ : ∀ w i,∑ a,Q w i a=1) (π f : Labels d → ℝ)
    (hm : ∀ i a,massAt id (softWordLaw p Q) i a=π a) (hf : Centered π f) :
    ∀ i<n+1,MZ.mean p (meanExtension Q f) i=0 := by
  intro i hi
  simp only [MZ.mean,meanExtension,dif_pos hi,emissionMean,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [←mul_assoc,←Finset.sum_mul,←softWordLaw_marginal p Q hQ,hm]
  exact hf

theorem tick_pow_mean (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (f : Labels d → ℝ) (k : ℕ) (s : Hidden W (n+1)) :
    (tick (n+1) p ^ k *ᵥ (fun j : Hidden W (n+1) => emissionMean (Q j.1) f j.2)) s =
      MZ.advance (n+1) p k (meanExtension Q f) s.1 s.2.val := by
  induction k generalizing s with
  | zero => simp [MZ.advance,meanExtension,s.2.isLt]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    have h := MZ.kernel_action (n+1) p (MZ.advance (n+1) p k (meanExtension Q f)) s
    simp only [← ih, Matrix.mulVec, dotProduct] at h
    exact h

theorem meanWithin_nat (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (hQ : ∀ w i,∑ a,Q w i a=1) (f g : Labels d → ℝ)
    (k : ℕ) (h0 : k≠0) (hk : k<n+1) :
    (∑ i ∈ Finset.range (n+1-k),
       MZ.mean p (fun w i => meanExtension Q f w i * meanExtension Q g w (i+k)) i) =
      within id (softWordLaw p Q) f g ⟨k-1,by omega⟩ := by
  rw [softWordLaw_within p Q hQ]
  unfold MZ.mean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  congr 1
  let F (i : ℕ) := meanExtension Q f w i * meanExtension Q g w (i+k)
  have hn : n+1-k = n-(k-1) := by omega
  rw [hn, ← Fin.sum_univ_eq_sum_range F]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : i.val < n+1 := by have := i.isLt; omega
  have h₂ : i.val+k < n+1 := by have := i.isLt; omega
  have h₃ : i.val+(k-1)+1=i.val+k := by omega
  simp [F,meanExtension,h₁,h₂,h₃,lowPos,highPos]

noncomputable def phaseQ (Q : W → Fin (n+1) → Labels d → ℝ) :
    Hidden W (n+1) → Labels d → ℝ := fun x => Q x.1 x.2

noncomputable def storedCorr (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (A : Matrix (Active (phaseQ Q)) (Active (phaseQ Q)) ℝ) (f g : Labels d → ℝ) : ℝ :=
  matrixPair (fun x => storedMass (phaseQ Q) (phi (n+1) p) x * f x.val.2)
    (fun x => g x.val.2) A

theorem storedCorr_nonzero (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (hQ0 : ∀ w i a,0≤Q w i a) (hQ : ∀ w i,∑ a,Q w i a=1)
    (f g : Labels d → ℝ) (k : ℕ) :
    storedCorr p Q (storedTick (phaseQ Q) (tick (n+1) p)^(k+1)) f g =
      MZ.lag (n+1) p (meanExtension Q f) (meanExtension Q g) (k+1) := by
  unfold storedCorr matrixPair
  simp only [←Finset.mul_sum,mul_assoc]
  change (∑ x,storedMass (phaseQ Q) (phi (n+1) p) x * (f x.val.2 *
      ((storedTick (phaseQ Q) (tick (n+1) p))^(k+1) *ᵥ (fun y => g y.val.2)) x)) = _
  rw [storedLag_positive_tick (Q := phaseQ Q) (fun i a => hQ0 i.1 i.2 a) (fun i => hQ i.1 i.2) _ _ k f g]
  unfold MZ.lag
  rw [←expectation_old]
  apply Finset.sum_congr rfl
  intro i _
  change phi (n+1) p i * (emissionMean (Q i.1) f i.2 * (tick (n+1) p^(k+1) *ᵥ (fun j : Hidden W (n+1) => emissionMean (Q j.1) g j.2)) i) = _
  rw [tick_pow_mean p Q g]
  simp [phaseQ,emissionMean,meanExtension,i.2.isLt]

theorem storedCorr_zero (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (hQ0 : ∀ w i a,0≤Q w i a) (hQ : ∀ w i,∑ a,Q w i a=1)
    (π f g : Labels d → ℝ) (hm : ∀ i a,massAt id (softWordLaw p Q) i a=π a) :
    storedCorr p Q (storedTick (phaseQ Q) (tick (n+1) p)^0) f g =
      ∑ a,π a*(f a*g a) := by
  unfold storedCorr matrixPair
  simp only [pow_zero,←Finset.mul_sum,mul_assoc]
  change (∑ x,storedMass (phaseQ Q) (phi (n+1) p) x * (f x.val.2 *
    ((1 : Matrix (Active (phaseQ Q)) (Active (phaseQ Q)) ℝ) *ᵥ (fun y => g y.val.2)) x)) = _
  rw [Matrix.one_mulVec,stored_weighted_sum]
  rw [emit_label (Q := phaseQ Q) (fun i a => hQ0 i.1 i.2 a) (fun a => f a*g a)]
  change (∑ i : Hidden W (n+1),phi (n+1) p i*emissionMean (phaseQ Q) (fun a => f a*g a) i) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hs (i : Fin (n+1)) :
      (∑ w,phi (n+1) p (w,i)*emissionMean (Q w) (fun a => f a*g a) i) =
        (∑ a,π a*(f a*g a))/(n+1:ℝ) := by
    simp only [phi,div_mul_eq_mul_div,←Finset.sum_div,emissionMean,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [←mul_assoc,←Finset.sum_mul,←softWordLaw_marginal p Q hQ,hm,Nat.cast_add,Nat.cast_one]
  change (∑ i : Fin (n+1), ∑ w : W, phi (n+1) p (w,i)*emissionMean (Q w) (fun a => f a*g a) i) = _
  simp only [phaseQ,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem storedCorr_taper (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (hQ0 : ∀ w i a,0≤Q w i a) (hQ : ∀ w i,∑ a,Q w i a=1)
    (π f g : Labels d → ℝ) (hg : Centered π g)
    (hm : ∀ i a,massAt id (softWordLaw p Q) i a=π a) (k : ℕ) :
    storedCorr p Q (storedTick (phaseQ Q) (tick (n+1) p)^k) f g =
      if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag (softWordLaw p Q) π f g k else 0 := by
  cases k with
  | zero => simpa [finiteInputLag] using storedCorr_zero p Q hQ0 hQ π f g hm
  | succ k =>
    have hc := means_centered p Q hQ π g hm hg
    rw [storedCorr_nonzero p Q hQ0 hQ]
    by_cases hk : k+1<n+1
    · simp only [if_pos hk]
      suffices hcase : MZ.lag (n+1) p (meanExtension Q f) (meanExtension Q g) (k+1) =
          (1-((k+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*finiteInputLag (softWordLaw p Q) π f g (k+1) by
        simpa only [Nat.cast_add,Nat.cast_one] using hcase
      apply MZ.lag_taper _ _ _ _ hc (k+1) hk
      rw [meanWithin_nat p Q hQ f g (k+1) (by omega) hk]
      simp only [finiteInputLag,dif_neg (show k+1≠0 by omega),dif_pos hk]
      have hne : (((n+1-(k+1) : ℕ):ℝ)) ≠ 0 := by exact_mod_cast (show n+1-(k+1)≠0 by omega)
      field_simp [hne]
    · rw [if_neg hk]
      exact MZ.lag_zero_after _ _ _ _ hc _ (le_of_not_gt hk)

theorem storedCorr_poisson (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ)
    (hQ0 : ∀ w i a,0≤Q w i a) (hQ : ∀ w i,∑ a,Q w i a=1)
    (π f g : Labels d → ℝ) (hg : Centered π g)
    (hm : ∀ i a,massAt id (softWordLaw p Q) i a=π a) (h t : ℝ) :
    HasSum (fun k => poissonWeight (t/h) k *
      (if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag (softWordLaw p Q) π f g k else 0))
      (storedCorr p Q (transition (storedTick (phaseQ Q) (tick (n+1) p)) h t) f g) := by
  have hh := matrixPair_poisson (storedTick (phaseQ Q) (tick (n+1) p)) h t
      (fun x => storedMass (phaseQ Q) (phi (n+1) p) x * f x.val.2)
      (fun x => g x.val.2)
  change HasSum (fun k => poissonWeight (t/h) k *
    storedCorr p Q (storedTick (phaseQ Q) (tick (n+1) p)^k) f g) _ at hh
  simpa only [storedCorr_taper p Q hQ0 hQ π f g hg hm] using hh

end MZSample
