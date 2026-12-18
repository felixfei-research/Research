import MZStationary

open scoped BigOperators Matrix Matrix.Norms.Operator
namespace MZCompletion

noncomputable def finiteInputLag {n d : ℕ} (q : Word n d → ℝ)
    (π f g : Fin (d+1) → ℝ) (k : ℕ) : ℝ :=
  if h0 : k=0 then ∑ a, π a*(f a*g a)
  else if hk : k<n+1 then within id q f g ⟨k-1,by omega⟩ / ((n+1-k : ℕ):ℝ)
  else 0

theorem within_eq_nat {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (f g : Fin (d+1) → ℝ)
    (k : ℕ) (h0 : k≠0) (hk : k<n+1) :
    (∑ i ∈ Finset.range (n+1-k),
       MZ.mean p (fun w i => extendLabel word f w i * extendLabel word g w (i+k)) i) =
      within word p f g ⟨k-1,by omega⟩ := by
  unfold MZ.mean within
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  congr 1
  let F (i : ℕ) := extendLabel word f w i * extendLabel word g w (i+k)
  have hn : n+1-k = n-(k-1) := by omega
  rw [hn, ← Fin.sum_univ_eq_sum_range F]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : i.val < n+1 := by have := i.isLt; omega
  have h₂ : i.val+k < n+1 := by have := i.isLt; omega
  have h₃ : k-1+1=k := by omega
  simp [F,extendLabel,h₁,h₂,h₃]

theorem readout_at_zero {W : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π f g : Fin (d+1) → ℝ)
    (hm : ∀ i a, massAt word p i a=π a) :
    readoutCorr word p (tick (n+1) p ^ 0) f g = ∑ a,π a*(f a*g a) := by
  rw [readoutCorr,pow_zero, Matrix.one_mulVec]
  rw [expectation,Fintype.sum_prod_type,Finset.sum_comm]
  unfold phi
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  have h (i : Fin (n+1)) :
      (∑ w, p w * (f (word w i) * g (word w i))) = ∑ a,π a*(f a*g a) := by
    rw [mean_as_mass word p i (fun a => f a*g a)]
    simp only [hm]
  simp_rw [h]
  simp [nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp

theorem actual_tick_taper {W : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (q : Word n d → ℝ)
    (π f g : Fin (d+1) → ℝ) (hπ : ∑ a,π a=1)
    (hf : Centered π f) (hg : Centered π g)
    (hmarg : ∀ i a, massAt word p i a=π a)
    (hmom : ∑ w,p w • feature π (word w) = target q π) (k : ℕ) :
    readoutCorr word p (tick (n+1) p ^ k) f g =
      if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag q π f g k else 0 := by
  by_cases h0 : k=0
  · subst k
    simpa [finiteInputLag] using readout_at_zero word p π f g hmarg
  · have hgc := mean_label_centered word p π g hmarg hg
    rw [readoutCorr_pow]
    by_cases hk : k<n+1
    · simp only [if_pos hk]
      suffices hcase : MZ.lag (n+1) p (extendLabel word f) (extendLabel word g) k =
          (1-(k:ℝ)/((n+1:ℕ):ℝ))*finiteInputLag q π f g k by
        simpa only [Nat.cast_add,Nat.cast_one] using hcase
      apply MZ.lag_taper _ _ _ _ hgc k hk
      rw [within_eq_nat word p f g k h0 hk,
        within_preserved word p q π f g hπ hf hg hmom]
      simp only [finiteInputLag,dif_neg h0,dif_pos hk]
      have hne : (((n+1-k : ℕ):ℝ)) ≠ 0 := by exact_mod_cast (show n+1-k ≠ 0 by omega)
      field_simp [hne]
    · rw [if_neg hk]
      exact MZ.lag_zero_after _ _ _ _ hgc k (le_of_not_gt hk)

end MZCompletion
