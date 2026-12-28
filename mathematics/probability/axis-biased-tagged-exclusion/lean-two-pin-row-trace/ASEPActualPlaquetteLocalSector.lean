import ASEPActualPlaquetteFlux
open Finset BigOperators
namespace ASEPPlaquette
noncomputable section

theorem sector_count (n:ℕ) : (sector n).card≤16:=by
  unfold sector
  exact (Finset.card_filter_le _ _).trans_eq all_state_count

theorem centeredSkewTermBound (n:ℕ) (f g:State→ℂ) (i:Fin 4) (B:State) (hB:B∈sector n) :
    ‖if occupiedMove i B then star (g B-g (canonical n))*(f (lswap i B)-f (canonical n))-
      star (g (lswap i B)-g (canonical n))*(f B-f (canonical n)) else 0‖≤
      72*Real.sqrt (localEnergy n g)*Real.sqrt (localEnergy n f) := by
  have hcard:B.card=n:=by simpa [sector] using hB
  have hc:(lswap i B).card=n:=(lswap_card _ _).trans hcard
  have hg:=localPoincareSqrt n g B hcard
  have hg':=localPoincareSqrt n g (lswap i B) hc
  have hf:=localPoincareSqrt n f B hcard
  have hf':=localPoincareSqrt n f (lswap i B) hc
  split_ifs
  · apply (norm_sub_le _ _).trans
    simp only [norm_mul,norm_star]
    have h₁:=mul_le_mul hg hf' (norm_nonneg _) (by positivity)
    have h₂:=mul_le_mul hg' hf (norm_nonneg _) (by positivity)
    calc
      _ ≤ (6*Real.sqrt (localEnergy n g))*(6*Real.sqrt (localEnergy n f)) + (6*Real.sqrt (localEnergy n g))*(6*Real.sqrt (localEnergy n f)) := add_le_add h₁ h₂
      _ = _ := by ring
  · rw [norm_zero];positivity

/-- Actual finite exclusion plaquette skew sector bound, uniform over all canonical particle sectors. -/
theorem actualPlaquetteSector (n:ℕ) (f g:State→ℂ) :
    ‖localSkew n f g‖≤4608*Real.sqrt (localEnergy n g)*Real.sqrt (localEnergy n f) := by
  rw [localSkew_center n f g (g (canonical n)) (f (canonical n))]
  unfold localSkew
  apply (norm_sum_le _ _).trans
  have hsum : ∑ i:Fin 4,‖∑ B∈sector n,if occupiedMove i B then star (g B-g (canonical n))*(f (lswap i B)-f (canonical n))-
      star (g (lswap i B)-g (canonical n))*(f B-f (canonical n)) else 0‖≤
      ∑ _i:Fin 4,∑ _B∈sector n,72*Real.sqrt (localEnergy n g)*Real.sqrt (localEnergy n f) := by
    apply Finset.sum_le_sum;intro i hi
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun B hB=>centeredSkewTermBound n f g i B hB
  apply hsum.trans
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  calc
    _ ≤ 4*(16*(72*Real.sqrt (localEnergy n g)*Real.sqrt (localEnergy n f))) := by
      gcongr; exact_mod_cast sector_count n
    _ = _ := by ring

#print axioms actualPlaquetteSector
end
end ASEPPlaquette
