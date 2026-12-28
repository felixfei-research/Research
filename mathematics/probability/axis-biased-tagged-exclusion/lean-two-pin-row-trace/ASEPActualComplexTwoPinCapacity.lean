import ASEPActualGlobalTwoPinCapacity
import Mathlib.Analysis.Complex.Basic
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def complexExchangeEnergy (n:ℕ) (h:Finset Site→ℂ) : ℝ≥0∞ := by
  classical
  exact ∑' e: (Site×Site)×Finset Site,
    if neighbor e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal (‖h e.2-h (swapSet e.1.1 e.1.2 e.2)‖^2) else 0

def complexPinMass (n:ℕ) (h:Finset Site→ℂ) (a b:Site) : ℝ≥0∞ := by
  classical
  exact ∑' B:Finset Site, if B.card=n ∧ a∈B ∧ b∈B then ENNReal.ofReal (‖h B‖^2) else 0

theorem norm_exchange_le (n:ℕ) (h:Finset Site→ℂ) :
    globalExchangeEnergy n (fun B=>‖h B‖)≤complexExchangeEnergy n h := by
  classical
  unfold globalExchangeEnergy complexExchangeEnergy
  apply ENNReal.tsum_le_tsum; intro e
  split_ifs
  · apply ENNReal.ofReal_le_ofReal
    rw [←sq_abs (‖h e.2‖-‖h (swapSet e.1.1 e.1.2 e.2)‖)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (abs_norm_sub_norm_le _ _)
  · rfl

/-- Actual point-pair trace on all finitely supported complex exclusion coefficients. -/
theorem actualComplexTwoPinFiniteSupport (n:ℕ) (h:Finset Site→ℂ) (S:Finset (Finset Site))
    (hcard:∀ B∈S,B.card=n) (hsupp:∀ B∉S,h B=0) (a b:Site) (hab:a≠b) :
    complexPinMass n h a b≤12*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  classical
  have hc:=actualTwoPinGlobal n (fun B=>‖h B‖) S hcard (fun B hB=>by simp [hsupp B hB]) a b hab
  have he : complexPinMass n h a b=ENNReal.ofReal (∑ B∈S, if a∈B ∧ b∈B then ‖h B‖^2 else 0) := by
    unfold complexPinMass
    rw [tsum_eq_sum (s:=S) (fun B hB=>by rw [hsupp B hB]; simp)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun B hB=>by split_ifs <;> positivity)]
    apply Finset.sum_congr rfl; intro B hB
    simp [hcard B hB]
    split_ifs <;> simp
  rw [he]
  exact hc.trans (mul_le_mul_left' (norm_exchange_le n h) _)

#print axioms norm_exchange_le
#print axioms actualComplexTwoPinFiniteSupport
end
end ASEPTwoPin
