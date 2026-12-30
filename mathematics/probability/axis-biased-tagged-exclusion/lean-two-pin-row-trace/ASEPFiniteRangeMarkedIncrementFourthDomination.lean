import ASEPFiniteRangeMarkedIncrementExpDomination
import ASEPFiniteRangeMarkedCountSquareDomination
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepNatFourthExpBound (n:ℕ):n^4≤256*2^n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    by_cases hn:n≤5
    · interval_cases n <;> norm_num
    · have h6:6≤n:=by omega
      have H: (n+1)^4≤2*n^4:=by
        have h:(n:ℤ)≥6:=by exact_mod_cast h6
        have h2:(n:ℤ)^2≥36:=by nlinarith
        have h3:(n:ℤ)^3≥216:=by nlinarith [mul_nonneg (show 0≤(n:ℤ)-6 by omega) (show 0≤(n:ℤ)^2 by positivity)]
        have h4:(n:ℤ)^4≥6*(n:ℤ)^3:=by nlinarith [mul_nonneg (show 0≤(n:ℤ)-6 by omega) (show 0≤(n:ℤ)^3 by positivity)]
        have h5:(n:ℤ)^3≥6*(n:ℤ)^2:=by nlinarith [mul_nonneg (show 0≤(n:ℤ)-6 by omega) (show 0≤(n:ℤ)^2 by positivity)]
        have H':((n:ℤ)+1)^4≤2*(n:ℤ)^4:=by nlinarith
        exact_mod_cast H'
      rw [pow_succ (2:ℕ) n]
      omega

def asepFiniteRangeMarkedIncrementFourthTrunc (D:Finset Site) (c m:ℕ) (v:ASEPFiniteRangeCountRegister D):ℂ:=
  ((min (asepFiniteRangeCountTotal D v-c) m)^4:ℕ)

theorem asepFiniteRangeMarkedIncrementFourthTruncBound (D:Finset Site) (c m:ℕ) (v:ASEPFiniteRangeCountRegister D):
    ‖asepFiniteRangeMarkedIncrementFourthTrunc D c m v‖≤(m:ℝ)^4:=by
  unfold asepFiniteRangeMarkedIncrementFourthTrunc
  rw [Complex.norm_natCast]
  exact_mod_cast (pow_le_pow_left' (min_le_right (asepFiniteRangeCountTotal D v-c) m) 4)

def asepFiniteRangeMarkedIncrementFourthTruncSup (D:Finset Site) (c m:ℕ):asepFiniteRangeMarkedSupClosure D:=
  asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedIncrementFourthTrunc D c m) ((m:ℝ)^4) (asepFiniteRangeMarkedIncrementFourthTruncBound D c m)

theorem asepFiniteRangeMarkedIncrementFourthTruncSupApply (D:Finset Site) (c m:ℕ) (u:ASEPFiniteRangeMarkedState D):
    ((asepFiniteRangeMarkedIncrementFourthTruncSup D c m).1 u).re=((min (asepFiniteRangeMarkedTotalCount D u-c) m)^4:ℕ):=by
  unfold asepFiniteRangeMarkedIncrementFourthTruncSup
  rw [asepFiniteRangeMarkedCountSupApply D]
  exact Complex.natCast_re _

theorem asepFiniteRangeMarkedIncrementFourthTruncDomination (D:Finset Site) (c m:ℕ) (u:ASEPFiniteRangeMarkedState D):
    ((asepFiniteRangeMarkedIncrementFourthTruncSup D c m).1 u).re≤256*(asepFiniteRangeMarkedIncrementExp D c u).re:=by
  rw [asepFiniteRangeMarkedIncrementFourthTruncSupApply]
  have H:(min (asepFiniteRangeMarkedTotalCount D u-c) m)^4≤256*2^(asepFiniteRangeMarkedTotalCount D u-c):=
    (pow_le_pow_left' (min_le_left _ _) 4).trans (asepNatFourthExpBound _)
  change ((min (asepFiniteRangeMarkedTotalCount D u-c) m)^4:ℕ)≤256*(2:ℝ)^(asepFiniteRangeMarkedTotalCount D u-c)
  exact_mod_cast H

theorem asepFiniteRangeMarkedIncrementFourthInfiniteDomination (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (c m:ℕ) (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D):
    ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedIncrementFourthTruncSup D c m)).1 u).re≤
      Real.exp ((∑i∈D,p i)*t)*256*(asepFiniteRangeMarkedIncrementExp D c u).re:=by
  let F:=asepFiniteRangeMarkedIncrementFourthTruncSup D c m
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have H':=Complex.continuous_re.continuousAt.tendsto.comp H
  apply le_of_tendsto H'
  filter_upwards with n
  change ((asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1) u).re≤_
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply D]
  exact asepFiniteRangeMarkedPoissonIncrementDomination D c p hp _ F.1 ‖F.1‖ (lp.norm_apply_le_norm (by simp) F.1) 256 (by norm_num) (asepFiniteRangeMarkedIncrementFourthTruncDomination D c m) t ht u

#print axioms asepNatFourthExpBound
#print axioms asepFiniteRangeMarkedIncrementFourthTruncBound
#print axioms asepFiniteRangeMarkedIncrementFourthTruncSupApply
#print axioms asepFiniteRangeMarkedIncrementFourthTruncDomination
#print axioms asepFiniteRangeMarkedIncrementFourthInfiniteDomination
end
end ASEPTwoPin
