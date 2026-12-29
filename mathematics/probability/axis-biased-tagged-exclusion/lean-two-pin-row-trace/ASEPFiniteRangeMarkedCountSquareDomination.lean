import ASEPFiniteRangeMarkedCountQuadraticCovariation
import ASEPActualPalmMarkedCountSquareDomination
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedCountSquareTrunc (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (c:(ASEPFiniteRangeCountRegister D)):ℂ:=
  ((min (c i) m)^2:ℕ)

theorem asepFiniteRangeMarkedCountSquareTruncBound (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (c:(ASEPFiniteRangeCountRegister D)):
    ‖asepFiniteRangeMarkedCountSquareTrunc D i m c‖≤(m:ℝ)^2:=by
  unfold asepFiniteRangeMarkedCountSquareTrunc
  rw [Complex.norm_natCast]
  exact_mod_cast (pow_le_pow_left' (min_le_right (c i) m) 2)

def asepFiniteRangeMarkedCountSquareTruncSup (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ):asepFiniteRangeMarkedSupClosure D:=
  asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedCountSquareTrunc D i m) ((m:ℝ)^2) (asepFiniteRangeMarkedCountSquareTruncBound D i m)

theorem asepFiniteRangeMarkedCountSquareTruncSupApply (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedCountSquareTruncSup D i m).1 u).re=((min (u.2 i) m)^2:ℕ):=by
  unfold asepFiniteRangeMarkedCountSquareTruncSup
  rw [asepFiniteRangeMarkedCountSupApply D]
  exact Complex.natCast_re _

theorem asepFiniteRangeMarkedCountSquareTruncDomination (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedCountSquareTruncSup D i m).1 u).re≤2*(asepFiniteRangeMarkedCountExp D u).re:=by
  rw [asepFiniteRangeMarkedCountSquareTruncSupApply D]
  have hn:u.2 i≤asepFiniteRangeMarkedTotalCount D u:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  have H:(min (u.2 i) m)^2≤2*2^(asepFiniteRangeMarkedTotalCount D u):=
    (pow_le_pow_left' ((min_le_left _ _).trans hn) 2).trans (actualPalmCountSquareExpBound _)
  change ((min (u.2 i) m)^2:ℕ)≤2*(2:ℝ)^asepFiniteRangeMarkedTotalCount D u
  exact_mod_cast H

theorem asepFiniteRangeMarkedCountSquareInfiniteDomination (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ) (t:ℝ) (ht:0≤t) (u:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountSquareTruncSup D i m)).1 u).re≤
      Real.exp ((∑i∈D,p i)*t)*2*(asepFiniteRangeMarkedCountExp D u).re:=by
  let F:=asepFiniteRangeMarkedCountSquareTruncSup D i m
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have H':=Complex.continuous_re.continuousAt.tendsto.comp H
  apply le_of_tendsto H'
  filter_upwards with n
  change ((asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1) u).re≤_
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply D]
  exact asepFiniteRangeMarkedPoissonCountDomination D p hp _ F.1 ‖F.1‖ (lp.norm_apply_le_norm (by simp) F.1) 2 (by norm_num) (asepFiniteRangeMarkedCountSquareTruncDomination D i m) t ht u

#print axioms asepFiniteRangeMarkedCountSquareTruncBound
#print axioms asepFiniteRangeMarkedCountSquareTruncSupApply
#print axioms asepFiniteRangeMarkedCountSquareTruncDomination
#print axioms asepFiniteRangeMarkedCountSquareInfiniteDomination
end
end ASEPTwoPin
