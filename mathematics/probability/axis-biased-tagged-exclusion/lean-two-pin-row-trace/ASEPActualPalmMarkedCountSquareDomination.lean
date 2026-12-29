import ASEPActualPalmMarkedCountQuadraticCovariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmCountSquareExpBound (n:ℕ):n^2≤2*2^n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    by_cases hn:3≤n
    · have H:(n+1)^2≤2*n^2:=by nlinarith
      calc
        (n+1)^2≤2*n^2:=H
        _≤2*(2*2^n):=Nat.mul_le_mul_left _ ih
        _=2*2^(n+1):=by rw [pow_succ];ring
    · interval_cases n <;> norm_num

def actualPalmMarkedCountSquareTrunc (i:Fin 4) (m:ℕ) (c:ActualPalmCountRegister):ℂ:=
  ((min (c i) m)^2:ℕ)

theorem actualPalmMarkedCountSquareTruncBound (i:Fin 4) (m:ℕ) (c:ActualPalmCountRegister):
    ‖actualPalmMarkedCountSquareTrunc i m c‖≤(m:ℝ)^2:=by
  unfold actualPalmMarkedCountSquareTrunc
  rw [Complex.norm_natCast]
  exact_mod_cast (pow_le_pow_left' (min_le_right (c i) m) 2)

def actualPalmMarkedCountSquareTruncSup (i:Fin 4) (m:ℕ):actualPalmMarkedSupClosure:=
  actualPalmMarkedCountSup (actualPalmMarkedCountSquareTrunc i m) ((m:ℝ)^2) (actualPalmMarkedCountSquareTruncBound i m)

theorem actualPalmMarkedCountSquareTruncSupApply (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    ((actualPalmMarkedCountSquareTruncSup i m).1 u).re=((min (u.2 i) m)^2:ℕ):=by
  unfold actualPalmMarkedCountSquareTruncSup
  rw [actualPalmMarkedCountSupApply]
  exact Complex.natCast_re _

theorem actualPalmMarkedCountSquareTruncDomination (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    ((actualPalmMarkedCountSquareTruncSup i m).1 u).re≤2*(actualPalmMarkedCountExp u).re:=by
  rw [actualPalmMarkedCountSquareTruncSupApply]
  have hn:u.2 i≤actualPalmMarkedTotalCount u:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  have H:(min (u.2 i) m)^2≤2*2^(actualPalmMarkedTotalCount u):=
    (pow_le_pow_left' ((min_le_left _ _).trans hn) 2).trans (actualPalmCountSquareExpBound _)
  change ((min (u.2 i) m)^2:ℕ)≤2*(2:ℝ)^actualPalmMarkedTotalCount u
  exact_mod_cast H

theorem actualPalmMarkedCountSquareInfiniteDomination (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ) (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState):
    ((actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountSquareTruncSup i m)).1 u).re≤
      Real.exp ((∑i:Fin 4,p i)*t)*2*(actualPalmMarkedCountExp u).re:=by
  let F:=actualPalmMarkedCountSquareTruncSup i m
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have H':=Complex.continuous_re.continuousAt.tendsto.comp H
  apply le_of_tendsto H'
  filter_upwards with n
  change ((actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1) u).re≤_
  rw [actualPalmMarkedBoundedFiniteSemigroupApply]
  exact actualPalmMarkedPoissonCountDomination p hp _ F.1 ‖F.1‖ (lp.norm_apply_le_norm (by simp) F.1) 2 (by norm_num) (actualPalmMarkedCountSquareTruncDomination i m) t ht u

#print axioms actualPalmCountSquareExpBound
#print axioms actualPalmMarkedCountSquareTruncBound
#print axioms actualPalmMarkedCountSquareTruncSupApply
#print axioms actualPalmMarkedCountSquareTruncDomination
#print axioms actualPalmMarkedCountSquareInfiniteDomination
end
end ASEPTwoPin
