import ASEPFiniteRangeMarkedPoissonMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeMarkedTotalCount (D:Finset Site) (u:ASEPFiniteRangeMarkedState D):ℕ:=∑i:{z:Site // z∈D},u.2 i

theorem asepFiniteRangeMarkedTotalCountUpdate (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedTotalCount D (asepFiniteRangeMarkedArrowUpdate D a u)=asepFiniteRangeMarkedTotalCount D u+
      (if a.2=none∧a.1∈D∧asepFiniteRangeArrowGate a u.1=true then 1 else 0):=by
  unfold asepFiniteRangeMarkedTotalCount
  simp_rw [asepFiniteRangeMarkedArrowCount]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases h:a.2=none∧a.1∈D∧asepFiniteRangeArrowGate a u.1=true
  · rw [if_pos h]
    let j:{z:Site // z∈D}:=⟨a.1,h.2.1⟩
    rw [Finset.sum_eq_single j]
    · simp [j,h.1,h.2.2]
    · intro i hi hij
      apply if_neg
      intro H
      apply hij
      exact Subtype.ext H.2.1.symm
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro H
    apply h
    refine ⟨H.1,?_,H.2.2⟩
    rw [H.2.1]
    exact i.2

def asepFiniteRangeMarkedCountExp (D:Finset Site) (u:ASEPFiniteRangeMarkedState D):ℂ:=((2:ℝ)^asepFiniteRangeMarkedTotalCount D u:ℝ)

theorem asepFiniteRangeMarkedCountExpBulk (D:Finset Site) (i:Site) (x:Site) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedCountExp D (asepFiniteRangeMarkedArrowUpdate D (i,some x) u)=asepFiniteRangeMarkedCountExp D u:=by
  unfold asepFiniteRangeMarkedCountExp
  rw [asepFiniteRangeMarkedTotalCountUpdate]
  simp

theorem asepFiniteRangeMarkedCountExpTag (D:Finset Site) (i:Site) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedCountExp D (asepFiniteRangeMarkedArrowUpdate D (i,none) u)).re≤2*(asepFiniteRangeMarkedCountExp D u).re:=by
  unfold asepFiniteRangeMarkedCountExp
  rw [asepFiniteRangeMarkedTotalCountUpdate]
  split_ifs
  · change (2:ℝ)^(asepFiniteRangeMarkedTotalCount D u+1)≤2*(2:ℝ)^asepFiniteRangeMarkedTotalCount D u
    rw [pow_succ]
    exact le_of_eq (mul_comm _ _)
  · rw [add_zero]
    change (2:ℝ)^asepFiniteRangeMarkedTotalCount D u≤2*(2:ℝ)^asepFiniteRangeMarkedTotalCount D u
    linarith [show 0≤(2:ℝ)^asepFiniteRangeMarkedTotalCount D u by positivity]

theorem asepFiniteRangeMarkedArrowSumReMono (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F G:ASEPFiniteRangeMarkedObservable D) (h:∀u,(F u).re≤(G u).re) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowSum D p S F u).re≤(asepFiniteRangeMarkedArrowSum D p S G u).re:=by
  unfold asepFiniteRangeMarkedArrowSum
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun x _=>h _) (h _)) (hp i)

theorem asepFiniteRangeMarkedCountExpGenerator (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowSum D p S (asepFiniteRangeMarkedCountExp D) u).re≤
      (asepFiniteRangeFiniteArrowRate D p S+∑i∈D,p i)*(asepFiniteRangeMarkedCountExp D u).re:=by
  unfold asepFiniteRangeMarkedArrowSum asepFiniteRangeFiniteArrowRate
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re]
  rw [←Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have H:=asepFiniteRangeMarkedCountExpTag D i u
  simp_rw [asepFiniteRangeMarkedCountExpBulk]
  rw [Finset.sum_const,nsmul_eq_mul]
  push_cast
  have he:(p i*((S i).card+1)+p i)*(asepFiniteRangeMarkedCountExp D u).re =
      p i*((S i).card*(asepFiniteRangeMarkedCountExp D u).re+2*(asepFiniteRangeMarkedCountExp D u).re):=by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_left H _) (hp i)

#print axioms asepFiniteRangeMarkedTotalCountUpdate
#print axioms asepFiniteRangeMarkedCountExpBulk
#print axioms asepFiniteRangeMarkedCountExpTag
#print axioms asepFiniteRangeMarkedArrowSumReMono
#print axioms asepFiniteRangeMarkedCountExpGenerator
end
end ASEPTwoPin
