import ASEPActualPalmMarkedFiniteMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedTotalCount (u:ActualPalmMarkedState):ℕ:=∑i:Fin 4,u.2 i

theorem actualPalmMarkedTotalCountUpdate (a:ActualPalmArrowMark) (u:ActualPalmMarkedState):
    actualPalmMarkedTotalCount (actualPalmMarkedArrowUpdate a u)=actualPalmMarkedTotalCount u+
      (if a.2=none∧actualPalmArrowGate a u.1=true then 1 else 0):=by
  unfold actualPalmMarkedTotalCount
  simp_rw [actualPalmMarkedArrowCount]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases h:a.2=none∧actualPalmArrowGate a u.1=true
  · rw [if_pos h]
    have he:∀i:Fin 4,(if a.2=none∧a.1=i∧actualPalmArrowGate a u.1=true then (1:ℕ) else 0)=if a.1=i then 1 else 0:=by
      intro i;simp [h.1,h.2]
    rw [Finset.sum_congr rfl (fun i _=>he i)]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h' =>h ⟨h'.1,h'.2.2⟩)

def actualPalmMarkedCountExp (u:ActualPalmMarkedState):ℂ:=((2:ℝ)^actualPalmMarkedTotalCount u:ℝ)

theorem actualPalmMarkedCountExpBulk (i:Fin 4) (x:Site) (u:ActualPalmMarkedState):
    actualPalmMarkedCountExp (actualPalmMarkedArrowUpdate (i,some x) u)=actualPalmMarkedCountExp u:=by
  unfold actualPalmMarkedCountExp
  rw [actualPalmMarkedTotalCountUpdate]
  simp

theorem actualPalmMarkedCountExpTag (i:Fin 4) (u:ActualPalmMarkedState):
    (actualPalmMarkedCountExp (actualPalmMarkedArrowUpdate (i,none) u)).re≤2*(actualPalmMarkedCountExp u).re:=by
  unfold actualPalmMarkedCountExp
  rw [actualPalmMarkedTotalCountUpdate]
  by_cases h:actualPalmArrowGate (i,none) u.1=true
  · rw [if_pos (show ((i,none):ActualPalmArrowMark).2=none∧actualPalmArrowGate (i,none) u.1=true from ⟨rfl,h⟩)]
    change (2:ℝ)^(actualPalmMarkedTotalCount u+1)≤2*(2:ℝ)^actualPalmMarkedTotalCount u
    rw [pow_succ]
    exact le_of_eq (mul_comm _ _)
  · rw [if_neg (show ¬(((i,none):ActualPalmArrowMark).2=none∧actualPalmArrowGate (i,none) u.1=true) from fun z=>h z.2),add_zero]
    have H:0≤((2:ℝ)^actualPalmMarkedTotalCount u):=by positivity
    change (2:ℝ)^actualPalmMarkedTotalCount u≤2*(2:ℝ)^actualPalmMarkedTotalCount u
    linarith

theorem actualPalmMarkedArrowSumReMono (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F G:ActualPalmMarkedObservable) (h:∀u,(F u).re≤(G u).re) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowSum p S F u).re≤(actualPalmMarkedArrowSum p S G u).re:=by
  unfold actualPalmMarkedArrowSum
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun x _=>h _) (h _)) (hp i)

theorem actualPalmMarkedCountExpGenerator (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowSum p S actualPalmMarkedCountExp u).re≤
      (actualPalmFiniteArrowRate p S+∑i:Fin 4,p i)*(actualPalmMarkedCountExp u).re:=by
  unfold actualPalmMarkedArrowSum actualPalmFiniteArrowRate
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re]
  rw [←Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have H:=actualPalmMarkedCountExpTag i u
  simp_rw [actualPalmMarkedCountExpBulk]
  rw [Finset.sum_const,nsmul_eq_mul]
  push_cast
  have he:(p i*((S i).card+1)+p i)*(actualPalmMarkedCountExp u).re =
      p i*((S i).card*(actualPalmMarkedCountExp u).re+2*(actualPalmMarkedCountExp u).re):=by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_left H _) (hp i)

#print axioms actualPalmMarkedTotalCountUpdate
#print axioms actualPalmMarkedCountExpBulk
#print axioms actualPalmMarkedCountExpTag
#print axioms actualPalmMarkedArrowSumReMono
#print axioms actualPalmMarkedCountExpGenerator
end
end ASEPTwoPin
