import ASEPActualPalmMarkedNoCountJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedTransitionNoCountLower (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState):
    ENNReal.ofReal (Real.exp (-(∑i:Fin 4,p i)*t))≤
      actualPalmMarkedTransitionMeasure p hp t ht u {z|z.2=u.2}:=by
  let A:Set ActualPalmMarkedState:={z|z.2=u.2}
  have hA:ActualPalmMarkedCylinderSet A:=⟨∅,fun _ _ _ _=>Iff.rfl⟩
  let F:=actualPalmMarkedSetIndicator A hA
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have HH:=Complex.continuous_re.continuousAt.tendsto.comp H
  have he:Real.exp (-(∑i:Fin 4,p i)*t)≤((actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u).re:=by
    apply ge_of_tendsto HH
    apply Eventually.of_forall
    intro n
    change _≤(actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u).re
    rw [actualPalmMarkedBoundedFiniteSemigroupApply]
    have hF:(F.1:ActualPalmMarkedObservable)=fun z=>if z.2=u.2 then 1 else 0:=by funext z;rw [actualPalmMarkedSetIndicatorApply]; by_cases h:z.2=u.2 <;> simp [A,h]
    rw [hF]
    exact actualPalmMarkedPoissonNoCountLower p hp _ u.2 u rfl t ht
  rw [actualPalmMarkedTransitionCylinder p hp t ht u A hA]
  exact ENNReal.ofReal_le_ofReal he

theorem actualPalmMarkedTransitionCountChangeBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState):
    actualPalmMarkedTransitionMeasure p hp t ht u {z|z.2≠u.2}≤ENNReal.ofReal ((∑i:Fin 4,p i)*t):=by
  let μ:=actualPalmMarkedTransitionMeasure p hp t ht u
  haveI:=actualPalmMarkedTransitionProbability p hp t ht u
  let A:Set ActualPalmMarkedState:={z|z.2=u.2}
  have hm:MeasurableSet A:=actualPalmMarkedCylinderSetMeasurable A ⟨∅,fun _ _ _ _=>Iff.rfl⟩
  have H:=actualPalmMarkedTransitionNoCountLower p hp t ht u
  have hfin:μ A≠⊤:=measure_ne_top _ _
  change μ Aᶜ≤_
  rw [measure_compl hm hfin,measure_univ]
  have hP:0≤(∑i:Fin 4,p i)*t:=mul_nonneg (Finset.sum_nonneg fun i _=>hp i) ht
  have hE:Real.exp (-(∑i:Fin 4,p i)*t)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  calc
    _≤1-ENNReal.ofReal (Real.exp (-(∑i:Fin 4,p i)*t)):=tsub_le_tsub_left H _
    _=ENNReal.ofReal (1-Real.exp (-(∑i:Fin 4,p i)*t)):=by rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one]
    _≤_:=ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(∑i:Fin 4,p i)*t)])

#print axioms actualPalmMarkedTransitionNoCountLower
#print axioms actualPalmMarkedTransitionCountChangeBound
end
end ASEPTwoPin
