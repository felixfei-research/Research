import ASEPFiniteRangeMarkedNoCountJump
import ASEPFiniteRangeMarkedCylinderEvents
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedTransitionNoCountLower (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:(ASEPFiniteRangeMarkedState D)):
    ENNReal.ofReal (Real.exp (-(∑i∈D,p i)*t))≤
      asepFiniteRangeMarkedTransitionMeasure D p hp t ht u {z|z.2=u.2}:=by
  let A:Set (ASEPFiniteRangeMarkedState D):={z|z.2=u.2}
  have hA:ASEPFiniteRangeMarkedCylinderSet D A:=⟨∅,fun _ _ _ _=>Iff.rfl⟩
  let F:=asepFiniteRangeMarkedSetIndicator D A hA
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have HH:=Complex.continuous_re.continuousAt.tendsto.comp H
  have he:Real.exp (-(∑i∈D,p i)*t)≤((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u).re:=by
    apply ge_of_tendsto HH
    apply Eventually.of_forall
    intro n
    change _≤(asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u).re
    rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
    have hF:(F.1:(ASEPFiniteRangeMarkedObservable D))=fun z=>if z.2=u.2 then 1 else 0:=by funext z;rw [asepFiniteRangeMarkedSetIndicatorApply]; by_cases h:z.2=u.2 <;> simp [A,h]
    rw [hF]
    exact asepFiniteRangeMarkedPoissonNoCountLower D p hp _ u.2 u rfl t ht
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u A hA]
  exact ENNReal.ofReal_le_ofReal he

theorem asepFiniteRangeMarkedTransitionCountChangeBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u {z|z.2≠u.2}≤ENNReal.ofReal ((∑i∈D,p i)*t):=by
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  haveI:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  let A:Set (ASEPFiniteRangeMarkedState D):={z|z.2=u.2}
  have hm:MeasurableSet A:=asepFiniteRangeMarkedCylinderSetMeasurable D A ⟨∅,fun _ _ _ _=>Iff.rfl⟩
  have H:=asepFiniteRangeMarkedTransitionNoCountLower D p hp t ht u
  have hfin:μ A≠⊤:=measure_ne_top _ _
  change μ Aᶜ≤_
  rw [measure_compl hm hfin,measure_univ]
  have hP:0≤(∑i∈D,p i)*t:=mul_nonneg (Finset.sum_nonneg fun i _=>hp i) ht
  have hE:Real.exp (-(∑i∈D,p i)*t)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  calc
    _≤1-ENNReal.ofReal (Real.exp (-(∑i∈D,p i)*t)):=tsub_le_tsub_left H _
    _=ENNReal.ofReal (1-Real.exp (-(∑i∈D,p i)*t)):=by rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one]
    _≤_:=ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(∑i∈D,p i)*t)])

#print axioms asepFiniteRangeMarkedTransitionNoCountLower
#print axioms asepFiniteRangeMarkedTransitionCountChangeBound
end
end ASEPTwoPin
