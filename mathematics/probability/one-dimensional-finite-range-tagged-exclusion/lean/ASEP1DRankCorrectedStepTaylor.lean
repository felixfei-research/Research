import ASEP1DRankStepSquareTransition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
def rankCorrectedStep (S:Finset ℤ) (F:(Site→Bool)→ℝ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):ℝ:=
  rankStepTest S u v+F v.1-F u.1
theorem rankCorrectedStep_bound (S:Finset ℤ) (F:(Site→Bool)→ℝ) (B:ℝ) (hB:∀η,|F η|≤B)
    (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    |rankCorrectedStep S F u v|≤rankStepBound S+2*B:=by
  unfold rankCorrectedStep
  calc
    _≤|rankStepTest S u v+F v.1|+|F u.1|:=abs_sub _ _
    _≤(|rankStepTest S u v|+|F v.1|)+|F u.1|:=add_le_add_right (abs_add_le _ _) _
    _≤_:=by linarith [rankStepTest_bound S u v,hB v.1,hB u.1]
theorem rankCorrectedStep_support (S:Finset ℤ) (F:(Site→Bool)→ℝ) (V:Finset Site)
    (hF:∀η ξ, (∀x∈V,η x=ξ x)→F η=F ξ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedSupport (embeddedSupport S) (rankStepSupport S ∪ V) (fun v=>(((rankCorrectedStep S F u v)^2:ℝ):ℂ)):=by
  intro η ξ c h
  have hR:=rankStep_support S u η ξ c (fun x hx=>h x (Finset.mem_union_left _ hx))
  have hR':rankStepTest S u (η,c)=rankStepTest S u (ξ,c):=Complex.ofReal_injective hR
  have hV:=hF η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))
  simp only [rankCorrectedStep,Prod.fst,hR',hV]
def rankCorrectedStepSquareObservable (S:Finset ℤ) (F:(Site→Bool)→ℝ) (V:Finset Site)
    (hF:∀η ξ, (∀x∈V,η x=ξ x)→F η=F ξ) (B:ℝ) (hB:∀η,|F η|≤B) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(((rankCorrectedStep S F u v)^2:ℝ):ℂ)) ((rankStepBound S+2*B)^2)
    (fun v=>by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have H:=rankCorrectedStep_bound S F B hB u v
      exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨rankStepSupport S ∪ V,rankCorrectedStep_support S F V hF u⟩⟩
#print axioms rankCorrectedStep_bound
#print axioms rankCorrectedStep_support
#print axioms rankCorrectedStepSquareObservable
end
end ASEP1D
