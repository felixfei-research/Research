import ASEPActualPalmCylinderSetMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmCylinderFiniteCoverMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s)
    (t:ℕ→Set (Site→Bool)) (ht:∀n,ActualPalmCylinderSet (t n)) (I:Finset ℕ) (hcover:s⊆⋃i∈I,t i):
    actualPalmCylinderSetMass ρ hρ hρ1 s≤∑i∈I,actualPalmCylinderSetMass ρ hρ hρ1 (t i):=by
  let F:=actualPalmCylinderIndicator s hs
  let H:=fun i=>actualPalmCylinderIndicator (t i) (ht i)
  let M:=actualPalmSupMean ρ hρ hρ1
  have hP:∀η,0≤(((∑i∈I,H i)-F:actualPalmCylinderSupClosure).1 η).re:=by
    intro η
    change 0≤(((∑i∈I,H i)-F:actualPalmCylinderSupClosure).1 η).re
    rw [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply,Complex.sub_re,sub_nonneg]
    have he:((∑i∈I,H i:actualPalmCylinderSupClosure).1 η).re=∑i∈I,((H i).1 η).re:=by
      rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply,Complex.re_sum]
    rw [he]
    unfold F H
    simp_rw [actualPalmCylinderIndicatorApply]
    by_cases h:η∈s
    · obtain ⟨i,hi,hη⟩:=mem_iUnion₂.mp (hcover h)
      have hh:(if η∈t i then (1:ℂ) else 0).re≤∑j∈I,(if η∈t j then (1:ℂ) else 0).re:=
        Finset.single_le_sum (f:=fun j=>(if η∈t j then (1:ℂ) else 0).re) (fun j _=>by by_cases hh:η∈t j <;> simp [hh]) hi
      simpa [h,hη] using hh
    · simp only [if_neg h,Complex.zero_re]
      exact Finset.sum_nonneg (fun j _=>by by_cases hh:η∈t j <;> simp [hh])
  have hh:=actualPalmSupMeanPositive ρ hρ hρ1 ((∑i∈I,H i)-F) hP
  change 0≤(M ((∑i∈I,H i)-F)).re at hh
  rw [map_sub,Complex.sub_re,sub_nonneg,map_sum,Complex.re_sum] at hh
  unfold actualPalmCylinderSetMass
  rw [dif_pos hs]
  simp_rw [dif_pos (ht _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>actualPalmCylinderSetMassNonnegMean ρ hρ hρ1 _ (ht i))]
  exact ENNReal.ofReal_le_ofReal hh

def actualPalmBernoulliOuterMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):OuterMeasure (Site→Bool):=
  OuterMeasure.ofFunction (actualPalmCylinderSetMass ρ hρ hρ1) (actualPalmCylinderSetMassEmpty ρ hρ hρ1)

theorem actualPalmBernoulliOuterCylinderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmBernoulliOuterMeasure ρ hρ hρ1 s=actualPalmCylinderSetMass ρ hρ hρ1 s:=by
  apply le_antisymm (OuterMeasure.ofFunction_le s)
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t=>le_iInf fun hcover=>?_ 
  by_cases h:∀n,ActualPalmCylinderSet (t n)
  · obtain ⟨I,hI⟩:=(actualPalmCylinderSetCompact hs).elim_finite_subcover t (fun i=>actualPalmCylinderSetOpen (h i)) hcover
    exact (actualPalmCylinderFiniteCoverMass ρ hρ hρ1 s hs t h I hI).trans (ENNReal.sum_le_tsum I)
  · push_neg at h
    obtain ⟨n,hn⟩:=h
    have H:actualPalmCylinderSetMass ρ hρ hρ1 (t n)=⊤:=by unfold actualPalmCylinderSetMass;rw [dif_neg hn]
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨n,H⟩]
    exact le_top

theorem actualPalmBernoulliOuterCylinderMeasurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    @MeasurableSet _ (actualPalmBernoulliOuterMeasure ρ hρ hρ1).caratheodory s:=
  OuterMeasure.ofFunction_caratheodory (actualPalmCylinderSetMassSplit ρ hρ hρ1 s · hs)

theorem actualPalmCylinderSetMassUniv (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    actualPalmCylinderSetMass ρ hρ hρ1 univ=1:=by
  have hs:ActualPalmCylinderSet (univ:Set (Site→Bool)):=⟨∅,fun _ _ _=>Iff.rfl⟩
  unfold actualPalmCylinderSetMass
  rw [dif_pos hs]
  let g:Finset Site→ℂ:=fun A=>if A=∅ then 1 else 0
  have hg:∀A,¬A⊆∅→g A=0:=by intro A h;have H:A≠∅:=fun he=>h (by simp [he]);simp [g,H]
  have H:actualPalmCylinderIndicator univ hs=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) ∅ g:=by
    apply Subtype.ext;apply lp.ext;funext η
    rw [actualPalmCylinderIndicatorApply]
    rw [actualPalmSupCylinderClosedVectorEval]
    simp [actualCylinderEval,g]
  rw [H,actualPalmSupMeanCylinder ρ hρ hρ1 _ _ hg]
  simp [g]
#print axioms actualPalmCylinderFiniteCoverMass
#print axioms actualPalmBernoulliOuterCylinderExact
#print axioms actualPalmBernoulliOuterCylinderMeasurable
#print axioms actualPalmCylinderSetMassUniv
end
end ASEPTwoPin
