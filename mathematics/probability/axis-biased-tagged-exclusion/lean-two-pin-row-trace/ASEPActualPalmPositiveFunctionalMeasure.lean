import ASEPActualPalmBernoulliSupIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000
def actualPalmPositiveContent (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (s:Set (Site→Bool)):ℝ≥0∞:=
  if hs:ActualPalmCylinderSet s then ENNReal.ofReal (M (actualPalmCylinderIndicator s hs)).re else ⊤

theorem actualPalmPositiveContentNonnegMean (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    0≤(M (actualPalmCylinderIndicator s hs)).re:=by
  apply hM
  intro η
  rw [actualPalmCylinderIndicatorApply];split_ifs <;> simp

theorem actualPalmPositiveContentFinite (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmPositiveContent M s≠⊤:=by unfold actualPalmPositiveContent;rw [dif_pos hs];exact ENNReal.ofReal_ne_top

theorem actualPalmPositiveContentEmpty (M:actualPalmCylinderSupClosure→L[ℂ]ℂ):actualPalmPositiveContent M ∅=0:=by
  have hs:ActualPalmCylinderSet (∅:Set (Site→Bool)):=⟨∅,fun _ _ _=>Iff.rfl⟩
  unfold actualPalmPositiveContent;rw [dif_pos hs]
  have he:actualPalmCylinderIndicator ∅ hs=0:=by apply Subtype.ext;apply lp.ext;funext η;rw [actualPalmCylinderIndicatorApply];simp
  rw [he,map_zero];simp

theorem actualPalmPositiveContentSplit (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re) (s t:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmPositiveContent M (t∩s)+actualPalmPositiveContent M (t\s)≤actualPalmPositiveContent M t:=by
  by_cases ht:ActualPalmCylinderSet t
  · have h1:=actualPalmCylinderSetInter ht hs
    have h2:ActualPalmCylinderSet (t\s):=actualPalmCylinderSetInter ht (actualPalmCylinderSetCompl hs)
    unfold actualPalmPositiveContent;rw [dif_pos h1,dif_pos h2,dif_pos ht,←ENNReal.ofReal_add (actualPalmPositiveContentNonnegMean M hM _ h1) (actualPalmPositiveContentNonnegMean M hM _ h2)]
    apply ENNReal.ofReal_le_ofReal
    rw [←Complex.add_re,←map_add]
    have he:actualPalmCylinderIndicator (t∩s) h1+actualPalmCylinderIndicator (t\s) h2=actualPalmCylinderIndicator t ht:=by
      apply Subtype.ext;apply lp.ext;funext η
      rw [Submodule.coe_add,lp.coeFn_add,Pi.add_apply,actualPalmCylinderIndicatorApply,actualPalmCylinderIndicatorApply,actualPalmCylinderIndicatorApply]
      simp only [Set.mem_inter_iff,Set.mem_diff]
      by_cases h:η∈s <;> by_cases h':η∈t <;> simp [h,h']
    rw [he]
  · unfold actualPalmPositiveContent;rw [dif_neg ht];exact le_top

theorem actualPalmPositiveFiniteCoverMass (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s)
    (t:ℕ→Set (Site→Bool)) (ht:∀n,ActualPalmCylinderSet (t n)) (I:Finset ℕ) (hcover:s⊆⋃i∈I,t i):
    actualPalmPositiveContent M s≤∑i∈I,actualPalmPositiveContent M (t i):=by
  let F:=actualPalmCylinderIndicator s hs
  let H:=fun i=>actualPalmCylinderIndicator (t i) (ht i)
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
  have hh:=hM ((∑i∈I,H i)-F) hP
  change 0≤(M ((∑i∈I,H i)-F)).re at hh
  rw [map_sub,Complex.sub_re,sub_nonneg,map_sum,Complex.re_sum] at hh
  unfold actualPalmPositiveContent
  rw [dif_pos hs]
  simp_rw [dif_pos (ht _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>actualPalmPositiveContentNonnegMean M hM _ (ht i))]
  exact ENNReal.ofReal_le_ofReal hh

def actualPalmPositiveOuterMeasure (M:actualPalmCylinderSupClosure→L[ℂ]ℂ):OuterMeasure (Site→Bool):=
  OuterMeasure.ofFunction (actualPalmPositiveContent M) (actualPalmPositiveContentEmpty M)

theorem actualPalmPositiveOuterCylinderExact (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmPositiveOuterMeasure M s=actualPalmPositiveContent M s:=by
  apply le_antisymm (OuterMeasure.ofFunction_le s)
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t=>le_iInf fun hcover=>?_ 
  by_cases h:∀n,ActualPalmCylinderSet (t n)
  · obtain ⟨I,hI⟩:=(actualPalmCylinderSetCompact hs).elim_finite_subcover t (fun i=>actualPalmCylinderSetOpen (h i)) hcover
    exact (actualPalmPositiveFiniteCoverMass M hM s hs t h I hI).trans (ENNReal.sum_le_tsum I)
  · push_neg at h
    obtain ⟨n,hn⟩:=h
    have H:actualPalmPositiveContent M (t n)=⊤:=by unfold actualPalmPositiveContent;rw [dif_neg hn]
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨n,H⟩]
    exact le_top

theorem actualPalmPositiveOuterCylinderMeasurable (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    @MeasurableSet _ (actualPalmPositiveOuterMeasure M).caratheodory s:=
  OuterMeasure.ofFunction_caratheodory (actualPalmPositiveContentSplit M hM s · hs)

theorem actualPalmPositivePiCaratheodory (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re):
    (inferInstance:MeasurableSpace (Site→Bool))≤(actualPalmPositiveOuterMeasure M).caratheodory:=by
  change MeasurableSpace.pi≤_
  unfold MeasurableSpace.pi
  apply iSup_le
  intro x s hs
  obtain ⟨t,ht,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hs
  apply actualPalmPositiveOuterCylinderMeasurable M hM
  exact ⟨{x},fun η ξ h=>by simpa [Set.mem_preimage] using congrArg (fun z:Bool=>z∈t) (h x (Finset.mem_singleton_self _)) |>.to_iff⟩

def actualPalmPositiveMeasure (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re):Measure (Site→Bool):=
  (actualPalmPositiveOuterMeasure M).toMeasure (actualPalmPositivePiCaratheodory M hM)

theorem actualPalmPositiveMeasureCylinder (M:actualPalmCylinderSupClosure→L[ℂ]ℂ) (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmPositiveMeasure M hM s=actualPalmPositiveContent M s:=by
  unfold actualPalmPositiveMeasure OuterMeasure.toMeasure
  rw [Measure.ofMeasurable_apply s (actualPalmCylinderSetMeasurable hs)]
  exact actualPalmPositiveOuterCylinderExact M hM s hs

theorem actualPalmPositiveMeasureProbability (M:actualPalmCylinderSupClosure→L[ℂ]ℂ)
    (hM:∀F:actualPalmCylinderSupClosure,(∀η,0≤(F.1 η).re)→0≤(M F).re)
    (h1:(M (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)).re=1):
    IsProbabilityMeasure (actualPalmPositiveMeasure M hM):=by
  constructor
  have H:ActualPalmCylinderSet (univ:Set (Site→Bool)):=⟨∅,fun _ _ _=>Iff.rfl⟩
  rw [actualPalmPositiveMeasureCylinder M hM univ H]
  unfold actualPalmPositiveContent;rw [dif_pos H,h1];simp
#print axioms actualPalmPositiveContentSplit
#print axioms actualPalmPositiveFiniteCoverMass
#print axioms actualPalmPositiveOuterCylinderExact
#print axioms actualPalmPositivePiCaratheodory
#print axioms actualPalmPositiveMeasureCylinder
#print axioms actualPalmPositiveMeasureProbability
end
end ASEPTwoPin
