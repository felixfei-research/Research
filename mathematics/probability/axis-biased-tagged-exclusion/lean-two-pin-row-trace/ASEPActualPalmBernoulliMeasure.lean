import ASEPActualPalmCylinderOuterMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmCylinderSetMeasurable {s:Set (Site→Bool)} (hs:ActualPalmCylinderSet s):MeasurableSet s:=by
  obtain ⟨V,hV⟩:=hs
  let U:=fun a:({x:Site//x∈V}→Bool)=>{η:Site→Bool|∀x: {x:Site//x∈V},η x=a x}
  have hU:∀a,MeasurableSet (U a):=by
    intro a
    have H:U a=⋂x:{x:Site//x∈V},(fun η:Site→Bool=>η x) ⁻¹' {a x}:=by ext η;simp [U]
    rw [H]
    exact MeasurableSet.iInter (fun x=>(measurable_pi_apply x.1) (measurableSet_singleton _))
  have he:s=⋃a:{a:({x:Site//x∈V}→Bool)//actualCylinderMaskExtend V a∈s},U a:=by
    ext η;constructor
    · intro hη
      let a:({x:Site//x∈V}→Bool):=fun x=>η x
      have H:actualCylinderMaskExtend V a∈s:=(hV η _ (fun x hx=>by simp [actualCylinderMaskExtend,hx,a])).mp hη
      exact mem_iUnion.mpr ⟨⟨a,H⟩,fun _=>rfl⟩
    · intro hη;obtain ⟨a,ha⟩:=mem_iUnion.mp hη
      exact (hV η _ (fun x hx=>by simpa [actualCylinderMaskExtend,hx] using ha ⟨x,hx⟩)).mpr a.2
  rw [he]
  exact MeasurableSet.iUnion (fun a=>hU a)

theorem actualPalmBernoulliPiCaratheodory (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    (inferInstance:MeasurableSpace (Site→Bool))≤(actualPalmBernoulliOuterMeasure ρ hρ hρ1).caratheodory:=by
  change MeasurableSpace.pi≤_
  unfold MeasurableSpace.pi
  apply iSup_le
  intro x s hs
  obtain ⟨t,ht,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hs
  apply actualPalmBernoulliOuterCylinderMeasurable ρ hρ hρ1
  exact ⟨{x},fun η ξ h=>by simpa [Set.mem_preimage] using congrArg (fun z:Bool=>z∈t) (h x (Finset.mem_singleton_self _)) |>.to_iff⟩

def actualPalmBernoulliMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure (Site→Bool):=
  (actualPalmBernoulliOuterMeasure ρ hρ hρ1).toMeasure (actualPalmBernoulliPiCaratheodory ρ hρ hρ1)

theorem actualPalmBernoulliMeasureCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmBernoulliMeasure ρ hρ hρ1 s=actualPalmCylinderSetMass ρ hρ hρ1 s:=by
  unfold actualPalmBernoulliMeasure OuterMeasure.toMeasure
  rw [Measure.ofMeasurable_apply s (actualPalmCylinderSetMeasurable hs)]
  exact actualPalmBernoulliOuterCylinderExact ρ hρ hρ1 s hs

theorem actualPalmBernoulliMeasureProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    IsProbabilityMeasure (actualPalmBernoulliMeasure ρ hρ hρ1):=by
  constructor
  rw [actualPalmBernoulliMeasureCylinder ρ hρ hρ1 univ ⟨∅,fun _ _ _=>Iff.rfl⟩]
  exact actualPalmCylinderSetMassUniv ρ hρ hρ1

theorem actualPalmCylinderSetMassFiniteWeights (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (s:Set (Site→Bool)) (V:Finset Site)
    (hV:∀η ξ:Site→Bool,(∀x∈V,η x=ξ x)→(η∈s↔ξ∈s)):
    actualPalmBernoulliMeasure ρ hρ hρ1 s=ENNReal.ofReal (∑a:({x:Site//x∈V}→Bool),actualBernoulliProductWeight ρ a*(if actualCylinderMaskExtend V a∈s then 1 else 0)):=by
  let hs:ActualPalmCylinderSet s:=⟨V,hV⟩
  rw [actualPalmBernoulliMeasureCylinder ρ hρ hρ1 s hs]
  unfold actualPalmCylinderSetMass
  rw [dif_pos hs]
  let F:=fun a:({x:Site//x∈V}→Bool)=>if actualCylinderMaskExtend V a∈s then (1:ℂ) else 0
  let g:=actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) V F
  have hG:∀B,¬B⊆V→g B=0:=actualCylinderCoefficientSupport _ _ _ _
  have hEq:actualPalmCylinderIndicator s hs=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g:=by
    apply Subtype.ext;apply lp.ext;funext η
    rw [actualPalmCylinderIndicatorApply,actualPalmSupCylinderClosedVectorEval]
    unfold g
    rw [actualCylinderObservableReconstruct ρ _ (Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))) (Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)))]
    unfold F
    rw [hV η (actualCylinderMaskExtend V (fun x=>η x.1)) (fun x hx=>by simp [actualCylinderMaskExtend,hx])]
  rw [hEq,actualPalmSupMeanCylinder ρ hρ hρ1 V g hG,←actualPalmCylinderMeanWeight ρ hρ hρ1 V g hG,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have he:=congrArg (fun Q:actualPalmCylinderSupClosure=>Q.1 (actualCylinderMaskExtend V a)) hEq
  change (actualPalmCylinderIndicator s hs).1 (actualCylinderMaskExtend V a)=(actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g).1 (actualCylinderMaskExtend V a) at he
  rw [actualPalmCylinderIndicatorApply,actualPalmSupCylinderClosedVectorEval] at he
  rw [←he,Complex.mul_re]
  by_cases h:actualCylinderMaskExtend V a∈s <;> simp [h]
#print axioms actualPalmCylinderSetMeasurable
#print axioms actualPalmBernoulliPiCaratheodory
#print axioms actualPalmBernoulliMeasureCylinder
#print axioms actualPalmBernoulliMeasureProbability
#print axioms actualPalmCylinderSetMassFiniteWeights
end
end ASEPTwoPin
