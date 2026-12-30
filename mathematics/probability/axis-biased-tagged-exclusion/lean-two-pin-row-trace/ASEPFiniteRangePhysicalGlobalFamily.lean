import ASEPGenericJ1ConsistentHorizon
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepJ1PathExt {x y:ASEPJ1Path}(h:∀k t,x.eval k t=y.eval k t):x=y:=by
  cases x with
  | mk X=>cases y with
    | mk Y=>congr 1;funext k t;exact h k t
def asepFiniteRangePhysicalGlobalFamily (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D):ASEPJ1HorizonFamily:=
  ⟨fun n=>asepFiniteRangePhysicalHorizonCadlagPath D ρ p (asepJ1IntegerHorizon n) r z⟩
theorem asepFiniteRangePhysicalGlobalFamilyConsistent (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D):
    asepJ1ConsistentHorizon (asepFiniteRangePhysicalGlobalFamily D ρ p r z):=by
  intro n m h
  apply Subtype.ext
  change asepJ1TimeSubinterval _ (asepFiniteRangePhysicalHorizonCadlagPath D ρ p _ r z).val=_
  apply asepJ1PathExt
  intro k t
  change (asepFiniteRangePhysicalHorizonCadlagPath D ρ p (asepJ1IntegerHorizon m) r z).val.eval k (asepJ1PrefixTime (asepJ1HorizonFraction n m h) t)=
    (asepFiniteRangePhysicalHorizonCadlagPath D ρ p (asepJ1IntegerHorizon n) r z).val.eval k t
  rw [asepFiniteRangePhysicalHorizonCadlagEval D ρ p _ (asepJ1IntegerHorizonPos m),asepFiniteRangePhysicalHorizonCadlagEval D ρ p _ (asepJ1IntegerHorizonPos n),mul_assoc,mul_assoc,asepJ1HorizonFractionTime]
theorem asepFiniteRangePhysicalHorizonCadlagPathMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(H:NNReal)(r:ℝ):
    Measurable (asepFiniteRangePhysicalHorizonCadlagPath D ρ p H r):=
  (asepJ1CadlagScaleLipschitz _).continuous.measurable.comp (asepFiniteRangePhysicalCadlagPathMeasurable D ρ p _)
theorem asepFiniteRangePhysicalGlobalFamilyMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ):
    Measurable (asepFiniteRangePhysicalGlobalFamily D ρ p r):=
  asepJ1HorizonFamilyMeasurableOfCoordinates _ (fun n=>asepFiniteRangePhysicalHorizonCadlagPathMeasurable D ρ p _ r)
def asepBrownianGlobalFamily (x:ASEPBrownianVectorPath):ASEPJ1HorizonFamily:=
  ⟨fun n=>asepBrownianInfiniteHorizonPath (asepJ1IntegerHorizon n) x⟩
theorem asepBrownianGlobalFamilyConsistent (x:ASEPBrownianVectorPath):asepJ1ConsistentHorizon (asepBrownianGlobalFamily x):=by
  intro n m h
  apply Subtype.ext
  change asepJ1TimeSubinterval _ (asepBrownianInfiniteHorizonPath _ x).val=_
  unfold asepJ1TimeSubinterval asepBrownianInfiniteHorizonPath asepBrownianCadlagPath asepJ1ContinuousPath
  congr 1
  funext k t
  change asepContinuousVectorEval (asepBrownianInfiniteHorizonVector (asepJ1IntegerHorizon m) x) k (asepJ1PrefixTime (asepJ1HorizonFraction n m h) t)=
    asepContinuousVectorEval (asepBrownianInfiniteHorizonVector (asepJ1IntegerHorizon n) x) k t
  rw [asepBrownianInfiniteHorizonVectorEval,asepBrownianInfiniteHorizonVectorEval,asepJ1HorizonFractionTime]
theorem asepBrownianGlobalFamilyMeasurable:Measurable asepBrownianGlobalFamily:=
  asepJ1HorizonFamilyMeasurableOfCoordinates _ (fun n=>asepBrownianInfiniteHorizonPathMeasurable _)
def asepFiniteRangePhysicalInfinitePath (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D):ASEPJ1InfiniteCadlagPath:=
  ⟨asepFiniteRangePhysicalGlobalFamily D ρ p r z,asepFiniteRangePhysicalGlobalFamilyConsistent D ρ p r z⟩
def asepBrownianInfinitePath (x:ASEPBrownianVectorPath):ASEPJ1InfiniteCadlagPath:=
  ⟨asepBrownianGlobalFamily x,asepBrownianGlobalFamilyConsistent x⟩
theorem asepFiniteRangePhysicalInfinitePathMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ):Measurable (asepFiniteRangePhysicalInfinitePath D ρ p r):=
  (asepFiniteRangePhysicalGlobalFamilyMeasurable D ρ p r).subtype_mk
theorem asepBrownianInfinitePathMeasurable:Measurable asepBrownianInfinitePath:=asepBrownianGlobalFamilyMeasurable.subtype_mk
#print axioms asepJ1PathExt
#print axioms asepFiniteRangePhysicalGlobalFamilyConsistent
#print axioms asepFiniteRangePhysicalHorizonCadlagPathMeasurable
#print axioms asepFiniteRangePhysicalGlobalFamilyMeasurable
#print axioms asepBrownianGlobalFamilyConsistent
#print axioms asepBrownianGlobalFamilyMeasurable
#print axioms asepFiniteRangePhysicalInfinitePathMeasurable
#print axioms asepBrownianInfinitePathMeasurable
end
end ASEPTwoPin
