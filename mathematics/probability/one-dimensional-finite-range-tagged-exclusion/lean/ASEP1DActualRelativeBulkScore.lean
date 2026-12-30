import ASEP1DRelativeBulkCountAdd
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 12000000
def actualRelativeBulkScore (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  relativeBulkRecordTest S b w (localLeftValue (actualRelativeBulkRecord S b w a) t) (actualRelativeBulkRecord S b w a t)
theorem actualRelativeBulkRecord_left (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (c:ASEPFiniteRangeCountRegister (embeddedSupport S)) (L:ActualPalmConfig)
    (hc:∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a v=c)
    (hL:∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=L x):
    localLeftValue (actualRelativeBulkRecord S b w a) t=relativeBulkProjection S b w (L,c):=by
  apply localLeftValue_eq
  obtain ⟨l,hl,hC⟩:=hc
  obtain ⟨r,hr,hA⟩:=hL (lineSite (squeeze b))
  obtain ⟨s,hs,hB⟩:=hL (lineSite (squeeze (b+w)))
  refine ⟨max l (max r s),max_lt hl (max_lt hr hs),fun v hv hvt=>?_⟩
  unfold actualRelativeBulkRecord relativeBulkProjection
  apply Prod.ext
  · exact hA v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hv) hvt
  · apply Prod.ext
    · exact hB v (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hv) hvt
    · exact hC v ((le_max_left _ _).trans_lt hv) hvt
theorem actualRelativeBulkScore_ofJoint (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (c:ASEPFiniteRangeCountRegister (embeddedSupport S)) (L:ActualPalmConfig)
    (hc:∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a v=c)
    (hL:∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=L x):
    actualRelativeBulkScore S b w a t=relativeBulkCountTest S b w (L,c) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t):=by
  rw [actualRelativeBulkScore,actualRelativeBulkRecord_left S b w a t c L hc hL]
  unfold actualRelativeBulkRecord
  exact relativeBulkRecordTest_exact S b w _ _
#print axioms actualRelativeBulkRecord_left
#print axioms actualRelativeBulkScore_ofJoint
end
end ASEP1D
