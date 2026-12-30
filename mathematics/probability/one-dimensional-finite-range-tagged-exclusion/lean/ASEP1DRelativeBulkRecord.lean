import ASEP1DRelativeBulkMeshMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
abbrev RelativeBulkRecord (S:Finset ℤ):Type:=Bool×Bool×ASEPFiniteRangeCountRegister (embeddedSupport S)
def relativeBulkProjection (S:Finset ℤ) (b w:ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):RelativeBulkRecord S:=
  (lineConfig u.1 (squeeze b),lineConfig u.1 (squeeze (b+w)),u.2)
def relativeBulkRecordTest (S:Finset ℤ) (b w:ℤ) (u v:RelativeBulkRecord S):ℝ:=
  if b≠0∧b+w≠0∧u.1=true∧u.2.1=false∧v.1=false∧v.2.1=true∧v.2.2=u.2.2 then 1 else 0
theorem relativeBulkRecordTest_exact (S:Finset ℤ) (b w:ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    relativeBulkRecordTest S b w (relativeBulkProjection S b w u) (relativeBulkProjection S b w v)=relativeBulkCountTest S b w u v:=by
  unfold relativeBulkRecordTest relativeBulkProjection relativeBulkCountTest bulkStepMatch bulkGate
  dsimp only
  have he:b+w=0↔b= -w:=by omega
  by_cases h:b=0∨b= -w
  · have hn:¬(b≠0∧b+w≠0∧lineConfig u.1 (squeeze b)=true∧lineConfig u.1 (squeeze (b+w))=false∧lineConfig v.1 (squeeze b)=false∧lineConfig v.1 (squeeze (b+w))=true∧v.2=u.2):=by
      intro H;exact h.elim H.1 (fun hh=>H.2.1 (he.mpr hh))
    simp [h,hn]
  · have hb:b≠0:=fun e=>h (Or.inl e)
    have hc:b+w≠0:=fun e=>h (Or.inr (he.mp e))
    simp only [h,if_false,hb,hc,true_and,Bool.and_eq_true,Bool.not_eq_true]
    split_ifs <;> simp_all <;> tauto
theorem relativeBulkRecordTest_self (S:Finset ℤ) (b w:ℤ) (u:RelativeBulkRecord S):
    relativeBulkRecordTest S b w u u=0:=by
  unfold relativeBulkRecordTest
  apply if_neg
  intro H
  exact Bool.noConfusion (H.2.2.1.symm.trans H.2.2.2.2.1)
def actualRelativeBulkRecord (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):RelativeBulkRecord S:=
  relativeBulkProjection S b w (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t)
theorem actualRelativeBulkRecord_locallyRegAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃v,leftConstantAt (actualRelativeBulkRecord S b w a) t v)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualRelativeBulkRecord S b w a v=actualRelativeBulkRecord S b w a t):=by
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp),
    asepFiniteRangeMarkedEnvRatVariationFiniteAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a ha hf
  constructor
  · intro t ht
    obtain ⟨c,L,hc,hL,_⟩:=ha t ht
    obtain ⟨l,hl,hZ⟩:=hc
    obtain ⟨r,hr,hA⟩:=hL (lineSite (squeeze b))
    obtain ⟨s,hs,hB⟩:=hL (lineSite (squeeze (b+w)))
    refine ⟨relativeBulkProjection S b w (L,c),max l (max r s),max_lt hl (max_lt hr hs),fun v hv hvt=>?_⟩
    unfold actualRelativeBulkRecord relativeBulkProjection
    apply Prod.ext
    · exact hA v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hv) hvt
    · apply Prod.ext
      · exact hB v (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hv) hvt
      · exact hZ v ((le_max_left _ _).trans_lt hv) hvt
  · intro t
    obtain ⟨l,hl,hZ⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant (embeddedSupport S) a t
    obtain ⟨r,hr,hA⟩:=asepFiniteRangeMarkedEnvRightLocallyConstant (embeddedSupport S) a (lineSite (squeeze b)) t hf
    obtain ⟨s,hs,hB⟩:=asepFiniteRangeMarkedEnvRightLocallyConstant (embeddedSupport S) a (lineSite (squeeze (b+w))) t hf
    refine ⟨min l (min r s),lt_min hl (lt_min hr hs),fun v hv hvt=>?_⟩
    unfold actualRelativeBulkRecord relativeBulkProjection
    apply Prod.ext
    · exact hA v hv (hvt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · apply Prod.ext
      · exact hB v hv (hvt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      · exact hZ v hv (hvt.trans_le (min_le_left _ _))
#print axioms relativeBulkRecordTest_exact
#print axioms relativeBulkRecordTest_self
#print axioms actualRelativeBulkRecord_locallyRegAE
end
end ASEP1D
