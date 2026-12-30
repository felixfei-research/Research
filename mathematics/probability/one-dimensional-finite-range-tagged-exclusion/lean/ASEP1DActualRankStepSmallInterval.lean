import ASEP1DLocalJumpSmallInterval
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankStepSmallIntervalAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀T:NNReal,∃δ:ℝ,0<δ∧∀s t:NNReal,s≤t→t≤T→(t:ℝ)-(s:ℝ)<δ→
      rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
        (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t)=
          (actualOrderRank S a t-actualOrderRank S a s:ℤ):=by
  filter_upwards [actualRankStepJumpAE S hS ρ hρ hρ1 p hp,actualRankJump_formulaAE S hS ρ hρ hρ1 p hp,
    actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,
    asepFiniteRangeMarkedEnvRatVariationFiniteAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a hJ hRL hR hfinite
  let f:=actualRankStepRecord S a
  have hl:∀v:NNReal,0<v→∃b,leftConstantAt f v b:=by
    intro v hv
    obtain ⟨c,L,hc,hL,_⟩:=hJ v hv
    exact ⟨_,actualRankStepRecord_left S a v hv c L hc hL (hRL v hv).1⟩
  have hr:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v:=by
    intro v
    exact actualRankStepRecord_right S a v (fun x=>asepFiniteRangeMarkedEnvRightLocallyConstant _ a x v hfinite) (hR.2 v)
  intro T
  obtain ⟨δ,hδ,hsmall⟩:=locallyRegular_smallInterval f T hl hr
  refine ⟨δ,hδ,fun s t hs ht hst=>?_⟩
  rcases hsmall s t hs ht hst with hn|⟨j,hsj,hjt,hjj,huni⟩
  · have he:f s=f t:=locallyRegular_noJumpConstant f s t hs hl hr hn
    have he1:rankStepProjection S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)=
      rankStepProjection S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t):=congrArg Prod.fst he
    have he2:actualOrderRank S a s=actualOrderRank S a t:=congrArg Prod.snd he
    rw [rankStepProjection_test_eq S _ (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t) _ _ he1 rfl,rankStepTest_self,he2,sub_self,Int.cast_zero]
  · obtain ⟨c,L,hc,hL,he⟩:=hJ j ((zero_le s).trans_lt hsj)
    have hleft:=actualRankStepRecord_left S a j ((zero_le s).trans_lt hsj) c L hc hL (hRL j ((zero_le s).trans_lt hsj)).1
    obtain ⟨h1,h2⟩:=locallyRegular_singleJumpEndpoints f s j t hsj hjt hl hr huni hleft
    have h11:rankStepProjection S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)=rankStepProjection S (L,c):=congrArg Prod.fst h1
    have h21:rankStepProjection S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t)=
      rankStepProjection S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a j):=congrArg Prod.fst h2
    have h12:actualOrderRank S a s=rankBefore S a j:=congrArg Prod.snd h1
    have h22:actualOrderRank S a t=actualOrderRank S a j:=congrArg Prod.snd h2
    rw [rankStepProjection_test_eq S _ (L,c) _ _ h11 h21,he,h12,h22]
#print axioms actualRankStepSmallIntervalAE
end
end ASEP1D
