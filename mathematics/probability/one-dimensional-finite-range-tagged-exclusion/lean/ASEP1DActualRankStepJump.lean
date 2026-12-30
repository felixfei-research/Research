import ASEP1DRankStepAbsoluteHistory
import ASEP1DLocalJumpInterval
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankJump_if_legal (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (u z:ℤ) (he:legalArrowAt S a t u z)
    (hX:tagPosition S a t=(if tagLeft S a t=u then u+z else tagLeft S a t))
    (H:actualOrderRank S a t-rankBefore S a t=
      orderedIntervalCount (actualLabOccupation S a t) (tagLeft S a t) (tagPosition S a t)-currentAt S a t (tagLeft S a t)):
    actualOrderRank S a t-rankBefore S a t=ordinaryRankIncrement (labLeft S a t) (tagLeft S a t) u z:=by
  rw [currentAt_legal S a t (tagLeft S a t) u z he,hX,he.2.2.2.2] at H
  unfold ordinaryRankIncrement
  by_cases hx:tagLeft S a t=u
  · rw [if_pos hx,hx] at H
    rw [if_pos hx]
    exact H.trans (tagRank_overtake (labLeft S a t) u z he.2.1 he.2.2.1 he.2.2.2.1)
  · rw [if_neg hx,orderedIntervalCount_same,zero_sub] at H
    simpa [hx] using H
theorem actualRankJump_if_unchanged (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (hX:tagPosition S a t=tagLeft S a t) (hζ:actualLabOccupation S a t=labLeft S a t)
    (H:actualOrderRank S a t-rankBefore S a t=
      orderedIntervalCount (actualLabOccupation S a t) (tagLeft S a t) (tagPosition S a t)-currentAt S a t (tagLeft S a t)):
    actualOrderRank S a t-rankBefore S a t=0:=by
  have hc:currentAt S a t (tagLeft S a t)=0:=dif_neg (noLegalArrow_if_unchanged S a t hζ)
  rw [hX,orderedIntervalCount_same,hc,sub_zero] at H
  exact H
theorem actualRankStepJumpAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
      ∃(c:ASEPFiniteRangeCountRegister (embeddedSupport S)) (L:ActualPalmConfig),
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a v=c)∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=L x)∧
      rankStepTest S (L,c) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t)=
        (actualOrderRank S a t-rankBefore S a t:ℤ):=by
  unfold pathLaw
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp),
      bulkPathPhysicalAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp),
      actualRankJump_formulaAE S hS ρ hρ hρ1 p hp] with a hj hb hr
  intro t ht
  obtain ⟨c,L,hc,hL,hjump⟩:=hj t ht
  refine ⟨c,L,hc,hL,?_⟩
  let X:=tagPositionCount S c
  let ζ:=labOccupation X (lineConfig L)
  obtain ⟨hleft,hleft'⟩:=actualLabLeft S a t c L hc hL
  have hXL:tagLeft S a t=X:=localLeftValue_eq _ _ hleft
  have hζL:labLeft S a t=ζ:=funext fun x=>localLeftValue_eq _ _ (hleft' x)
  have H:=(hr t ht).2
  rcases hjump with he|⟨i,⟨hi,hg,hjoint⟩,hu⟩
  · have hpos:tagPosition S a t=X:=by unfold tagPosition X;rw [he]
    by_cases henv:asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=L
    · have hJ:asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t=(L,c):=Prod.ext henv he
      rw [hJ,rankStepTest_self]
      have hζ:actualLabOccupation S a t=labLeft S a t:=by unfold actualLabOccupation envAt;rw [hζL,hpos,henv]
      rw [actualRankJump_if_unchanged S a t (hpos.trans hXL.symm) hζ H,Int.cast_zero]
    · obtain ⟨x,hx⟩:∃x,asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t x≠L x:=by
        by_contra! h;exact henv (funext h)
      obtain ⟨⟨z,a0⟩,hcan,hu'⟩:=hb t ht c L hc hL he x hx
      obtain ⟨z',hz',hz''⟩:=Finset.mem_biUnion.mp hcan
      have hz:z=z':=by
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hz''
        rcases hz'' with h|h <;> exact h.1
      subst z'
      obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp hz'
      have hdz:z=lineSite d:=hd'.symm
      subst z
      change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=asepFiniteRangeArrowUpdate (lineSite d,some a0) L at hu'
      have hn:d≠0:=fun he=>hS (he▸hd)
      have hg':asepFiniteRangeArrowGate (lineSite d,some a0) L=true:=by
        by_contra! hg';exact henv (hu'.trans (by simp [asepFiniteRangeArrowUpdate,hg']))
      have hJ:asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t=
          asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite d,some a0) (L,c):=by
        apply Prod.ext
        · exact hu'.trans (asepFiniteRangeMarkedArrowEnvironment (embeddedSupport S) (lineSite d,some a0) (L,c)).symm
        · funext i
          rw [asepFiniteRangeMarkedArrowCount]
          simpa using congrFun he i
      rcases a0 with ⟨u,v⟩
      by_cases hv:v=0
      · subst v
        have hlegal:=bulkGate_labLegal X d u L hg'
        have hocc:actualLabOccupation S a t=ordinaryJump ζ (X+u) (X+u+d):=by
          funext x
          unfold actualLabOccupation envAt ζ ordinaryJump
          rw [hpos,hu']
          change labOccupation X (lineConfig (asepFiniteRangeArrowUpdate (lineSite d,some (lineSite u)) L)) x=_
          rw [actualAcceptedBulkLabUpdate X d u x hn L hg']
          split_ifs <;> simp_all <;> omega
        have hle:legalArrowAt S a t (X+u) d:=by
          unfold legalArrowAt;rw [hζL];exact ⟨hd,hn,hlegal.2.2.1,hlegal.2.2.2,hocc⟩
        have hX:tagPosition S a t=(if tagLeft S a t=X+u then X+u+d else tagLeft S a t):=by
          rw [hXL,hpos,if_neg];have h:=hlegal.1;omega
        have H':actualOrderRank S a t-rankBefore S a t=relBulkRankIncrement u d:=by
          rw [actualRankJump_if_legal S a t (X+u) d hle hX H,hζL,hXL]
          exact rankBulk_relative X u d hlegal.1 (lineConfig L)
        rw [hJ]
        change rankStepTest S (L,c) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite d,some (lineSite u)) (L,c))=_
        rw [rankStepTest_bulk S d u hd hn,H']
        change asepFiniteRangeArrowGate (lineSite d,some (lineSite u)) L=true at hg'
        rw [bulkGate_line] at hg'
        simp [hg']
      · rw [hJ,bulkStepTest_offline S d u v hv]
        have hζ:actualLabOccupation S a t=labLeft S a t:=by
          unfold actualLabOccupation envAt;rw [hζL,hpos,hu',bulk_update_offline d u v hv L]
        rw [actualRankJump_if_unchanged S a t (hpos.trans hXL.symm) hζ H,Int.cast_zero]
  · obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp i.2
    have hiz:i.val=lineSite d:=hd'.symm
    have hn:d≠0:=fun he=>hS (he▸hd)
    have hpos:tagPosition S a t=X+d:=by unfold tagPosition X;rw [hi,tagPositionCount_increment,hiz];rfl
    have henv:=congrArg Prod.fst hjoint
    change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (i.val,none) (L,c)).1 at henv
    rw [asepFiniteRangeMarkedArrowEnvironment,hiz] at henv
    rw [hiz] at hg
    obtain ⟨h0,h1⟩:=tagGate_labLegal X d hn L hg
    have hocc:actualLabOccupation S a t=ordinaryJump ζ X (X+d):=by
      funext x
      unfold actualLabOccupation envAt ζ ordinaryJump
      rw [hpos,henv]
      exact actualAcceptedTagLabUpdate X d hn L hg x
    have hle:legalArrowAt S a t X d:=by unfold legalArrowAt;rw [hζL];exact ⟨hd,hn,h0,h1,hocc⟩
    have hX:tagPosition S a t=(if tagLeft S a t=X then X+d else tagLeft S a t):=by simp [hXL,hpos]
    have H':actualOrderRank S a t-rankBefore S a t=relTagRankIncrement (lineConfig L) d:=by
      rw [actualRankJump_if_legal S a t X d hle hX H,hζL,hXL]
      exact rankTag_relative X d (lineConfig L)
    rw [hjoint,hiz,rankStepTest_tag S d hd,H']
    rw [tag_gate_line] at hg
    unfold tagDirectionDrift
    cases he:lineConfig L (squeeze d) <;> simp_all
#print axioms actualRankJump_if_legal
#print axioms actualRankJump_if_unchanged
#print axioms actualRankStepJumpAE
end
end ASEP1D
