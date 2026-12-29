import ASEPFiniteRangeMarkedPhysicalTagJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedExactTagJumpAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃(c:(ASEPFiniteRangeCountRegister D)) (L:ActualPalmConfig),
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization D a v x=L x)∧
      (asepFiniteRangeMarkedCountRegularization D a t=c∨∃!i:{z:Site // z∈D},
        asepFiniteRangeMarkedCountRegularization D a t=asepFiniteRangeCountIncrement D i.val c∧
        asepFiniteRangeArrowGate (i.val,none) L=true∧asepFiniteRangeMarkedJointRegularization D a t=asepFiniteRangeMarkedArrowUpdate D (i.val,none) (L,c)):=by
  filter_upwards [asepFiniteRangeMarkedPhysicalTagJumpAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedCountJumpExactlyOneAE D ρ hρ hρ1 p hp] with a ha hC
  intro t ht
  obtain ⟨c,L,⟨l,hl,hc⟩,hL,hjump⟩:=ha t ht
  obtain ⟨d,r,hr,hd,hinc⟩:=hC t ht
  obtain ⟨v,hv,hvt⟩:=exists_between (max_lt hl hr)
  have hcd:c=d:=(hc v ((le_max_left _ _).trans_lt hv) hvt).symm.trans (hd v ((le_max_right _ _).trans_lt hv) hvt)
  subst d
  refine ⟨c,L,⟨l,hl,hc⟩,hL,?_⟩
  rcases hinc with h|⟨i,hi,hu⟩
  · exact Or.inl h
  · right
    have hil:c i<asepFiniteRangeMarkedCountRegularization D a t i:=by rw [hi];simp [asepFiniteRangeCountIncrementSubtype]
    obtain ⟨hg,he⟩:=hjump i hil
    refine ⟨i,⟨hi,hg,?_⟩,fun j hj=>hu j hj.1⟩
    unfold asepFiniteRangeMarkedJointRegularization asepFiniteRangeMarkedArrowUpdate
    rw [if_pos hg]
    change (asepFiniteRangeMarkedEnvRegularization D a t,asepFiniteRangeMarkedCountRegularization D a t)=(L∘asepFiniteRangeArrowPermutation (i.val,none),asepFiniteRangeCountIncrement D i.val c)
    rw [he,hi]

#print axioms asepFiniteRangeMarkedExactTagJumpAE
end
end ASEPTwoPin
