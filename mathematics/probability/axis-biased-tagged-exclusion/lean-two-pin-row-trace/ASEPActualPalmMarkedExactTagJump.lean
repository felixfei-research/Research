import ASEPActualPalmMarkedPhysicalTagJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedExactTagJumpAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑j:Fin 4,p j):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃(c:ActualPalmCountRegister) (L:ActualPalmConfig),
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualPalmMarkedCountRegularization a v=c)∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualPalmMarkedEnvRegularization a v x=L x)∧
      (actualPalmMarkedCountRegularization a t=c∨∃!i:Fin 4,
        actualPalmMarkedCountRegularization a t=actualPalmCountIncrement i c∧
        actualPalmArrowGate (i,none) L=true∧actualPalmMarkedJointRegularization a t=actualPalmMarkedArrowUpdate (i,none) (L,c)):=by
  filter_upwards [actualPalmMarkedPhysicalTagJumpAE ρ hρ hρ1 p hp hpos,actualPalmMarkedCountJumpExactlyOneAE ρ hρ hρ1 p hp] with a ha hC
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
    have hil:c i<actualPalmMarkedCountRegularization a t i:=by rw [hi];simp [actualPalmCountIncrement]
    obtain ⟨hg,he⟩:=hjump i hil
    refine ⟨i,⟨hi,hg,?_⟩,fun j hj=>hu j hj.1⟩
    unfold actualPalmMarkedJointRegularization actualPalmMarkedArrowUpdate
    rw [if_pos hg]
    change (actualPalmMarkedEnvRegularization a t,actualPalmMarkedCountRegularization a t)=(L∘actualPalmArrowPermutation (i,none),actualPalmCountIncrement i c)
    rw [he,hi]

#print axioms actualPalmMarkedExactTagJumpAE
end
end ASEPTwoPin
