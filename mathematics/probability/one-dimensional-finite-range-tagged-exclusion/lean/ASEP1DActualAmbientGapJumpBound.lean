import ASEP1DAnchorReadyShortHold
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem actualAmbientGapBefore_spacingAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀j:ℤ,
      orderPositionBefore S a t (j+1)-orderPositionBefore S a t j=(ambientGapBefore S a t j:ℤ)+1:=by
  filter_upwards [actualAmbientGap_spacingAE S hS ρ hρ hρ1 p hp,actualOrderPosition_locallyRegAE S hS ρ hρ hρ1 p hp,actualAmbientGap_locallyRegAE S hS ρ hρ hρ1 p hp] with a hs hp' hg
  intro t ht j
  obtain ⟨l,hl,hL⟩:=(hp' j).1 t ht
  obtain ⟨r,hr,hR⟩:=(hp' (j+1)).1 t ht
  obtain ⟨b,hb,hB⟩:=(hg j).1 t ht
  obtain ⟨v,hv,hvt⟩:=exists_between (max_lt (max_lt hl hr) hb)
  have H:=hs v j
  have e1:=hL v (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hv) hvt
  have e2:=hR v (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hv) hvt
  have e3:=hB v ((le_max_right _ _).trans_lt hv) hvt
  dsimp only at e1 e2 e3
  rw [e1,e2,e3] at H
  exact H
theorem actualAmbientGap_jumpBoundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∀j:ℤ,
      |(actualAmbientGap S a t j:ℤ)-(ambientGapBefore S a t j:ℤ)|≤2*L:=by
  filter_upwards [actualAmbientGap_spacingAE S hS ρ hρ hρ1 p hp,actualAmbientGapBefore_spacingAE S hS ρ hρ hρ1 p hp,
    actualOrderPosition_jumpBoundAE S hS ρ hρ hρ1 p hp,actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp] with a hs hb hJ hA
  intro t ht j
  have h1:=hs t j
  have h2:=hb t ht j
  rcases hA t ht with h|⟨z,hz,u,hn,hg1,hg2,hg3,hg4⟩
  · have H:actualLabOccupation S a t=labLeft S a t:=h.2
    have e1:actualOrderPosition S a t j=orderPositionBefore S a t j:=(hJ t ht j).1 H
    have e2:actualOrderPosition S a t (j+1)=orderPositionBefore S a t (j+1):=(hJ t ht (j+1)).1 H
    rw [e1,e2] at h1
    rw [abs_le]
    omega
  · have hlegal:legalArrowAt S a t u z:=⟨hz,hn,hg1,hg2,hg3⟩
    have hbound(k:ℤ):|actualOrderPosition S a t k-orderPositionBefore S a t k|≤L:=by
      rcases (hJ t ht k).2 u z hlegal with h|h
      · rw [h,sub_self,abs_zero];exact hL
      · exact h.2.2.2.2.trans (hZ _ hz)
    have H1:=hbound j
    have H2:=hbound (j+1)
    rw [abs_le] at H1 H2 ⊢
    omega
#print axioms actualAmbientGapBefore_spacingAE
#print axioms actualAmbientGap_jumpBoundAE
end
end ASEP1D
